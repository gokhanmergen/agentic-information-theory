#!/usr/bin/env python3
"""Resumable runner for the chunked HLL40 certificate (lean/HLL40/Cert/).

  python3 run_chunks.py --leanrun PATH/leanrun.py JOB [JOB ...]     batches of each job, then Top
  python3 run_chunks.py --leanrun PATH/leanrun.py --all             all 20 jobs, then Cert/All
  python3 run_chunks.py --status                                    summary of passed modules

Every module is compiled by a separate `lean` process launched through the machine-wide
throttle (leanrun.py, Lean pool), so it waits for a free slot. Each result is appended to
results/chunks/runs.jsonl: module, sha256 of the source, status, wall and user seconds. A module
whose current source hash already has a `pass` entry, and whose .olean exists, is skipped; so the
run can be interrupted and resumed at any time. Compiler output is kept in results/chunks/logs/.

Prerequisite: the base modules are built into lean/.build, e.g.
  sh lean/build40.sh Basic Tables Checker Models Analysis Soundness CertSound TableCheck \
     Assembly CertCommon
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))           # attempts/marton-inner-bound-tightness
LEANROOT = os.path.join(ROOT, "lean")
OUT = os.environ.get("HLL_BUILD_DIR", os.path.join(LEANROOT, ".build"))
REPO_LEAN = os.path.abspath(os.path.join(ROOT, "..", "..", "lean"))
RES = os.path.join(HERE, "results", "chunks")
LOG = os.path.join(RES, "runs.jsonl")
sys.path.insert(0, HERE)
from gen_chunks import JOBS, jname  # noqa: E402


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def passed():
    ok = {}
    if os.path.exists(LOG):
        for line in open(LOG):
            r = json.loads(line)
            if r["status"] == "pass":
                ok[(r["module"], r["sha256"])] = r
    return ok


def modules_of(job):
    J = jname(job)
    man = json.load(open(os.path.join(RES, J + ".json")))
    mods = [f"HLL40.Cert.{J}.{b['batch']}" for b in man["batches"] if b["batch"]]
    return mods + [f"HLL40.Cert.{J}.Top"]


def compile_module(mod, leanrun):
    rel = mod.replace(".", "/")
    src = os.path.join(LEANROOT, rel + ".lean")
    olean = os.path.join(OUT, rel + ".olean")
    ilean = os.path.join(OUT, rel + ".ilean")
    os.makedirs(os.path.dirname(olean), exist_ok=True)
    inner = (f"LEAN_PATH=$LEAN_PATH:{OUT} /usr/bin/time -p lean -R {LEANROOT} -o {olean} "
             f"-i {ilean} {src}")
    cmd = [sys.executable, leanrun, "--", "lake", "env", "sh", "-c", inner]
    t0 = time.time()
    p = subprocess.run(cmd, cwd=REPO_LEAN, capture_output=True, text=True)
    wall = time.time() - t0
    out = p.stdout + p.stderr
    user = None
    for line in out.splitlines():
        if line.startswith("user "):
            try:
                user = float(line.split()[1])
            except ValueError:
                pass
    status = "pass" if p.returncode == 0 and "error" not in out else "fail"
    os.makedirs(os.path.join(RES, "logs"), exist_ok=True)
    with open(os.path.join(RES, "logs", mod + ".log"), "w") as fh:
        fh.write("\n".join(l for l in out.splitlines() if "waiting for a slot" not in l) + "\n")
    rec = dict(module=mod, sha256=sha(src), status=status, wall=round(wall, 1), user=user,
               date=time.strftime("%Y-%m-%d %H:%M:%S"))
    with open(LOG, "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    return rec


def run(mods, leanrun):
    ok = passed()
    for mod in mods:
        rel = mod.replace(".", "/")
        src = os.path.join(LEANROOT, rel + ".lean")
        if (mod, sha(src)) in ok and os.path.exists(os.path.join(OUT, rel + ".olean")):
            continue
        rec = compile_module(mod, leanrun)
        print(json.dumps(rec), flush=True)
        if rec["status"] != "pass":
            print("STOP: module failed:", mod, flush=True)
            return False
    return True


def status():
    ok = passed()
    tot_b = tot_c = done_b = done_c = 0
    for job in JOBS:
        J = jname(job)
        mp = os.path.join(RES, J + ".json")
        if not os.path.exists(mp):
            print(f"{job:10s} not emitted")
            continue
        man = json.load(open(mp))
        nb = nc = db = dc = 0
        for b in man["batches"]:
            if not b["batch"]:
                continue
            mod = f"HLL40.Cert.{J}.{b['batch']}"
            src = os.path.join(LEANROOT, mod.replace(".", "/") + ".lean")
            nb += 1
            nc += b["chunks"]
            if os.path.exists(src) and (mod, sha(src)) in ok:
                db += 1
                dc += b["chunks"]
        top = f"HLL40.Cert.{J}.Top"
        tsrc = os.path.join(LEANROOT, top.replace(".", "/") + ".lean")
        tdone = os.path.exists(tsrc) and (top, sha(tsrc)) in ok
        print(f"{job:10s} batches {db}/{nb} chunks {dc}/{nc} top {'pass' if tdone else '-'}")
        tot_b += nb; tot_c += nc; done_b += db; done_c += dc
    print(f"TOTAL batches {done_b}/{tot_b} chunks {done_c}/{tot_c}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("jobs", nargs="*")
    ap.add_argument("--leanrun")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--status", action="store_true")
    a = ap.parse_args()
    if a.status:
        status()
        return
    jobs = JOBS if a.all else a.jobs
    for job in jobs:
        if not run(modules_of(job), a.leanrun):
            sys.exit(1)
    if a.all:
        run(["HLL40.Cert.All"], a.leanrun)


if __name__ == "__main__":
    main()
