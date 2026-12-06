#!/usr/bin/env python3
"""Stamp each manuscript with a dated line under its author block, and (optionally) recompile.

The line is driven by paper/<slug>/REVIEW.md frontmatter:
  editorial_status: t-it-ready  -> "Accepted as a Full Paper: <accepted>" or "Accepted as a Note: <accepted>"
                                  (requires `accepted: YYYY-MM-DD` and `paper_type: full-paper | note`)
  anything else                 -> "Draft of <last_reviewed>"

The line is inserted just before the closing brace of \\author{...} and is marked with
`% PAPER-DATE` so later runs replace it in place.

Usage:
  python3 scripts/stamp_paper_dates.py            # update main.tex files, report changes
  python3 scripts/stamp_paper_dates.py --compile  # also recompile changed papers with tectonic
  python3 scripts/stamp_paper_dates.py --check    # exit 1 if any paper's date line is missing or stale
"""
import datetime
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September",
          "October", "November", "December"]
MARK = "% PAPER-DATE"


def frontmatter(path):
    text = path.read_text(encoding="utf-8")
    m = re.match(r"---\n(.*?)\n---", text, re.S)
    meta = {}
    if m:
        for line in m.group(1).splitlines():
            if ":" in line and not line.startswith(" ") and not line.strip().startswith("#"):
                k, v = line.split(":", 1)
                v = v.strip()
                if not v.startswith(('"', "'")):
                    v = re.sub(r"\s+#.*$", "", v).strip()
                meta[k.strip()] = v.strip('"').strip("'")
    return meta


def fmt(iso):
    d = datetime.date.fromisoformat(iso[:10])
    return f"{MONTHS[d.month - 1]}~{d.day}, {d.year}"


def date_line(meta):
    st = meta.get("editorial_status", "")
    if st == "t-it-ready":
        if not meta.get("accepted"):
            raise ValueError("t-it-ready paper without `accepted:` date in REVIEW.md")
        kind = {"full-paper": "Accepted as a Full Paper", "note": "Accepted as a Note"}.get(meta.get("paper_type", ""))
        if not kind:
            raise ValueError("t-it-ready paper without `paper_type: full-paper | note` in REVIEW.md")
        text = f"{kind}: {fmt(meta['accepted'])}"
    else:
        text = f"Draft of {fmt(meta.get('last_reviewed', ''))}"
    return "\\\\[0.6ex]{\\normalsize\\upshape " + text + "} " + MARK


def author_end(tex):
    i = tex.find("\\author")
    if i < 0:
        return None
    j = tex.index("{", i)
    depth = 0
    for k in range(j, len(tex)):
        if tex[k] == "{":
            depth += 1
        elif tex[k] == "}":
            depth -= 1
            if depth == 0:
                return k
    return None


def stamp(tex, line):
    # remove an existing stamp (it sits right before the author block's closing brace)
    tex = re.sub(r"\\\\\[0\.6ex\]\{\\normalsize\\upshape [^}]*\} % PAPER-DATE\n", "", tex)
    k = author_end(tex)
    if k is None:
        return None
    return tex[:k] + line + "\n" + tex[k:]


def main():
    compile_ = "--compile" in sys.argv
    check = "--check" in sys.argv
    stale = []
    compile_failed = False
    for d in sorted((ROOT / "paper").iterdir()):
        tex_p, rev_p = d / "main.tex", d / "REVIEW.md"
        if not (tex_p.is_file() and rev_p.is_file()):
            continue
        meta = frontmatter(rev_p)
        try:
            line = date_line(meta)
        except ValueError as e:
            print(f"{d.name}: {e}")
            stale.append(d.name)
            continue
        old = tex_p.read_text(encoding="utf-8")
        new = stamp(old, line)
        if new is None:
            print(f"{d.name}: no \\author block; skipped")
            continue
        if new == old:
            continue
        stale.append(d.name)
        if check:
            print(f"{d.name}: date line missing or stale")
            continue
        tex_p.write_text(new, encoding="utf-8")
        print(f"{d.name}: {line.split('upshape ')[1].split('}')[0]}")
        if compile_:
            r = subprocess.run(["tectonic", "-X", "compile", "main.tex"], cwd=d, capture_output=True, text=True)
            bad = [l for l in (r.stdout + r.stderr).splitlines()
                   if re.search(r"^error|undefined|Overfull|hyperref.*Warning|Token not allowed", l, re.I)]
            ok = r.returncode == 0 and not bad
            if not ok:
                compile_failed = True
            print(f"  compile: {'OK' if ok else 'PROBLEMS'}")
            for l in bad[:5]:
                print("   ", l)
            for junk in ("main.log", "main.aux", "main.blg", "main.out"):
                (d / junk).unlink(missing_ok=True)
    if (check and stale) or compile_failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
