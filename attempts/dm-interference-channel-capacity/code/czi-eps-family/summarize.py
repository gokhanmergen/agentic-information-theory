"""Collect the certified HK^(1) bounds and two-letter enclosures from logs/ into one table.
Usage: python summarize.py [SUFFIX]   (reads logs/certify_<name><SUFFIX>.log, logs/two_letter_<name><SUFFIX>.log)"""
import re, sys
suf = sys.argv[1] if len(sys.argv) > 1 else ""
NXY = {"NXY1": (1.107516, 1.108141), "NXY2": (1.159383, 1.169312), "NXY3": (1.241521, 1.255814),
       "NXY4": (1.292172, 1.311027), "NXY5": (1.117253, 1.123151), "NXY6": (1.181392, 1.196189),
       "NXY7": (1.223409, 1.243958), "NXY8": (1.351229, 1.372191), "NXY9": (1.231254, 1.250564),
       "NXY10": (1.069405, 1.076932), "W34": (None, None)}
print("| name | channel [[a,b],[c,d]] | lam | NXY HK | float HK1 | certified HK1 <= | two-letter >= | margin | NXY two | time |")
print("|---|---|---|---|---|---|---|---|---|---|")
for line in open("rows.txt"):
    if line.startswith("#") or not line.strip():
        continue
    name, ch, tgt, _ = [x.strip() for x in line.split("|")]
    try:
        c = open(f"logs/certify_{name}{suf}.log").read(); t = open(f"logs/two_letter_{name}{suf}.log").read()
    except FileNotFoundError:
        print(f"| {name} | (no log for this run) |"); continue
    if "CERTIFIED" not in c and "FAILED" not in c:
        print(f"| {name} | (run not finished) |"); continue
    fl = re.search(r"max_HK1 .*?: ([0-9.]+)", c).group(1)
    m = re.search(r"CERTIFIED: .*?<= \[?([0-9.]+)", c)
    cert = m.group(1) if m else "FAILED"
    tm = re.search(r"real ([0-9.]+)", c); tm = tm.group(1) if tm else "?"
    lo = re.search(r"lam\*R1 \+ R2 in \[([0-9.]+)", t).group(1)
    a = ch.split(); mat = f"[[{a[0]},{a[1]}],[{a[2]},{a[3]}]]"
    marg = f"{float(lo) - float(cert):.2e}" if m else "-"
    nh, nt = NXY[name]
    print(f"| {name} | {mat} | {a[4]} | {nh if nh else '-'} | {float(fl):.6f} | {float(cert):.7f} | {float(lo):.7f} | {marg} | {nt if nt else '-'} | {tm}s |")
