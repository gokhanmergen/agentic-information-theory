"""For a generator (comma-separated rows), append each projective point / the zero vector as a new
column and run ./extend on the resulting linear code (prints free-candidate count and best extension).
Usage (from this directory, after `cc -O3 -o extend extend.c`):
    python3 addcol_run.py ROW1,ROW2,... TIMELIMIT"""
import sys, itertools, subprocess
rows = sys.argv[1].split(',')
tl = sys.argv[2]
k = len(rows)
pts = ["0"*k] + ["".join(map(str,v)) for v in itertools.product(range(3), repeat=k) if [x for x in v if x] and [x for x in v if x][0]==1]
for col in pts:
    R = [r + col[i] for i, r in enumerate(rows)]
    words = subprocess.run(["python3","genlin.py",*R],capture_output=True,text=True).stdout
    n = len(R[0])
    p = subprocess.run(["./extend",str(n),tl],input=words,capture_output=True,text=True)
    info = " ".join(l for l in p.stderr.splitlines() if l.startswith(("free","best")))
    print(f"n={n} col {col}: {info}", flush=True)
