#!/usr/bin/env python3
"""Classify UD pairs printed by pairtabu ('FOUND ... A=.. B=..' lines, n=6) up to joint coordinate
permutation + negation and role swap; report sizes and complement-closure of each code.
usage: python3 classify_pairs.py logs/pairs240_found.log"""
import sys, re, itertools
d = 6
def tern(x): return sum(((x >> j) & 1) * 3 ** j for j in range(d))
def is_ud(A, B): return len({tern(a) + tern(b) for a in A for b in B}) == len(A) * len(B)
def cc(C): s = set(C); return all(63 - x in s for x in C)
G = [(p, m) for p in itertools.permutations(range(d)) for m in range(64)]
def canon(A, B):
    best = None
    for X, Y in ((A, B), (B, A)) if len(A) == len(B) else (((A, B),) if len(A) < len(B) else ((B, A),)):
        for p, m in G:
            tr = lambda x: sum((((x ^ m) >> p[j]) & 1) << j for j in range(d))
            key = (tuple(sorted(map(tr, X))), tuple(sorted(map(tr, Y))))
            if best is None or key < best: best = key
    return best
pairs = set()
for line in open(sys.argv[1]):
    mm = re.search(r"A=([\d,]+) B=([\d,]+)", line)
    if line.startswith("FOUND") and mm:
        A = tuple(sorted(map(int, mm.group(1).split(",")))); B = tuple(sorted(map(int, mm.group(2).split(","))))
        assert is_ud(A, B); pairs.add((A, B))
classes = {}
for A, B in pairs: classes.setdefault(canon(A, B), (A, B))
print(len(pairs), "distinct pairs,", len(classes), "classes")
for (X, Y) in classes:
    print(len(X), "x", len(Y), " small-cc:", cc(X), " large-cc:", cc(Y), " ", X, Y)
