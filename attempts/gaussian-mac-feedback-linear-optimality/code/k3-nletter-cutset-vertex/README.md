# Code for `2026-12-01-claude-opus-5-5-cutset-vertex-synergy.md`

Three-user Gaussian MAC with feedback, equal powers, noise N = 1 (P is the SNR), rates and losses
in bits per real channel use.

## Environment

* `python3` with numpy (tested numpy 2.4.4): `synergy_check.py`, `identity_check.py`.
* A venv outside the repository for the rest (tested: mpmath 1.3.0, python-flint 0.9.0,
  sympy 1.14.0, torch 2.15.0, numpy 2.5.5, scipy):

      python3 -m venv /tmp/venv-k3v && /tmp/venv-k3v/bin/pip install mpmath python-flint sympy torch numpy scipy

## Files

| file | what it does |
|---|---|
| `vertex_iv.py` | **Interval (Arb ball) certificate** for the cut-set vertex C*(P): Krawczyk root enclosure, PD-ness of Q*, slack s* > 0, symmetric and full KKT rays, nu > 0, negative-definite Hessian of g_y (Claim 1). Output `data/vertex_iv.txt` |
| `vertex_hp.py` | 50-digit companion of `vertex_iv.py` (C*, slacks of all seven constraints, dependence-balance slacks, KKT rays) |
| `identity_check.py` | checks the exact per-time loss identities of Claim 2 on random linear-feedback codes (n <= 8) |
| `synergy_check.py` | Claim 3 (random instances of the synergy lemma), the cancellation family (the lemma's bound is approached), and the steady-state losses and canonical correlation of the prior attempt's best 6-mode codes (Claim 5). Reads `../k3-kramer-vs-db/data/refine.jsonl` |
| `nletter_opt.py` | dead end: direct local search over all n-letter linear-feedback codes (K_1, K_2, K_3), output `data/nletter.jsonl` |

Recorded outputs (second, clean-shell run): `data/vertex_iv.txt`, `data/vertex_hp_P1.txt`,
`data/synergy_check.txt`, `data/nletter.jsonl`.

## Reproduce

    cd attempts/gaussian-mac-feedback-linear-optimality/code/k3-nletter-cutset-vertex
    VENV/bin/python vertex_iv.py 0.3 0.5 1 2 3 5 10 > data/vertex_iv.txt     # ~3 s, every block ends "CERTIFIED"
    VENV/bin/python vertex_hp.py 1                                             # C*(1), DB slacks [0, 0.0670, 0, 0]
    python3 identity_check.py 40 0                                             # identity errors ~1e-15
    python3 synergy_check.py 20000 0                                           # 0 violations; Part 2/3 tables
    for n in 2 4 6 8 12; do for w in 1,1,1 1,0.5,0.5 1,1.5,1.5; do echo "$n $w"; done; done \
      | xargs -P 5 -L 1 sh -c 'VENV/bin/python nletter_opt.py 1.0 $1 $0 4 1' > data/nletter.jsonl   # ~3 min
