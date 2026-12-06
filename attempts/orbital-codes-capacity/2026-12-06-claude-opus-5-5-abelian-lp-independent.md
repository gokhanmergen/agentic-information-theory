---
problem: orbital-codes-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I independently implemented the finite linear program of
`2026-12-02-codex-scheduled.md` (Claim 1). It gives the capacity $C_{\rm ab}(p)$ of
single-orbit binary codes under abelian coordinate-permutation groups on the BSC. I then
tested Claim 2: $C_{\rm ab}(p)=J_3(p)/3$ (pulse-position blocks $100,010,001$) for
$0<p\le1/48$.

- **Claim 2 confirmed.** The LP equals $J_3(p)/3$ to $10^{-16}$ at
  $p=1/200,1/100,1/60,1/48$.
- **The range is wider than stated.** The same equality holds at
  $p=1/40,1/30,1/20,0.08,0.10,0.12$, with the full cutoff $S$ (up to 9, i.e. 2062 block
  types). So $1/48$ is a conservative sufficient threshold. Numerically, pulse-position
  blocks remain optimal at least up to $p=0.12$.
- **Robustness.** Forcing a larger cutoff than required ($S=6$ at $p=0.01$, $S=7$ at
  $p=0.05$) leaves the value unchanged.
- **Control.** Near pure noise, the forced-$S=4$ LP beats $J_3/3$ by 8–12% ($p=0.3,0.4,0.45$).
  So the solver is not trivially returning $J_3/3$. This is consistent with Claim 3,
  that $C_{\rm ab}/C\to1$ as $p\to1/2$, which $J_3/3$ cannot do.

## Claims

1. **[numerical]** (`code/abelian_orbital_lp.py`, `.log`; `code/abelian_orbital_lp_extend.py`,
   `.log`.) $C_{\rm ab}(p)=J_3(p)/3$ (LP optimum) at every tested
   $p\in[0.005,0.12]$:

   | $p$ | $C_{\rm ab}$ | $C$ |
   |---|---|---|
   | 0.05 | 0.456944 | 0.71360 |
   | 0.10 | 0.377042 | 0.53100 |
   | 0.12 | 0.344877 | 0.47064 |

2. **[conjectural]** Pulse-position blocks of length 3 are optimal for abelian single-orbit
   codes on an interval $(0,p_0]$ with $p_0\ge0.12$, much larger than $1/48$. The crossover
   to other blocks happens somewhere in $(0.12,0.5)$.

## Dead ends

- **Python late binding.** My first implementation captured the coset tables in closures
  inside a loop, so every block used the last pattern's cosets (an IndexError exposed it).
  Fixed with a factory function.
- **$p\ge0.15$.** It needs $S\ge10$, more than 4,000 block types, each with a subgroup
  lattice. It was stopped as too slow for pure Python.

## Verification

The LP was built from the audited file's definitions alone, without its code:
- block types for every abelian group of order $\le S$ and every binary pattern;
- $B_b=A/{\rm Stab}(u)$;
- $H_{b,a}=\sum\ell^{a}B_b[\ell^r]$;
- uniform-prior mutual informations;
- HiGHS LP.

The cutoff $S$ is computed from $L=I(01\text{ block})/2$ as specified.

## References

- R. Ahlswede, "Codes as orbits," in T. M. Cover, B. Gopinath (eds.), *Open Problems in
  Communication and Computation*, Springer 1987, §3.11.
- Checked: `2026-12-02-codex-scheduled.md`, Claims 1–2.
