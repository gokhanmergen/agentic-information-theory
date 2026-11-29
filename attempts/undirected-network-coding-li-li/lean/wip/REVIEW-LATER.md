# REVIEW LATER: Li–Li Lean disproof in progress (incomplete)

Saved 2026-11-28 when the session paused. **The disproof is NOT complete.** These files were written
under `lean/InfoTheory/Solutions/`. They were moved here so CI's `verify_proof --verify-all` does not
pick them up. Their module names (`InfoTheory.Solutions.LiLi.*`) still refer to the original location.

- Route: the Braverman–He instance (arXiv:2610.10108): coding rate ≥ 19/20 and routing rate ≤ 147/157,
  reusing the `decide +kernel` checks in `../../code/BHCheckBits.lean` and `../../code/BHRouting.lean`.
- To resume: move the files back to `lean/InfoTheory/Solutions/`, finish the soundness glue to the Core
  definitions, then run `python3 scripts/verify_proof.py --verify undirected-network-coding-li-li`.
