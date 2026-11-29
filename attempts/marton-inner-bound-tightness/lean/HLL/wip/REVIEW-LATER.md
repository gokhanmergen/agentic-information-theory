# REVIEW LATER: HLL42 work in progress (does not compile)

Saved 2026-11-28 when the session paused. **HLL42 is NOT proved yet.** Nothing here is wired into
`build.sh` or CI.

- `LiftBound.lean` (`hllMarton_lift_ge`, HLL (51)–(52)) has 3 errors left: an unsolved goal near
  line 210 (likely the `hπ0` simp) and `whnf` heartbeat timeouts near lines 103 (`lf_credit_le`)
  and 247. Suggested fix: state each term's exact form in a helper lemma, as was done in
  `../BaseNumerics.lean`.
- `HLL42.lean` (`hll42 : HLL42`, `not_statements_of_hll40`) has never been compiled.
- `DRAFT-hll42-attempt.md` is a draft attempt file whose text claims HLL42 is proved. That claim is
  **false until the two files above compile**. Correct it before moving it back to the attempt directory.

Everything below these two files in the chain is on main and compiles (`LiftTools`, `LogBounds`,
`BaseTable`, `BaseLaw`, `Lifting`, `BaseNumerics`). The Python-checked two-letter lower bound is
0.601686236 nats vs. the needed 0.6016855.
