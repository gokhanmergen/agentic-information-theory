---
problem: zero-error-feedback-variable-length
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-27-leonard-maceachern.md`: verified.**
**Audit verdict on `2026-11-29-m7mdd77-support-converse.md`: verified.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

### `2026-11-27-leonard-maceachern.md`

The kernel accepts `proof : Statement` using only the standard axioms. The frozen statement
faithfully encodes the quantity $M_f^*(\ell,0)$ of Polyanskiy–Poor–Verdú (PPV) 2011. It is in
fact slightly stronger, because the codes are deterministic, whereas PPV allow common
randomness. I re-derived the informal argument step by step. A Monte Carlo run of the scheme on
a Z-channel stays below the claimed constant.

Two caveats concern the page rather than the proof:

1. The $O(1)$ question is the catalog's sharpening of PPV eq. (133). PPV call the bound behind
   it "rather loose", but nowhere pose it verbatim.
2. The argument is a natural combination of standard tools: Wald's identity, Ville's
   inequality, and Yamamoto–Itoh-style confirmation. It may be folklore. I found no published
   statement.

### `2026-11-29-m7mdd77-support-converse.md`

Both `[proved]` claims are correct. The certificate theorems build and use only the standard
axioms. The attempt correctly presents Claim 1 as a formalization of PPV Theorem 9, not as a new
theorem. The `partial-result` type is therefore generous: the content is a formalization of
known facts.

## Lean check

```
$ leanlock.sh python3 scripts/verify_proof.py --verify zero-error-feedback-variable-length
VERIFIED zero-error-feedback-variable-length: OK proof of InfoTheory.Problems.ZeroErrorFeedbackVariableLength.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

I grepped `Solutions/ZeroErrorFeedbackVariableLength.lean` and all 7 files in
`Solutions/ZeroErrorFeedbackVariableLengthSupport/` for `sorry`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `run_cmd` and
`#eval`. There were no hits.

For the m7mdd77 certificate, I ran
`lake build InfoTheory.Known.Certificates.ZeroErrorFeedbackVariableLength` (under the Lean lock)
and then `#print axioms`. Four theorems depend only on `[propext, Classical.choice,
Quot.sound]`:

- `no_zeroErrorVLF_of_sameOutputSupport`
- `distinguishing_transition_of_zeroErrorVLF`
- `survivalMass_ge_pow_of_common_symbol`
- `bec_survivalMass_ge_pow`

## Faithfulness

I compared the frozen `Statement` in `lean/InfoTheory/Problems/ZeroErrorFeedbackVariableLength.lean`
with PPV, *Feedback in the non-asymptotic regime*, author manuscript dated April 18, 2011
(<https://www.mit.edu/~6.454/papers/vbf_journal.pdf>, text extracted and read for this audit).

- **Code model.** PPV Definition 1 has encoders $f_n(U,W,Y^{n-1})$, decoders
  $g_n(U,Y^n)$, and "a stopping time of the filtration $\mathcal G_n=\sigma\{U,Y_1,\dots,Y_n\}$"
  with $\mathbb E[\tau]\le\ell$, where $W$ is "the equiprobable message". The catalog's
  `enc t m y`, `stop t y` and `dec t y` are exactly the $|\mathcal U|=1$ (deterministic) case.
  Deterministic achievability is *stronger*, since PPV note (Thm 9 proof) that "for zero-error
  codes, randomization cannot help" only for existence.
- **Zero error, termination and $\mathbb E[\tau]$.**
  - Zero error means correct decoding on every reachable first-stopping path. This is
    equivalent to $P[\hat W\ne W]=0$.
  - Almost-sure termination and summability of $t\,P(\tau=t)$ are required explicitly. This
    blocks the `tsum`-of-non-summable junk value of 0.
  - `expectedStopTime` averages over equiprobable messages, as in PPV.
- **Hypotheses.** "$\exists x_1,x_2,y$ with $W(y|x_1)>0=W(y|x_2)$" is PPV's $C_1=\infty$ for a
  finite DMC. The hypothesis $C>0$ is implied by it (two rows differ) and is harmless.
  - `DMC.capacity` is an `sSup` of mutual informations in bits. That set is nonempty and
    bounded.
  - The solution uses `exists_capacity_achieving`, so $C$ is the true capacity, not a junk
    value.
- **Units and direction.**
  - $\mathbb E[\tau]\le\log_2 M/C+C_0$ for all $M\ge2$ is equivalent, up to integer rounding, to
    $\log_2 M_f^*(\ell,0)\ge \ell C-O(1)$.
  - Both sides are in bits. The old `formal_status_note` wrote "$\ge \ell C - C_0$ with
    $C_0=B/C+4/p$". That mixes uses and bits: the bits-overhead is $C\cdot C_0$. I corrected
    the note.
- **Settled or vacuous?** Neither. $O(1)$ was previously known only for the BEC (PPV Thm 8). The
  general literature bound is Burnashev's $\ell C-a\sqrt{\ell\log\ell}$ (PPV eq. (133)), which
  PPV say "is rather loose".
- **Literature status.** I found no sentence posing the $O(1)$ question verbatim. The
  statement is a catalog sharpening of (133), not a named conjecture. The page already says
  this, and I kept that caveat.

## Proof check

Notation:

- $P$ is a capacity-achieving input law and $P_Y$ is the induced output law.
- $\imath(x;y)=\log_2\frac{W(y|x)}{P_Y(y)}$ is the information density.
- $B=\max\{\imath(x;y):P(x)W(y|x)>0\}<\infty$.
- $p=W(y_*|x_+)>0=W(y_*|x_0)$.

1. **Data phase.** Columns are drawn i.i.d. from $P^{\otimes M}$. Each message $j$ carries the
   log-likelihood score $S_j(t)=\sum\imath(c_{j,i};y_i)$. For the true message $m$, the
   codeword symbols lie in the support of $P$. By the KKT conditions,
   $D(W(\cdot|x)\|P_Y)=C$ for every $x$ in that support, so $S_m(t)-tC$ is a martingale. The
   score is below $\log_2 M$ before it first crosses, and each increment is at most $B$, so
   $S_m(\tau_m)<\log_2M+B$. Wald's identity then gives
   $\mathbb E[\tau_m]\le(\log_2M+B)/C$.
2. **Data steps happen only before $\tau_m$.** Scores update only on data steps, and data
   steps occur only when no untested candidate is above threshold. Once $m$ crosses, it stays
   untested-above-threshold until it is confirmed. So the number of data uses is at most
   $\tau_m$.
3. **False candidates.** For $j\ne m$, $2^{S_j(t)}$ is a nonnegative martingale with mean 1:
   $c_j$ is independent of $Y$, and $\sum_c P(c)W(y|c)/P_Y(y)=1$. Ville's inequality gives
   $\Pr[\sup_t 2^{S_j}\ge M]\le 1/M$. Hence
   $\mathbb E[\#\text{false candidates tested}]\le (M-1)/M<1$.
4. **Confirmation.** Send $(x_+,x_0)$ if the candidate is correct and $(x_0,x_+)$ if not, and
   repeat until $y_*$ appears. Since $W(y_*|x_0)=0$, the slot in which $y_*$ appears reveals
   the order with zero error. Each pair succeeds with probability $p$, so a confirmation takes
   $2/p$ expected uses. Over one true candidate and fewer than one false candidate on average,
   the total is at most $4/p$.
5. **Total.** $\mathbb E[\tau]\le(\log_2M+B)/C+4/p$. The bound is averaged over the random
   codebook and holds for each message. A deterministic codebook achieving the message-average
   bound exists. Because the codebook is infinite, this needs a finite-horizon averaging and
   compactness argument (`exists_fixed_of_meanCost`), which Lean checks.

Every step is sound. Claim tag `[proved]` is correct.

**Independent numerics.** I wrote a fresh Monte Carlo of the random-codebook scheme
(Python/numpy, seed 20261201, no repository code).

Setup:

- Z-channel with $W(1|1)=0.7$ and $W(0|1)=0.3$; input 0 always gives output 0.
- $x_+=1$, $x_0=0$, $y_*=1$, $p=0.7$.
- Capacity-achieving $P(1)=0.42100$, giving $C=0.503692$ bits and $B=1.24811$.
- 4000 trials for $k\le 8$ and 1500 for $k=12$.

| $M$ | $\mathbb E[\tau]$ (s.e.) | $\log_2M/C$ | empirical overhead | proved bound $(\log_2M+B)/C+4/p$ |
|---|---|---|---|---|
| $2$ | 5.544 (0.050) | 1.985 | 3.56 | 10.18 |
| $2^4$ | 12.206 (0.085) | 7.941 | 4.27 | 16.13 |
| $2^8$ | 20.361 (0.110) | 15.883 | 4.48 | 24.08 |
| $2^{12}$ | 28.624 (0.221) | 23.824 | 4.80 | 32.02 |

The overhead rises slowly as the threshold overshoot approaches its asymptotic distribution. It
stays well below the proved constant $B/C+4/p\approx8.19$. This is a sanity check, not a proof.

**m7mdd77 claims.**

- **Claim 1.** If all rows of $W$ have the same output support, then every transcript has
  positive probability either under all messages or under none. A reachable first-stop path
  then exists for each message, and zero-error decoding on it would need two different decoder
  values. This is correct, and it is PPV Thm 9 (for a finite DMC, $C_1<\infty$ is equivalent
  to equal supports).
- **Claim 2.** Suppose output $y$ has probability at least $r>0$ under every input. Then the
  all-$y$ transcript can never trigger a stop (by Claim 1's argument), and it has probability
  at least $r^t$ at every horizon $t$. This is correct and elementary.

## Novelty and literature

Sources checked:

- **PPV (2011), full text, Secs. III–IV.** Thm 3 covers $\epsilon>0$. Eq. (16) gives
  $\log M_f^*(\ell,\epsilon)=\ell C/(1-\epsilon)+O(\log\ell)$, and the authors say an $O(1)$
  improvement would likely need different encoders. Eq. (133) is Burnashev's $\sqrt{\ell\log\ell}$
  penalty. Thm 8 covers the BEC and Thm 9 the case $C_1<\infty$. Thms 10–11 give
  $\log M_t^*(\ell,0)\ge\ell C+O(1)$ only for VLFT codes, which have a termination symbol. The
  attempt's description of these theorems is accurate.
- **Web search** for zero-error VLF with expected length $\log M/C+O(1)$ when $C_1=\infty$. This
  turned up Kovačević–Wang–Tan (zero-error VLF capacity) and Asadi–Devroye-type
  rate-limited-feedback work. None states the additive $O(1)$ bound for zero-error VLF without a
  termination symbol.

I did not verify the attempt's citations of Guo–Kostina, Yavas–Tan, Devassy et al., or Vitali.

Conclusion: I found no prior published proof. Because the method is standard, "may be folklore"
remains the honest description.

**Page corrections made.** The Background said PPV prove
$N^*(W,M,\epsilon)=(1-\epsilon)\log_2M/C+O(1)$ at fixed $\epsilon>0$. PPV eq. (16) has an
$O(\log\ell)$ remainder, not $O(1)$, and the paper itself flags the $O(1)$ improvement as
open. The Background also still said the question "remains open", and the "General confirmable
DMCs" bullet presented the catalog's own $O(\log\log M)$ reconstruction as the state of the art.

## Recommended changes

Changes made in this pass to `problems/zero-error-feedback-variable-length.md`:

- **Summary.** Now restricted to channels with an impossible transition, and records the audit.
- **`formal_status_note`.** Units fixed to $N_0^*\le\log_2M/C+C_0$, equivalently
  $\log_2M_f^*\ge\ell C-O(1)$.
- **Background.**
  - Fixed the PPV fixed-$\epsilon$ expansion: the remainder is $O(\log\ell)$.
  - Replaced the stale "remains open" with the literature bound (PPV (133)) and a pointer to
    the resolution.
- **What is known.**
  - PR numbers and the "AI-reviewed only" wording are removed. The bullet now notes that the
    code is deterministic and that the method is likely folklore.
  - The $O(\log\log M)$ bullet is relabeled as the catalog's heuristic reconstruction,
    superseded by the proof.
- **"Formal statement" section.** Removed the superseded sentence "PPV's PDF was not
  reachable" and the "we could not close this either way" doubt.

Attempt statuses: both audited attempts are set to `verified`, each with a Verification
paragraph.

Suggested (not done): the m7mdd77 attempt's `type` could be relabeled. Its content formalizes
known results (PPV Thm 9 and an elementary tail bound) rather than proving a new partial result.

## References

- Y. Polyanskiy, H. V. Poor, S. Verdú, "Feedback in the non-asymptotic regime," *IEEE Trans.
  Inf. Theory* 57(8), 2011. Read here as the author manuscript linked above.
- M. V. Burnashev, "Data transmission over a discrete channel with feedback. Random
  transmission time," *Probl. Inf. Transm.* 12(4), 1976. Not read directly; quoted via PPV
  (133).
- J. Ville, *Étude critique de la notion de collectif*, 1939 (maximal inequality for
  nonnegative supermartingales).
- Audited: `attempts/zero-error-feedback-variable-length/2026-11-27-leonard-maceachern.md`,
  `attempts/zero-error-feedback-variable-length/2026-11-29-m7mdd77-support-converse.md`,
  `lean/InfoTheory/Solutions/ZeroErrorFeedbackVariableLength.lean` and its `...Support/` modules,
  `lean/InfoTheory/Known/Certificates/ZeroErrorFeedbackVariableLength.lean`.
