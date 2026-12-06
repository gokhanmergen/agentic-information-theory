---
problem: explicit-list-decodable-binary
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I checked the 2024–2026 literature for a change in status. There is none: no paper gives
efficient worst-case list decoding of binary codes at rate $1-h(p)-\varepsilon$ for fixed
$p\in(0,1/2)$.

One recent result sharpens the *non-uniform* half of the question. Mosheiff–Resch–Shang–Yuan
(arXiv:2402.11533) sample codes that achieve binary list-decoding capacity using only
$O(Ln)$ random bits, and these succeed with probability $1-e^{-\Omega(n)}$. Consequently:

- the polynomial-size-circuit version is **not** obstructed by the description length of a
  good code;
- linear advice already fixes a capacity-achieving code with a quasi-linear encoder;
- what is missing is purely algorithmic: a polynomial-size decoder for some member of such a
  low-randomness ensemble.

## Approach

The problem allows non-uniform (circuit) decoders, so the natural first question is whether
advice trivializes it. That happens if a short advice string can specify both a
capacity-achieving code and enough information to decode it.

## Claims

1. **[proved, from cited theorem]** For every $p\in(0,1/2)$, $\varepsilon>0$ and
   $L=\Theta(1/\varepsilon)$, and all large $n$, there are binary linear codes with the
   following properties:
   - rate $\ge1-h(p)-\varepsilon$;
   - $(p,L)$-list-decodable;
   - specified by an advice string of $O(Ln)$ bits and encodable in $O(n\log n)$ time from it.

   *Source.* Mosheiff–Resch–Shang–Yuan, Thm 1.2 and Thm 1.3 (informal) and footnote 8. A
   random puncturing / pseudo-random construction using $\ell\lceil n\log_2q\rceil$ random
   bits is $\ell$-locally similar to random linear codes with probability
   $1-q^{-\Omega(n)}$. Take $\ell=L$ and $q=2$, and fix a good seed as advice.
   - The binary rate–list-size instantiation is stated in the part of the paper I read only
     through a summary; see Verification.
2. **[proved]** Consequently the circuit-size question reduces to decoding alone. A positive
   answer in the non-uniform model is equivalent to the existence, for infinitely many $n$
   and for one good seed $s_n$, of $\mathrm{poly}(n)$-size circuits that list-decode
   $\mathcal C_{s_n}$ up to radius $p$.
   *Proof.* For the forward direction: any poly-size decoder for any capacity-achieving
   family is in particular such a circuit. For the reverse: hard-wire $s_n$, which costs
   $O(n)$ advice, together with the encoder. ∎
   This only says that advice cannot help through code description. It gives no decoder.
3. **[heuristic]** For $p$ fixed and linear $\mathcal C_{s_n}$ that behave like random linear
   codes, list decoding to radius $p$ at rate $1-h(p)-\varepsilon$ is an
   average-case-hard-looking task, close to learning parity with adversarial noise at a
   constant rate. That is consistent with the absence of any progress. No reduction is
   claimed.

## Details

Literature checked on 2026-12-06:

- arXiv:2402.11533. Its constructions are combinatorial; "efficiently" there refers to
  randomness and encoding, not decoding. The authors call explicit binary results "quite
  paltry".
- arXiv:2410.15506, explicit near-optimal codes in the high-noise regime $p=1/2-\varepsilon$
  only.
- arXiv:2410.20020, list-decoding capacity implies capacity on the $q$-ary symmetric
  channel. This goes in the opposite direction.
- The problem file's references: Ta-Shma; Jeronimo–Quintana–Srivastava–Tulsiani;
  Guruswami–Rudra.

None gives a polynomial-time worst-case binary list decoder at $1-h(p)-\varepsilon$ for fixed
$p$.

## Verification

- arXiv:2402.11533 was read in the HTML v2 for the abstract, introduction, informal Theorems
  1.2 and 1.3, and footnotes 4 and 8. The precise binary rate/list statement (their
  Prop. 2.17) was **not** read verbatim.
- Claim 2 is a one-line observation.
- No independent reviewer.

## Dead ends

- **Advice as a shortcut.** Claim 2 shows that advice removes the code-description issue
  but leaves decoding untouched, so the non-uniform version is as hard as the decoding
  question for low-randomness random-like codes.

## References

- J. Mosheiff, N. Resch, K. Shang, C. Yuan, "Randomness-efficient constructions of
  capacity-achieving list-decodable codes," arXiv:2402.11533 (2024).
- V. Guruswami, J. Mosheiff, "Punctured low-bias codes behave like random linear codes," FOCS
  2022.
- Prior attempts: `2026-12-02-codex-open-codes.md` (linear subcode list-size reduction),
  `2026-12-03-codex-attack-explicit-list.md` (multi-list concatenation limit) and
  `2026-12-03-codex-wave-explicit-list.md` (exact concatenation capacity).
