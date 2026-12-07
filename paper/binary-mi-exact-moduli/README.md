# Exact Continuity Moduli of Classical Mutual Information: Binary and Perfect-Square Alphabets

**Plain-language summary:** If two joint distributions differ by at most $\varepsilon$ in total variation, how much can their mutual information differ when the smaller alphabet has $d$ letters? We answer this exactly in two families of cases. For binary alphabets we give the exact answer for both mutual information and conditional mutual information. For every perfect-square alphabet size $d = k^2$, the worst case is $2h(\varepsilon) + 2\varepsilon\log_2(k-1)$ bits up to $\varepsilon = 1 - 1/k$; for example, exactly $2h(\varepsilon)$ bits when $d = 4$. The square case is proved by passing to the statistic "the input letter if $X = Y$, otherwise a blank symbol", and then using a per-letter Lagrangian certificate. That certificate balances only when $d$ is a perfect square. Non-square sizes, starting with $d = 3$, remain open.

## Main Results

1. **Output compression and attainment for every $d$ (Lemma 1, Theorem 1).** $M_d(\varepsilon)$ is attained on $[d]\times[d]$ with the first law diagonal, and $M_d^{\mathrm c}(\varepsilon)$ is attained on $[d]\times[d]\times[3]$.
2. **Exact binary MI modulus (Theorem 2).** For $0<\varepsilon<\sqrt2-1$ it is given by the root of an explicit cubic, and it equals $h(\varepsilon)+\varepsilon-\varepsilon^{3/2}/\ln 2+O(\varepsilon^2)$; for $\varepsilon\ge\sqrt2-1$ it is $1$ bit.
3. **Exact binary CMI modulus (Lemma 2, Theorem 3).** $M_2^{\mathrm c}(\varepsilon)=(1+\varepsilon)h(2\varepsilon/(1+\varepsilon))-\varepsilon$ on $[0,1/3]$, and $1$ bit beyond.
4. **Exact modulus for perfect squares (Lemmas 3–4, Propositions 1–2, Theorem 4, Corollary 1).** For $d=k^2$ and $0\le\varepsilon\le 1-1/k$, $M_{k^2}(\varepsilon)=2h(\varepsilon)+2\varepsilon\log_2(k-1)$. Hence $M_4(\varepsilon)=2h(\varepsilon)$ on $[0,1/2]$ and $M_9(\varepsilon)=2h(\varepsilon)+2\varepsilon$ on $[0,2/3]$.
5. **Non-square sizes (Remarks 2–3, Conjecture 1; not formally verified).** For example $M_3(\varepsilon)\le 2h(\varepsilon)-\varepsilon/(2\ln 2)$ on $[0,0.4378]$. The conjecture is $M_3(\varepsilon)=2h(\varepsilon)-\varepsilon$ on $[0,1/3]$.

## Verification

- **Lean 4:** `InfoTheory.PaperProofs.BinaryMiExactModuli` covers Lemmas 1–2 and Theorems 1–3. `InfoTheory.PaperProofs.SquareMiExact` covers Lemmas 3–4, Proposition 2, Theorem 4 and Corollary 1. `InfoTheory.PaperProofs.MutualInformationSharpContinuity` covers Proposition 1 (`theorem2_block`). All use standard axioms only. The theorem-to-Lean map is in `REVIEW.md`.
- **Build:** `tectonic -X compile main.tex`
