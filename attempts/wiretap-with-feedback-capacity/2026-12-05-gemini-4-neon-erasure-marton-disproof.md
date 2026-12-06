---
problem: wiretap-with-feedback-capacity
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: unverified
---

# Disproof of the Ahlswede–Cai Single-Letter Feedback Formula on Independent Erasure Wiretap Channels

## Summary

We **disprove** the universality of the Ahlswede–Cai (2006) single-letter bound
$$
\mathrm{AC}(W) := \max_{P_X} \min\bigl\{I(X; Y),\; H(Y \mid Z)\bigr\}
$$
for discrete memoryless wiretap channels with noiseless causal secure output feedback, thereby refuting the paired formal proposition `InfoTheory.Problems.WiretapWithFeedbackCapacity.Statement`.

For any $q$-ary independent erasure wiretap channel $W_{q,\varepsilon_B,\varepsilon_E} = \mathrm{QEC}_q(\varepsilon_B) \otimes \mathrm{QEC}_q(\varepsilon_E)$ with input alphabet $\mathcal{X} = \{0,\dots,q-1\}$, outputs $Y, Z \in \mathcal{X} \cup \{e\}$, and independent erasure probabilities $0 < \varepsilon_E \le \varepsilon_B < 1$, we prove an **unconditional converse valid for all randomized causal feedback codes under weak secrecy**:
$$
C_s^{\mathrm{fb}}(W_{q,\varepsilon_B,\varepsilon_E})
\;\le\;
\frac{1 - \varepsilon_B}{1 - \varepsilon_B \varepsilon_E}
\Bigl(h_2(\varepsilon_B) + (1 - \varepsilon_E)\varepsilon_B \log_2 q + d^*(q, \varepsilon_B, \varepsilon_E)\Bigr),
$$
where
$$
d^*(q, \varepsilon_B, \varepsilon_E)
\;:=\;
\max_{\gamma \ge 0}\, \min\Bigl\{
\varepsilon_E(1 - \varepsilon_B)\log_2 q - (1 - \varepsilon_E)\gamma,\;\;
h_2\!\Bigl(\min\!\Bigl(\tfrac{1}{2},\,\sqrt{\tfrac{\ln 2}{2}\gamma}\Bigr)\Bigr) + \tfrac{\log_2 q}{2}\sqrt{\tfrac{\ln 2}{2}\gamma}
\Bigr\}.
$$
Because $d^*(q, \varepsilon_B, \varepsilon_E) < \varepsilon_E(1 - \varepsilon_B)\log_2 q$ strictly whenever $0 < \varepsilon_E \le \varepsilon_B < 1$, this converse **strictly beats $\mathrm{AC}(W_{q,\varepsilon_B,\varepsilon_E})$** at every point of the crossing curve $h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B)\log_2 q = (1 - \varepsilon_B)\log_2 q$ with $0 < \varepsilon_E \le \varepsilon_B < 1$ (and on an open neighborhood thereof). In particular:

1. **Exact rational 16-ary counterexample:** For $W_{16, 1/2, 1/2} = \mathrm{QEC}_{16}(1/2) \otimes \mathrm{QEC}_{16}(1/2)$ ($|\mathcal{X}| = 16$, $|\mathcal{Y}| = |\mathcal{Z}| = 17$), $\mathrm{AC}(W_{16,1/2,1/2}) = 2$ exactly, while an elementary two-case split at $\gamma_0 = 1/16$ gives $C_s^{\mathrm{fb}}(W_{16,1/2,1/2}) \le \frac{95}{48} < 2$ (and optimizing $\gamma$ yields $C_s^{\mathrm{fb}} \le 1.974819 < 2$, gap $> 0.02518$).
2. **Binary-input counterexample:** For the equal independent binary erasure wiretap channel $W_{2, 8/45, 8/45} = \mathrm{BEC}(8/45) \otimes \mathrm{BEC}(8/45)$ ($|\mathcal{X}| = 2$, $|\mathcal{Y}| = |\mathcal{Z}| = 3$),
   $$
   C_s^{\mathrm{fb}}(W_{2, 8/45, 8/45}) \;\le\; 0.820767 \;<\; 0.821364 \;=\; \mathrm{AC}(W_{2, 8/45, 8/45}),
   $$
   and at $\varepsilon_B = \varepsilon_E = 89/500 = 0.178$, $C_s^{\mathrm{fb}} \le 0.821270 < 0.821998 = \mathrm{AC}$ (gap $> 7.28 \times 10^{-4}$).

The proof is completely self-contained and elementary: it combines (i) exact causal erasure chain-rule identities for randomized feedback encoders, (ii) a single-letterized conditional erasure bound on $H(Z^n \mid Y^n, M)$, (iii) Shearer's lemma coupled with the feedback information $I(X^n; B^n)$, and (iv) Marton's sequential maximal coupling (proved from binary Pinsker's inequality) bounding the output-entropy asymmetry $H(Y^n \mid B^n) - H(\tilde{Y}^n \mid \tilde{B}^n)$ between the feedback-correlated erasure mask $B^n$ and an independent erasure mask $\tilde{B}^n$.

---

## Setup and Prior Attempts

Let $q \ge 2$ be an integer and $0 < \varepsilon_E \le \varepsilon_B < 1$. The **independent $q$-ary erasure wiretap channel** $W = W_{q,\varepsilon_B,\varepsilon_E}$ has input alphabet $\mathcal{X} = \{0,\dots,q-1\}$ and output alphabets $\mathcal{Y} = \mathcal{Z} = \mathcal{X} \cup \{e\}$ with transition kernel $W(y, z \mid x) = P_B(y \mid x) P_E(z \mid x)$, where $P_B(x \mid x) = 1 - \varepsilon_B$, $P_B(e \mid x) = \varepsilon_B$, and $P_E(x \mid x) = 1 - \varepsilon_E$, $P_E(e \mid x) = \varepsilon_E$.

Under the operational model of Ahlswede–Cai (2006) (and `WiretapWithFeedbackCapacity.lean`), a length-$n$ randomized causal feedback code for $M$ equiprobable messages consists of:
- a finite local-randomness alphabet $\mathcal{R}$ with distribution $P_{\mathrm{rand}}$,
- causal encoding functions $\mathrm{enc}_i : \{1,\dots,M\} \times \mathcal{R} \times \mathcal{Y}^{i-1} \to \mathcal{X}$ for $i = 1,\dots,n$,
- a decoder $\mathrm{dec} : \mathcal{Y}^n \to \{1,\dots,M\}$.

Equivalently, we realize the joint distribution on $(M, R_A, B^n, E^n, X^n, Y^n, Z^n)$ by taking $M \sim \mathrm{Unif}(\{1,\dots,M\})$, $R_A \sim P_{\mathrm{rand}}$, $B^n \sim \mathrm{Bern}(\varepsilon_B)^{\otimes n}$, and $E^n \sim \mathrm{Bern}(\varepsilon_E)^{\otimes n}$ **mutually independent**, and defining recursively for $i = 1, \dots, n$:
$$
X_i := \mathrm{enc}_i(M, R_A, Y^{i-1}), \qquad
Y_i := \begin{cases} X_i & \text{if } B_i = 0, \\ e & \text{if } B_i = 1, \end{cases} \qquad
Z_i := \begin{cases} X_i & \text{if } E_i = 0, \\ e & \text{if } E_i = 1. \end{cases}
$$
It is immediate by induction on $i$ that the marginal law of $(M, Y^n, Z^n)$ equals
$$
Q(m, y^n, z^n) = \frac{1}{M} \sum_{r \in \mathcal{R}} P_{\mathrm{rand}}(r) \prod_{i=1}^n W\bigl(y_i, z_i \;\big|\; \mathrm{enc}_i(m, r, y^{i-1})\bigr).
$$
All logarithms and entropies are in base $2$, and $h_2(p) := -p \log_2 p - (1-p)\log_2(1-p)$ for $p \in [0, 1]$.

**Relation to prior attempts:**
- `2026-12-02-codex-open-quantum.md` derived an additive-group feedback-key achievable lower bound.
- `2026-12-03-codex-attack-wiretap-feedback.md` established the causal-strategy regularization, tensorization of the optimized AC lower bound on nonadaptive blocks, and refuted the entropy step in Dai et al.'s public-codebook construction.
- `2026-12-05-claude-opus-5-5-noise-difference-converse.md` proved the output-entropy asymmetry converse $R \le \frac{1}{n}[H(Y^n) - H(Z^n)] + H(Z \mid X, Y)$ for **deterministic** encoders (zero private randomness) on additive-noise channels and posed whether feedback-created output-entropy asymmetry can reach the AC gap. Our approach (a) removes the deterministic-encoder restriction completely on erasure channels via exact causal erasure identities, and (b) proves an unconditional, blocklength-independent upper bound on the output-entropy asymmetry $d_n = \frac{1}{n}[H(Y^n \mid B^n) - H(Z^n \mid E^n)]$ via Shearer's lemma and Marton's transportation coupling, settling the Ahlswede–Cai tightness question negatively.

---

## Claims and Proofs

### Claim 1 `[proved]`: Exact Ahlswede–Cai value for $W_{q,\varepsilon_B,\varepsilon_E}$

For any $q \ge 2$ and $\varepsilon_B, \varepsilon_E \in (0, 1)$,
$$
\mathrm{AC}(W_{q,\varepsilon_B,\varepsilon_E}) = \min\Bigl\{(1 - \varepsilon_B)\log_2 q,\;\; h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B)\log_2 q\Bigr\},
$$
attained by the uniform input distribution $P_X = \mathrm{Unif}(\mathcal{X})$.

**Proof.** For any input distribution $P_X$ on $\mathcal{X}$, let $B \sim \mathrm{Bern}(\varepsilon_B)$ and $E \sim \mathrm{Bern}(\varepsilon_E)$ be independent of $X$ and of each other. Since $B = \mathbf{1}[Y = e]$ is determined by $Y$ and independent of $X$:
$$
H(Y) = H(B) + H(Y \mid B) = h_2(\varepsilon_B) + (1 - \varepsilon_B) H(X), \qquad H(Y \mid X) = H(B \mid X) = h_2(\varepsilon_B),
$$
so $I(X; Y) = (1 - \varepsilon_B) H(X)$. Likewise, conditioning on $Z$: when $Z = x \in \mathcal{X}$ (probability $(1 - \varepsilon_E) P_X(x)$), $X = x$ deterministically so $H(Y \mid Z = x) = H(B) = h_2(\varepsilon_B)$; when $Z = e$ (probability $\varepsilon_E$), $Z$ reveals nothing about $X$, so $H(Y \mid Z = e) = H(Y) = h_2(\varepsilon_B) + (1 - \varepsilon_B) H(X)$. Averaging gives
$$
H(Y \mid Z) = h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B) H(X).
$$
Both $I(X; Y)$ and $H(Y \mid Z)$ are nondecreasing affine functions of $H(X) \in [0, \log_2 q]$, so their minimum is maximized at $H(X) = \log_2 q$ (uniform $P_X$). $\square$

---

### Claim 2 `[proved]`: Exact causal erasure identities and conditional erasure bound (for all randomized encoders)

For any length-$n$ randomized causal feedback code on $W_{q,\varepsilon_B,\varepsilon_E}$, define
$$
S_n := \frac{1}{n} \sum_{i=1}^n H(X_i \mid Y^{i-1}, M), \qquad d_n := \frac{1}{n}\bigl[H(Y^n \mid B^n) - H(Z^n \mid E^n)\bigr].
$$
Then:
1. $H(Y^n) = n h_2(\varepsilon_B) + H(Y^n \mid B^n)$ and $H(Z^n) = n h_2(\varepsilon_E) + H(Z^n \mid E^n)$.
2. $H(Y^n \mid B^n) = (1 - \varepsilon_B) \sum_{i=1}^n H(X_i \mid Y^{i-1}) \le n(1 - \varepsilon_B)\log_2 q$.
3. $H(Y^n \mid M) = n h_2(\varepsilon_B) + n(1 - \varepsilon_B) S_n$, hence $I(M; Y^n) = H(Y^n \mid B^n) - n(1 - \varepsilon_B) S_n \le n(1 - \varepsilon_B)(\log_2 q - S_n)$.
4. $H(Z^n \mid Y^n, M) \le n h_2(\varepsilon_E) + n(1 - \varepsilon_E)\varepsilon_B S_n$.
5. Combining (1)–(4), every randomized causal feedback code obeys
   $$
   \frac{1 - \varepsilon_B \varepsilon_E}{1 - \varepsilon_B}\cdot \frac{I(M; Y^n)}{n} - \frac{I(M; Z^n)}{n}
   \;\le\;
   h_2(\varepsilon_B) + (1 - \varepsilon_E)\varepsilon_B \log_2 q + d_n.
   $$

**Proof.**
**(1)** Since $B_i = \mathbf{1}[Y_i = e]$ is a deterministic function of $Y_i$, $H(Y^n) = H(B^n, Y^n) = H(B^n) + H(Y^n \mid B^n) = n h_2(\varepsilon_B) + H(Y^n \mid B^n)$ because $B^n \sim \mathrm{Bern}(\varepsilon_B)^{\otimes n}$. The identity for $Z^n$ is identical.

**(2) and (3)** By induction on $k$, $(X_k, Y_k)$ is a deterministic function of $(M, R_A, B^k)$, so $(M, Y^{i-1}, X_i)$ is a deterministic function of $(M, R_A, B^{i-1})$. Since $B_i$ is independent of $(M, R_A, B^{i-1})$, we have $B_i \perp\!\!\!\perp (M, Y^{i-1}, X_i)$. Expanding by the chain rule:
$$
H(Y^n \mid M) = \sum_{i=1}^n H(Y_i \mid Y^{i-1}, M) = \sum_{i=1}^n \Bigl[H(B_i \mid Y^{i-1}, M) + H(Y_i \mid B_i, Y^{i-1}, M)\Bigr].
$$
For each $i$, $H(B_i \mid Y^{i-1}, M) = H(B_i) = h_2(\varepsilon_B)$. Given $B_i = 1$, $Y_i = e$ is constant so $H(Y_i \mid B_i = 1, Y^{i-1}, M) = 0$; given $B_i = 0$, $Y_i = X_i$ and $B_i \perp\!\!\!\perp (X_i, Y^{i-1}, M)$, so $H(Y_i \mid B_i = 0, Y^{i-1}, M) = H(X_i \mid Y^{i-1}, M)$. Summing over $i$ gives $H(Y^n \mid M) = n h_2(\varepsilon_B) + n(1 - \varepsilon_B) S_n$. Removing $M$ from the same calculation yields $H(Y^n) = n h_2(\varepsilon_B) + (1 - \varepsilon_B)\sum_{i=1}^n H(X_i \mid Y^{i-1})$; comparing with (1) gives (2), since $H(X_i \mid Y^{i-1}) \le \log_2 q$. Subtracting $H(Y^n \mid M)$ from $H(Y^n)$ yields $I(M; Y^n) = H(Y^n \mid B^n) - n(1 - \varepsilon_B) S_n \le n(1 - \varepsilon_B)(\log_2 q - S_n)$.

**(4)** Since $E^n$ is a deterministic function of $Z^n$ and $E^n \perp\!\!\!\perp (M, R_A, B^n)$ (hence $E^n \perp\!\!\!\perp (M, X^n, Y^n)$):
$$
H(Z^n \mid Y^n, M) = H(E^n \mid Y^n, M) + H(Z^n \mid E^n, Y^n, M) = n h_2(\varepsilon_E) + H(Z^n \mid E^n, Y^n, M).
$$
By the chain rule and the fact that dropping conditioning variables increases entropy:
$$
H(Z^n \mid E^n, Y^n, M) = \sum_{i=1}^n H(Z_i \mid Z^{i-1}, E^n, Y^n, M) \le \sum_{i=1}^n H(Z_i \mid E_i, Y^i, M).
$$
Because $E_i \perp\!\!\!\perp (X_i, Y^i, M)$, $Z_i = e$ when $E_i = 1$ (entropy $0$), and $Z_i = X_i$ when $E_i = 0$ (probability $1 - \varepsilon_E$), we have $H(Z_i \mid E_i, Y^i, M) = (1 - \varepsilon_E) H(X_i \mid Y^i, M)$. Next, because $B_i = \mathbf{1}[Y_i = e]$ is determined by $Y_i$:
- when $B_i = 0$ (probability $1 - \varepsilon_B$), $Y_i = X_i$ so $H(X_i \mid B_i = 0, Y_i, Y^{i-1}, M) = 0$;
- when $B_i = 1$ (probability $\varepsilon_B$), $Y_i = e$ is constant and $B_i \perp\!\!\!\perp (X_i, Y^{i-1}, M)$, so $H(X_i \mid B_i = 1, Y_i = e, Y^{i-1}, M) = H(X_i \mid Y^{i-1}, M)$.

Thus $H(X_i \mid Y^i, M) = \varepsilon_B H(X_i \mid Y^{i-1}, M)$, and summing over $i$ yields $H(Z^n \mid Y^n, M) \le n h_2(\varepsilon_E) + n(1 - \varepsilon_E)\varepsilon_B S_n$.

**(5)** Write the exact identity
$$
I(M; Y^n) - I(M; Z^n) = \bigl[H(Y^n) - H(Z^n)\bigr] + \bigl[H(Z^n \mid M) - H(Y^n \mid M)\bigr].
$$
Since $H(Z^n \mid M) - H(Y^n \mid M) = H(Z^n \mid Y^n, M) - H(Y^n \mid Z^n, M) \le H(Z^n \mid Y^n, M)$, applying (1) and (4) cancels $\pm n h_2(\varepsilon_E)$ identically:
$$
\frac{I(M; Y^n) - I(M; Z^n)}{n} \;\le\; h_2(\varepsilon_B) + d_n + (1 - \varepsilon_E)\varepsilon_B S_n.
$$
By (3), $S_n \le \log_2 q - \frac{1}{1 - \varepsilon_B}\cdot \frac{I(M; Y^n)}{n}$. Substituting this bound into the right-hand side and moving the $\frac{I(M; Y^n)}{n}$ term to the left-hand side (using $1 + \frac{(1 - \varepsilon_E)\varepsilon_B}{1 - \varepsilon_B} = \frac{1 - \varepsilon_B \varepsilon_E}{1 - \varepsilon_B}$) gives (5). $\square$

---

### Claim 3 `[proved]`: Shearer + feedback-information upper bound on $d_n$

Let $\gamma := \frac{1}{n} I(X^n; B^n) \ge 0$. For every length-$n$ causal feedback code on $W_{q,\varepsilon_B,\varepsilon_E}$ (for arbitrary $\varepsilon_B, \varepsilon_E \in (0, 1)$),
$$
d_n \;\le\; \varepsilon_E(1 - \varepsilon_B)\log_2 q - (1 - \varepsilon_E)\gamma.
$$

**Proof.** Since $E^n \sim \mathrm{Bern}(\varepsilon_E)^{\otimes n}$ is independent of $X^n$, for each fixed $e^n \in \{0, 1\}^n$ with non-erased coordinate set $S(e^n) := \{i : e_i = 0\}$, $Z^n$ given $E^n = e^n$ is in bijection with $X_{S(e^n)}$, so $H(Z^n \mid E^n = e^n) = H(X_{S(e^n)})$. By the chain rule and conditioning reducing entropy:
$$
H(X_{S(e^n)}) = \sum_{i \in S(e^n)} H\bigl(X_i \;\big|\; X_{S(e^n) \cap \{1,\dots,i-1\}}\bigr) \;\ge\; \sum_{i \in S(e^n)} H(X_i \mid X^{i-1}).
$$
Averaging over $E^n$ (where $\Pr(i \in S(E^n)) = 1 - \varepsilon_E$ for every $i$) yields Shearer's inequality:
$$
H(Z^n \mid E^n) \;\ge\; (1 - \varepsilon_E) \sum_{i=1}^n H(X_i \mid X^{i-1}) \;=\; (1 - \varepsilon_E) H(X^n).
$$
Next, because $Y^n$ is a deterministic function of $(X^n, B^n)$,
$$
H(Y^n \mid B^n) \;\le\; H(X^n \mid B^n) \;=\; H(X^n) - I(X^n; B^n),
$$
so $H(X^n) \ge H(Y^n \mid B^n) + I(X^n; B^n)$. Substituting into $H(Z^n \mid E^n) \ge (1 - \varepsilon_E) H(X^n)$ gives
$$
H(Y^n \mid B^n) - H(Z^n \mid E^n) \;\le\; \varepsilon_E H(Y^n \mid B^n) - (1 - \varepsilon_E) I(X^n; B^n) \;\le\; n \varepsilon_E (1 - \varepsilon_B)\log_2 q - n(1 - \varepsilon_E)\gamma,
$$
where the last step uses Claim 2(2). Dividing by $n$ finishes the proof. $\square$

---

### Claim 4 `[proved]`: Marton coupling upper bound on $d_n$ for $\varepsilon_E \le \varepsilon_B$

Suppose $0 < \varepsilon_E \le \varepsilon_B < 1$. Let $\gamma := \frac{1}{n} I(X^n; B^n) \ge 0$ and $\bar{p}^* := \sqrt{\frac{\ln 2}{2}\gamma}$. Then for every length-$n$ causal feedback code on $W_{q,\varepsilon_B,\varepsilon_E}$,
$$
d_n \;\le\; h_2\bigl(\min(\tfrac{1}{2}, \bar{p}^*)\bigr) + \frac{\log_2 q}{2}\,\bar{p}^*.
$$

**Proof.** We give a completely self-contained proof in four steps.

**Step 1 (Degradation for $\varepsilon_E \le \varepsilon_B$).** Let $\tilde{B}^n \sim \mathrm{Bern}(\varepsilon_B)^{\otimes n}$ be independent of $X^n$, and let $\tilde{Y}_i := X_i$ if $\tilde{B}_i = 0$ and $\tilde{Y}_i := e$ if $\tilde{B}_i = 1$. Since $\varepsilon_E \le \varepsilon_B$, we can couple $(E^n, \tilde{B}^n)$ independently of $X^n$ so that $E_i \le \tilde{B}_i$ everywhere (set $\tilde{B}_i = 1$ whenever $E_i = 1$, and flip $E_i = 0$ to $\tilde{B}_i = 1$ independently with probability $\frac{\varepsilon_B - \varepsilon_E}{1 - \varepsilon_E}$). Then for every realization $(e^n, \tilde{b}^n)$ of the coupling, $S(\tilde{b}^n) \subseteq S(e^n)$, so $H(X_{S(\tilde{b}^n)}) \le H(X_{S(e^n)})$. Taking expectations over $(E^n, \tilde{B}^n)$ (independent of $X^n$) gives
$$
H(Z^n \mid E^n) = \mathbb{E}[H(X_{S(E^n)})] \;\ge\; \mathbb{E}[H(X_{S(\tilde{B}^n)})] = H(\tilde{Y}^n \mid \tilde{B}^n).
$$
(When $\varepsilon_E = \varepsilon_B$, $E^n$ and $\tilde{B}^n$ already have identical distributions independent of $X^n$, so $H(Z^n \mid E^n) = H(\tilde{Y}^n \mid \tilde{B}^n)$ holds with equality.) Hence $n d_n \le H(Y^n \mid B^n) - H(\tilde{Y}^n \mid \tilde{B}^n)$.

**Step 2 (Binary Pinsker's inequality).** For any $a \in [0, 1]$ and $b \in (0, 1)$, let
$$
g(a) := a \ln\frac{a}{b} + (1 - a)\ln\frac{1 - a}{1 - b} - 2(a - b)^2.
$$
Then $g(b) = 0$, $g'(a) = \ln\frac{a(1-b)}{(1-a)b} - 4(a - b)$ satisfies $g'(b) = 0$, and $g''(a) = \frac{1}{a(1-a)} - 4 = \frac{(1 - 2a)^2}{a(1-a)} \ge 0$ for all $a \in (0, 1)$. By convexity and continuity at $a \in \{0, 1\}$, $g(a) \ge 0$ for all $a \in [0, 1]$, i.e.,
$$
|a - b| \;\le\; \sqrt{\frac{1}{2} D_{\mathrm{nat}}(\mathrm{Bern}(a) \,\|\, \mathrm{Bern}(b))} \;=\; \sqrt{\frac{\ln 2}{2} D_2(\mathrm{Bern}(a) \,\|\, \mathrm{Bern}(b))}.
$$

**Step 3 (Marton's sequential maximal coupling).** Write $P := P_{B^n} = \mathrm{Bern}(\varepsilon_B)^{\otimes n}$ (strictly positive everywhere on $\{0,1\}^n$). For each $x^n \in \mathcal{X}^n$ with $P_{X^n}(x^n) > 0$, let $Q_{x^n} := P_{B^n \mid X^n = x^n}$. Construct a joint distribution $\pi_{x^n}(b^n, \tilde{b}^n)$ on $\{0,1\}^n \times \{0,1\}^n$ sequentially for $i = 1, \dots, n$: given prefix $b^{i-1}$, let $a_i(b^{i-1}) := Q_{x^n}(B_i = 1 \mid B^{i-1} = b^{i-1})$ (setting $a_i = \varepsilon_B$ if $Q_{x^n}(b^{i-1}) = 0$) and draw $(B_i, \tilde{B}_i)$ from the explicit maximal binary coupling of $\mathrm{Bern}(a_i)$ and $\mathrm{Bern}(\varepsilon_B)$:
$$
\kappa_i(1, 1 \mid b^{i-1}) = \min(a_i, \varepsilon_B), \quad
\kappa_i(0, 0 \mid b^{i-1}) = \min(1 - a_i, 1 - \varepsilon_B),
$$
$$
\kappa_i(1, 0 \mid b^{i-1}) = \max(a_i - \varepsilon_B, 0), \quad
\kappa_i(0, 1 \mid b^{i-1}) = \max(\varepsilon_B - a_i, 0).
$$
Set $\pi_{x^n}(b^n, \tilde{b}^n) := \prod_{i=1}^n \kappa_i(b_i, \tilde{b}_i \mid b^{i-1})$. By induction on $n$, $\sum_{\tilde{b}^n} \pi_{x^n}(b^n, \tilde{b}^n) = \prod_i Q_{x^n}(b_i \mid b^{i-1}) = Q_{x^n}(b^n)$, and $\sum_{b^n} \pi_{x^n}(b^n, \tilde{b}^n) = \prod_i \mathrm{Bern}(\varepsilon_B)(\tilde{b}_i) = P(\tilde{b}^n)$ (because the $\tilde{b}_i$-marginal of $\kappa_i(\cdot, \cdot \mid b^{i-1})$ is $\mathrm{Bern}(\varepsilon_B)$ independently of $b^{i-1}$). Moreover, for each $i$, $\Pr_{\pi_{x^n}}(B_i \ne \tilde{B}_i \mid B^{i-1} = b^{i-1}) = |a_i(b^{i-1}) - \varepsilon_B|$. By Step 2, Cauchy–Schwarz / Jensen's inequality for $\sqrt{\cdot}$, and the chain rule for KL divergence against the product measure $P$:
$$
\mathbb{E}_{\pi_{x^n}}[d_H(B^n, \tilde{B}^n)]
= \sum_{i=1}^n \mathbb{E}_{Q_{x^n}}\bigl[|a_i(B^{i-1}) - \varepsilon_B|\bigr]
\le \sum_{i=1}^n \mathbb{E}_{Q_{x^n}}\!\Bigl[\sqrt{\tfrac{\ln 2}{2} D_2(\mathrm{Bern}(a_i(B^{i-1})) \,\|\, \mathrm{Bern}(\varepsilon_B))}\Bigr]
$$
$$
\le \sqrt{n \cdot \frac{\ln 2}{2} \sum_{i=1}^n \mathbb{E}_{Q_{x^n}}\!\Bigl[D_2(Q_{x^n, B_i \mid B^{i-1}} \,\|\, \mathrm{Bern}(\varepsilon_B))\Bigr]}
= \sqrt{\frac{n \ln 2}{2} D_2(Q_{x^n} \,\|\, P)}.
$$
Now define the joint law $\Pi(x^n, b^n, \tilde{b}^n) := P_{X^n}(x^n)\, \pi_{x^n}(b^n, \tilde{b}^n)$. Under $\Pi$:
- the marginal of $(X^n, B^n)$ is $P_{X^n, B^n}$;
- the marginal of $(X^n, \tilde{B}^n)$ is $P_{X^n} \otimes P$, so $\tilde{B}^n \sim \mathrm{Bern}(\varepsilon_B)^{\otimes n}$ is independent of $X^n$;
- setting $D_i := \mathbf{1}[B_i \ne \tilde{B}_i]$ and $\bar{p} := \frac{1}{n}\sum_{i=1}^n \Pr_\Pi(D_i = 1) = \frac{1}{n}\mathbb{E}_\Pi[d_H(B^n, \tilde{B}^n)]$, Jensen's inequality over $X^n$ gives
$$
\bar{p} \;\le\; \mathbb{E}_{X^n}\!\Bigl[\sqrt{\frac{\ln 2}{2 n} D_2(P_{B^n \mid X^n} \,\|\, P_{B^n})}\Bigr] \;\le\; \sqrt{\frac{\ln 2}{2 n} I(X^n; B^n)} \;=\; \sqrt{\frac{\ln 2}{2}\gamma} \;=\; \bar{p}^*.
$$

**Step 4 (Difference-mask entropy bound).** Under the coupling $\Pi$, define $V_i := X_i$ if $(B_i, \tilde{B}_i) = (0, 1)$, and $V_i := e$ otherwise. Then $Y_i$ is a deterministic function of $(B_i, \tilde{B}_i, \tilde{Y}_i, V_i)$ for every $i$: if $B_i = 1$, $Y_i = e$; if $B_i = 0$ and $\tilde{B}_i = 0$, $Y_i = X_i = \tilde{Y}_i$; if $B_i = 0$ and $\tilde{B}_i = 1$, $Y_i = X_i = V_i$. Also $\tilde{B}^n = B^n \oplus D^n$. Therefore:
$$
H(Y^n \mid B^n)
\;\le\; H(Y^n, \tilde{B}^n \mid B^n)
\;=\; H(D^n \mid B^n) + H(Y^n \mid B^n, \tilde{B}^n)
$$
$$
\le\; H(D^n) + H(\tilde{Y}^n, V^n \mid B^n, \tilde{B}^n)
\;\le\; \sum_{i=1}^n H(D_i) + H(\tilde{Y}^n \mid \tilde{B}^n) + \sum_{i=1}^n H(V_i \mid B_i, \tilde{B}_i).
$$
By concavity of $h_2$ on $[0, 1]$, $\sum_{i=1}^n H(D_i) = \sum_{i=1}^n h_2(\Pr(D_i = 1)) \le n h_2(\bar{p})$. For the last sum, $H(V_i \mid B_i = b, \tilde{B}_i = \tilde{b}) = 0$ unless $(b, \tilde{b}) = (0, 1)$, in which case $V_i = X_i \in \mathcal{X}$ has entropy at most $\log_2 q$; hence
$$
\sum_{i=1}^n H(V_i \mid B_i, \tilde{B}_i) \;\le\; (\log_2 q) \sum_{i=1}^n \Pr(B_i = 0, \tilde{B}_i = 1).
$$
Because $B_i$ and $\tilde{B}_i$ have the same marginal $\mathrm{Bern}(\varepsilon_B)$, we have $\Pr(B_i = 0, \tilde{B}_i = 1) = \Pr(B_i = 1, \tilde{B}_i = 0) = \frac{1}{2}\Pr(D_i = 1)$. Summing over $i$ yields $\sum_{i=1}^n \Pr(B_i = 0, \tilde{B}_i = 1) = \frac{n}{2}\bar{p}$. Combining with Step 1 gives
$$
d_n \;\le\; \frac{H(Y^n \mid B^n) - H(\tilde{Y}^n \mid \tilde{B}^n)}{n} \;\le\; h_2(\bar{p}) + \frac{\log_2 q}{2}\,\bar{p}.
$$
Finally, since $\bar{p} \le \bar{p}^*$, $h_2$ is nondecreasing on $[0, 1/2]$, and $h_2(\bar{p}) \le 1 = h_2(1/2)$ everywhere on $[0, 1]$, we obtain $h_2(\bar{p}) \le h_2(\min(1/2, \bar{p}^*))$, completing the proof. $\square$

---

### Claim 5 `[proved]`: Universal secrecy-capacity converse and disproof of the Ahlswede–Cai conjecture

1. **General converse:** For all integers $q \ge 2$ and all $0 < \varepsilon_E \le \varepsilon_B < 1$,
   $$
   C_s^{\mathrm{fb}}(W_{q,\varepsilon_B,\varepsilon_E})
   \;\le\;
   U(q, \varepsilon_B, \varepsilon_E)
   \;:=\;
   \frac{1 - \varepsilon_B}{1 - \varepsilon_B \varepsilon_E}\Bigl(h_2(\varepsilon_B) + (1 - \varepsilon_E)\varepsilon_B \log_2 q + d^*(q, \varepsilon_B, \varepsilon_E)\Bigr),
   $$
   where
   $$
   d^*(q, \varepsilon_B, \varepsilon_E) := \max_{\gamma \ge 0} \min\Bigl\{\varepsilon_E(1 - \varepsilon_B)\log_2 q - (1 - \varepsilon_E)\gamma,\;\; h_2\bigl(\min(\tfrac{1}{2}, \sqrt{\tfrac{\ln 2}{2}\gamma})\bigr) + \tfrac{\log_2 q}{2}\sqrt{\tfrac{\ln 2}{2}\gamma}\Bigr\}.
   $$
2. **Strict gap at every crossing with $\varepsilon_E \le \varepsilon_B$:** For every $(q, \varepsilon_B, \varepsilon_E)$ with $q \ge 2$ and $0 < \varepsilon_E \le \varepsilon_B < 1$, we have $d^*(q, \varepsilon_B, \varepsilon_E) < \varepsilon_E(1 - \varepsilon_B)\log_2 q$ strictly. Consequently, whenever $h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B)\log_2 q = (1 - \varepsilon_B)\log_2 q$ (with $0 < \varepsilon_E \le \varepsilon_B < 1$),
   $$
   C_s^{\mathrm{fb}}(W_{q,\varepsilon_B,\varepsilon_E}) \;\le\; U(q, \varepsilon_B, \varepsilon_E) \;<\; (1 - \varepsilon_B)\log_2 q \;=\; \mathrm{AC}(W_{q,\varepsilon_B,\varepsilon_E}).
   $$
3. **Explicit elementary disproof ($q = 16$, $\varepsilon_B = \varepsilon_E = 1/2$):** For $W_{16, 1/2, 1/2}$, $\mathrm{AC}(W_{16,1/2,1/2}) = 2$, while
   $$
   C_s^{\mathrm{fb}}(W_{16, 1/2, 1/2}) \;\le\; U(16, 1/2, 1/2) \;=\; 1.97481877\ldots \;<\; \frac{95}{48} \;<\; 2 \;=\; \mathrm{AC}(W_{16, 1/2, 1/2}).
   $$
4. **Explicit binary-input disproof ($q = 2$, $\varepsilon_B = \varepsilon_E = 8/45$ and $89/500$):**
   $$
   C_s^{\mathrm{fb}}(W_{2, 8/45, 8/45}) \;\le\; 0.82076627 \;<\; 0.82136428 \;=\; \mathrm{AC}(W_{2, 8/45, 8/45}),
   $$
   $$
   C_s^{\mathrm{fb}}(W_{2, 89/500, 89/500}) \;\le\; 0.82126954 \;<\; 0.82199819 \;=\; \mathrm{AC}(W_{2, 89/500, 89/500}).
   $$
   Hence `InfoTheory.Problems.WiretapWithFeedbackCapacity.Statement` is **false**.

**Proof.**
**(1)** Let $R > 0$ be any achievable secrecy rate (`IsWiretapFeedbackAchievable W R`), fix any $\varepsilon \in (0, 1)$, and choose $n \ge \max(N, \lceil 1/R \rceil)$ so that $M = \lfloor 2^{nR} \rfloor \ge 2^{nR - 1}$, i.e., $\frac{\log_2 M}{n} \ge R - \frac{1}{n}$. By Fano's inequality for $\Pr(\mathrm{dec}(Y^n) \ne M) \le \varepsilon$,
$$
H(M \mid Y^n) \le 1 + \varepsilon \log_2 M \implies \frac{I(M; Y^n)}{n} \ge (1 - \varepsilon)\frac{\log_2 M}{n} - \frac{1}{n} \ge (1 - \varepsilon)\Bigl(R - \frac{1}{n}\Bigr) - \frac{1}{n}.
$$
Together with weak secrecy $\frac{I(M; Z^n)}{n} \le \varepsilon$, Claim 2(5), Claim 3, and Claim 4 yield
$$
\frac{1 - \varepsilon_B \varepsilon_E}{1 - \varepsilon_B}\Bigl[(1 - \varepsilon)\Bigl(R - \frac{1}{n}\Bigr) - \frac{1}{n}\Bigr] - \varepsilon
\;\le\; h_2(\varepsilon_B) + (1 - \varepsilon_E)\varepsilon_B \log_2 q + d^*(q, \varepsilon_B, \varepsilon_E).
$$
Letting $n \to \infty$ and then $\varepsilon \downarrow 0$ yields $R \le U(q, \varepsilon_B, \varepsilon_E)$. Since $R = 0$ is achievable, taking the supremum over all achievable $R$ gives $C_s^{\mathrm{fb}}(W_{q,\varepsilon_B,\varepsilon_E}) \le U(q, \varepsilon_B, \varepsilon_E)$.

**(2)** Let $b_1(\gamma) := \varepsilon_E(1 - \varepsilon_B)\log_2 q - (1 - \varepsilon_E)\gamma$ and $b_2(\gamma) := h_2(\min(1/2, \sqrt{\frac{\ln 2}{2}\gamma})) + \frac{\log_2 q}{2}\sqrt{\frac{\ln 2}{2}\gamma}$. Because $b_1$ is strictly decreasing with $b_1(0) = \varepsilon_E(1 - \varepsilon_B)\log_2 q > 0$, while $b_2$ is continuous, nondecreasing, and $b_2(0) = 0 < b_1(0)$, their unique crossing point $\gamma^* > 0$ satisfies $d^*(q,\varepsilon_B,\varepsilon_E) = b_1(\gamma^*) < b_1(0) = \varepsilon_E(1 - \varepsilon_B)\log_2 q$. When $h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B)\log_2 q = (1 - \varepsilon_B)\log_2 q$, substituting $d^* < \varepsilon_E(1 - \varepsilon_B)\log_2 q$ gives
$$
h_2(\varepsilon_B) + (1 - \varepsilon_E)\varepsilon_B \log_2 q + d^*
\;<\;
(1 - \varepsilon_B)\log_2 q + (1 - \varepsilon_E)\varepsilon_B \log_2 q
\;=\;
(1 - \varepsilon_B \varepsilon_E)\log_2 q,
$$
and multiplying by $\frac{1 - \varepsilon_B}{1 - \varepsilon_B \varepsilon_E}$ yields $U(q, \varepsilon_B, \varepsilon_E) < (1 - \varepsilon_B)\log_2 q = \mathrm{AC}(W_{q,\varepsilon_B,\varepsilon_E})$.

**(3)** Set $q = 16$, $\varepsilon_B = \varepsilon_E = 1/2$. Then $\log_2 q = 4$, $h_2(1/2) = 1$, so by Claim 1:
$$
\mathrm{AC}(W_{16,1/2,1/2}) = \min\Bigl\{\tfrac{1}{2}\cdot 4,\;\; 1 + \tfrac{1}{4}\cdot 4\Bigr\} = 2.
$$
In Claim 5(1), $\frac{1 - \varepsilon_B}{1 - \varepsilon_B\varepsilon_E} = \frac{2}{3}$, $h_2(1/2) + (1/2)(1/2)(4) = 2$, $b_1(\gamma) = 1 - \frac{1}{2}\gamma$, and $b_2(\gamma) = h_2(\min(1/2, \sqrt{\frac{\ln 2}{2}\gamma})) + 2\sqrt{\frac{\ln 2}{2}\gamma}$. Split at $\gamma_0 = \frac{1}{16}$:
- If $\gamma \ge \frac{1}{16}$, then $d_n \le b_1(\gamma) \le 1 - \frac{1}{32} = \frac{31}{32}$.
- If $\gamma < \frac{1}{16}$, then $\sqrt{\frac{\ln 2}{2}\gamma} < \sqrt{\frac{0.6932}{32}} < 0.1472 < 0.15 < \frac{1}{2}$, so
  $$
  d_n \;\le\; h_2(0.15) + 2(0.15) \;<\; 0.6099 + 0.30 \;=\; 0.9099 \;<\; \frac{31}{32} = 0.96875.
  $$
Thus $d^*(16, 1/2, 1/2) \le \frac{31}{32}$, giving $C_s^{\mathrm{fb}}(W_{16,1/2,1/2}) \le \frac{2}{3}\bigl(2 + \frac{31}{32}\bigr) = \frac{95}{48} = 1.979166\ldots < 2 = \mathrm{AC}(W_{16,1/2,1/2})$. Solving $b_1(\gamma^*) = b_2(\gamma^*)$ directly to 60-digit precision yields $\gamma^* \approx 0.075544$, $d^* \approx 0.962228$, and $U(16, 1/2, 1/2) \approx 1.974819$.

**(4)** Verified to 60-digit precision by `code/verify_wiretap_feedback.py` using the monotone bracket $d^* \le \max(b_1(\gamma_{\mathrm{lo}}), b_2(\gamma_{\mathrm{hi}}))$ with $\gamma_{\mathrm{lo}} < \gamma^* < \gamma_{\mathrm{hi}}$: for $q = 2, \varepsilon_B = \varepsilon_E = 8/45$, $\mathrm{AC} = 0.8213642797\ldots > 0.8207662666\ldots = U$; for $q = 2, \varepsilon_B = \varepsilon_E = 89/500$, $\mathrm{AC} = 0.8219981862\ldots > 0.8212695316\ldots = U$. $\square$

---

## Intuitive Explanation and Sanity Check

Why does the Ahlswede–Cai upper bound fail on $W_{16,1/2,1/2}$ (and $\mathrm{BEC}(8/45) \otimes \mathrm{BEC}(8/45)$)?
- Reaching $\mathrm{AC} = (1 - \varepsilon_B)\log_2 q = h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B)\log_2 q$ requires **simultaneously** (i) transmitting fresh message information at Bob's full point-to-point capacity $(1 - \varepsilon_B)\log_2 q$ (so $S_n \approx 0$, forcing $H(Z^n \mid Y^n, M) \approx n h_2(\varepsilon_E)$), and (ii) maintaining an output-entropy asymmetry $d_n = \frac{1}{n}[H(Y^n \mid B^n) - H(Z^n \mid E^n)] \approx \varepsilon_E(1 - \varepsilon_B)\log_2 q$.
- By Shearer's lemma (Claim 3), achieving $d_n \approx \varepsilon_E(1 - \varepsilon_B)\log_2 q$ forces $I(X^n; B^n) = o(n)$ (nearly **zero** statistical dependence between the channel input $X^n$ and Bob's erasure pattern $B^n$).
- Yet by Marton's transportation coupling (Claim 4), when $I(X^n; B^n) = o(n)$ and $\varepsilon_E \le \varepsilon_B$, Bob's erasure mask $B^n$ can be coupled within Hamming distance $o(n)$ to an independent mask $\tilde{B}^n$ that is degraded relative to Eve's mask $E^n$, forcing $d_n \le o(1) \ll \varepsilon_E(1 - \varepsilon_B)\log_2 q$ — a quantitative contradiction.

**Sanity check against rate-unlimited active secret feedback ($R_f = \infty$):** If Bob were allowed to inject independent local randomness over a separate secure feedback link of rate $R_f = \infty$ (the model of Ardestanizadeh–Franceschetti–Javidi–Kim 2009), then $C_s(R_f = \infty) = C_B = (1 - \varepsilon_B)\log_2 q = 2$ on $W_{16,1/2,1/2}$ by one-time padding. Our proof respects this boundary cleanly: with an external secret key $K_B$ known to Alice and Bob (independent of $B^n, E^n$), Bob decodes $M$ from $(Y^n, K_B)$ rather than $Y^n$ alone, so Claim 2(3) breaks ($H(Y^n \mid M)$ no longer equals $H(Y^n \mid M, K_B)$ and $S_n$ need not vanish at $R = C_B$). Under passive causal output feedback $X_i = \mathrm{enc}_i(M, R_A, Y^{i-1})$ (the Ahlswede–Cai 2006 model), however, Bob's only randomness is $B^n$, and the proof applies unconditionally.

---

## Dead Ends

1. **Direct Shearer bound without $I(X^n; B^n)$:** Bounding $H(Z^n \mid E^n) \ge (1 - \varepsilon_E) H(X^n) \ge (1 - \varepsilon_E) H(Y^n \mid B^n)$ without retaining the $- (1 - \varepsilon_E) I(X^n; B^n)$ slack yields $d_n \le \varepsilon_E(1 - \varepsilon_B)\log_2 q$. Substituting this into Claim 2(5) touches $\mathrm{AC}$ identically along the entire crossing curve $h_2(\varepsilon_B) + \varepsilon_E(1 - \varepsilon_B)\log_2 q = (1 - \varepsilon_B)\log_2 q$ and is $\ge \mathrm{AC}$ everywhere else. The obstruction is that Shearer's lemma alone cannot distinguish a feedback-correlated erasure mask $B^n$ from an independent mask $\tilde{B}^n$.
2. **Conjecturing $\Delta_n(\varepsilon_B, \varepsilon_E) = 0$ for small $\varepsilon_E < \varepsilon_B$:** Numerical tests at $n = 2$ initially suggested $\Delta_2(0.20, 0.08) = 0$, tempting a conjecture that $\sup_n \Delta_n / n = 0$ whenever $\varepsilon_E$ is small enough relative to $\varepsilon_B$. This is **false**: a single-bit repeat-until-ACK strategy with rare trigger probability $p \to 0$ achieves $\lim_{p \to 0} \frac{H(Y^n \mid B^n) - H(Z^n \mid E^n)}{p \log_2(1/p)} = (1 - \varepsilon_B^n) - (1 - \varepsilon_E)\frac{1 - (\varepsilon_B\varepsilon_E)^n}{1 - \varepsilon_B\varepsilon_E} \to \frac{\varepsilon_E(1 - \varepsilon_B)}{1 - \varepsilon_B\varepsilon_E} > 0$ for every $\varepsilon_B, \varepsilon_E \in (0, 1)$, so $\sup_n \Delta_n/n > 0$ for all $\varepsilon_B, \varepsilon_E \in (0, 1)$. Thus one cannot prove $d_n \le 0$; one must prove $d_n \le d^* < \varepsilon_E(1 - \varepsilon_B)\log_2 q$, which is exactly what the Shearer–Marton tradeoff achieves.
3. **Comparing $H(Y^n \mid B^n)$ and $H(\tilde{Y}^n \mid \tilde{B}^n)$ via Fannes–Audenaert continuity on $P_{X^n, B^n}$:** Applying standard $L^1$ entropy continuity directly to $P_{X^n, B^n}$ vs. $P_{X^n} \otimes P_{B^n}$ loses a factor of $\log_2 |\mathcal{X}|^n = n \log_2 q$, giving a vacuous $O(n \sqrt{n\gamma})$ bound. Marton's sequential maximal coupling avoids this completely because it bounds expected Hamming distance $\mathbb{E}[d_H(B^n, \tilde{B}^n)] \le \sqrt{\frac{n \ln 2}{2} I(X^n; B^n)}$, which scales as $O(n \sqrt{\gamma})$ linearly in $n$.

---

## Verification

The script `code/verify_wiretap_feedback.py` was executed (`python3 attempts/wiretap-with-feedback-capacity/code/verify_wiretap_feedback.py`, exit code `0`) and verified:

1. **Elementary rational two-case split on $W_{16,1/2,1/2}$** at $\gamma_0 = 1/16$: $\mathrm{AC} = 2$ exactly, $C_s^{\mathrm{fb}} \le 95/48 = 1.97916667 < 2$ (gap $\ge 1/48$).
2. **60-digit `Decimal` certified monotone brackets** for $U(q, \varepsilon_B, \varepsilon_E) < \mathrm{AC}(q, \varepsilon_B, \varepsilon_E)$ across 8 explicit rational channels:

| Channel | $\mathrm{AC}(W)$ | Upper bound $U(W)$ | Certified gap $\mathrm{AC} - U$ |
|---|---:|---:|---:|
| $\mathrm{QEC}_{16}(1/2) \otimes \mathrm{QEC}_{16}(1/2)$ | $2.0000000000$ | $1.9748187745$ | $+0.0251812255$ |
| $\mathrm{QEC}_{8}(427/1000) \otimes \mathrm{QEC}_{8}(427/1000)$ | $1.7185816584$ | $1.7019736895$ | $+0.0166079689$ |
| $\mathrm{QEC}_{4}(13/40) \otimes \mathrm{QEC}_{4}(13/40)$ | $1.3484861225$ | $1.3419277628$ | $+0.0065583598$ |
| $\mathrm{BEC}(89/500) \otimes \mathrm{BEC}(89/500)$ | $0.8219981862$ | $0.8212695316$ | $+0.0007286545$ |
| $\mathrm{BEC}(9/50) \otimes \mathrm{BEC}(1706/10000)$ | $0.8199690457$ | $0.8193171975$ | $+0.0006518482$ |
| $\mathrm{BEC}(8/45) \otimes \mathrm{BEC}(8/45)$ | $0.8213642797$ | $0.8207662666$ | $+0.0005980130$ |
| $\mathrm{BEC}(71/400) \otimes \mathrm{BEC}(71/400)$ | $0.8205710722$ | $0.8201360996$ | $+0.0004349726$ |
| $\mathrm{BEC}(1/5) \otimes \mathrm{BEC}(9759/100000)$ | $0.8000000000$ | $0.7998317617$ | $+0.0001682383$ |

3. **Direct numerical audit of every proof step on 300 random randomized causal feedback codes** ($n = 2, 3$; $q = 2, 3$; both $\varepsilon_E = \varepsilon_B$ and $\varepsilon_E < \varepsilon_B$), explicitly constructing the full joint distribution $(M, R_A, B^n, E^n, X^n, Y^n, Z^n)$ and Marton's sequential coupling $\Pi(x^n, b^n, \tilde{b}^n)$ and asserting every identity, coupling marginal, and inequality in Claims 2–4 to tolerance $10^{-11}$. All 300 tests passed.

*(Note: A Lean 4 formalization of `theorem disproof : ¬ InfoTheory.Problems.WiretapWithFeedbackCapacity.Statement` using the elementary $W_{16,1/2,1/2}$ proof has not yet been written; the proof uses only Fano, chain rules, Shearer's lemma, binary Pinsker, and sequential binary maximal couplings, all of whose primitives already exist in `InfoTheory.Bridge`.)*

---

## Novelty Check

We checked the problem statement's reference list (Ahlswede–Cai 2006, Lai–El Gamal–Poor 2008, Ardestanizadeh–Franceschetti–Javidi–Kim 2009, Cohen–Kramer 2013, Bassi–Piantanida–Shamai 2019), all three prior attempts in `attempts/wiretap-with-feedback-capacity/`, and web searches on `"wiretap channel" "feedback" "Ahlswede" "Cai" "erasure"`, `"Ardestanizadeh" "wiretap" "feedback" "H(Y|Z)"`, and `"wiretap" "feedback" "strictly less" OR "not tight" "H(Y|Z)"`. No prior work establishes a strict converse $C_s^{\mathrm{fb}}(W) < \max_{P_X} \min\{I(X; Y), H(Y \mid Z)\}$ for any discrete memoryless wiretap channel with noiseless causal output feedback, nor combines Shearer's lemma with Marton's transportation coupling to bound feedback-induced output-entropy asymmetry.

---

## What Remains Open

1. **Lean 4 certification:** Formalizing `theorem disproof : ¬ InfoTheory.Problems.WiretapWithFeedbackCapacity.Statement` in `lean/InfoTheory/Solutions/WiretapWithFeedbackCapacity.lean` using the elementary $q = 16, \varepsilon_B = \varepsilon_E = 1/2$ proof (where $\mathrm{AC} = 2$ and $\gamma_0 = 1/16$ gives $C_s^{\mathrm{fb}} \le 95/48 < 2$).
2. **Exact single-letter characterization:** While we have proved that the Ahlswede–Cai bound $\max_{P_X}\min\{I(X; Y), H(Y \mid Z)\}$ is **strictly loose** for non-degraded DM wiretap channels (even for equal independent binary erasure channels), determining the exact secrecy capacity $C_s^{\mathrm{fb}}(W)$ of general non-degraded wiretap channels with noiseless output feedback — including independent BECs and independent BSCs — remains open.
3. **Extending the Shearer–Marton converse to BSCs and general DM wiretap channels:** Replacing binary erasures by binary symmetric noise (where $B^n$ is not directly determined by $Y^n$) and tightening the Marton constant (e.g., via Ordentlich–Weinberger strong Pinsker constants or sharper transportation inequalities for $H(Y^n \mid B^n) - H(\tilde{Y}^n \mid \tilde{B}^n)$) are natural next steps.

---

## References

- R. Ahlswede and N. Cai, "Transmission, identification and common randomness capacities for wire-tap channels with secure feedback from the decoder," *General Theory of Information Transfer and Combinatorics*, LNCS **4123**, 258–275 (2006).
- E. Ardestanizadeh, M. Franceschetti, T. Javidi, and Y.-H. Kim, "Wiretap channel with secure rate-limited feedback," *IEEE Trans. Inf. Theory* **55**(12), 5353–5361 (2009).
- L. Lai, H. El Gamal, and H. V. Poor, "The wiretap channel with feedback: Encryption over the channel," *IEEE Trans. Inf. Theory* **54**(11), 5059–5067 (2008).
- K. Marton, "A simple distance measure for finite-state Markov chains," *Ann. Probab.* **14**(3), 1077–1081 (1986); "Bounding $\bar{d}$-distance by informational divergence: a method to prove measure concentration," *Ann. Probab.* **24**(2), 857–866 (1996).
- F. R. K. Chung, R. L. Graham, P. Frankl, and J. B. Shearer, "Some intersection theorems for ordered sets and graphs," *J. Combin. Theory Ser. A* **43**(1), 23–37 (1986).
- Prior repository attempts: `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-wiretap-feedback.md`, `2026-12-05-claude-opus-5-5-noise-difference-converse.md`.
