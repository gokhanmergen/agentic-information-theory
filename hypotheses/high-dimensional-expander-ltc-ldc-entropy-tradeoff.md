---
id: high-dimensional-expander-ltc-ldc-entropy-tradeoff
title: "Information-Theoretic Entropy–Expansion Tradeoff Separating High-Dimensional-Expander LTCs from Locally Correctable and Decodable Codes"
status: active-priority
kind: conjecture-bridge
category: coding-theory
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 1
score_impact: 9
score_novelty: 7
score_falsifiability: 8
score_tractability: 7
score_evidence: 6
related_problems: [locally-decodable-codes-3-query, locally-correctable-codes-constant-rate, orbital-codes-capacity]
tags: [coding-theory, locally-testable-codes, locally-correctable-codes, locally-decodable-codes, high-dimensional-expanders, kikuchi-graphs, orbital-codes]
summary: "Proposes a unified rate–query entropy law log(n/k) ≥ γ log(n) / (log(q+1))² for binary linear q-query LCCs—simultaneously matching Reed–Muller at constant q and the KMRS barrier q = exp(Õ(√log n)) at constant rate, thereby ruling out polylog-query constant-rate binary LCCs—and explains via local-vs-global matching entropy expansion why HDX c³-LTCs escape it while transitive/1-orbital symmetries inherit the LCC bottleneck."
---

## Core Statement

Let $C \subseteq \mathbb{F}_2^n$ be a binary linear code of dimension $k$ (rate $R = k / n$) with uniformly random codeword $X \sim \mathrm{Unif}(C)$. For an integer query complexity $q \ge 2$, define two dual local information-theoretic invariants of $C$:

1. **Local-correction matching density** $\rho_q(C)$:
   $$\rho_q(C) \;:=\; \frac{1}{n} \min_{i \in [n]} \max\Big\{ |\mathcal{M}_i| \;:\; \mathcal{M}_i \text{ is a family of pairwise disjoint } q\text{-subsets } S \subseteq [n]\setminus\{i\} \text{ with } H(X_i \mid X_S) = 0 \Big\}.$$
   By the Katz–Trevisan (2000) reduction, every binary linear $q$-query $(\delta, \varepsilon)$-Locally Correctable Code (LCC) satisfies $\rho_q(C) \ge c_1(\delta, \varepsilon) / q$ for an explicit constant $c_1(\delta, \varepsilon) > 0$.
2. **Local-testing soundness** $\kappa_{q_{\mathrm{test}}}(C)$: the maximum $\kappa > 0$ for which there exists a distribution $\mu_{\mathrm{test}}$ over parity-check subsets $T \subseteq [n]$ of size $|T| \le q_{\mathrm{test}}$ (with $C^\perp$ containing the corresponding checks) such that $\Pr_{T \sim \mu_{\mathrm{test}}}[H_T y \neq 0] \ge \kappa \cdot \frac{d_H(y, C)}{n}$ for every $y \in \mathbb{F}_2^n$.

In the $c^3$-LTC breakthrough of Dinur–Evra–Livne–Lubotzky–Mozes (2022) and Panteleev–Kalachev (2022), sheaf codes on $2$-dimensional high-dimensional expanders (left-right Cayley complexes) achieve simultaneously $R = \Omega(1)$, relative distance $\delta = \Omega(1)$, $q_{\mathrm{test}} = O(1)$, and $\kappa_{q_{\mathrm{test}}}(C) = \Omega(1)$. By contrast, the best constant-rate binary LCCs (Kopparty–Meir–Ron-Zewi–Saraf 2017) require $q = \exp(O(\sqrt{\log n \log \log n}))$, while $3$-query binary linear LCCs require $n \ge 2^{\Omega(\sqrt{k})}$ (Kothari–Manohar 2024; Alrabiah–Guruswami 2024; Janzer–Manohar 2026) and $3$-query LDCs satisfy $n \ge \tilde{\Omega}(k^3)$ (Alrabiah–Guruswami–Kothari–Manohar 2023).

We propose the **Entropy–Expansion Tradeoff Principle Separating LTCs from LCCs/LDCs**:

1. **Part I — Universal Quadratic-Log-Query Entropy Law for Binary Linear LCCs:** For every $\delta \in (0, 1/2)$ and $\varepsilon \in (0, 1/2)$, there exist constants $\gamma = \gamma(\delta, \varepsilon) > 0$ and $n_0(\delta, \varepsilon) \in \mathbb{N}$ such that **every** binary linear $q$-query $(\delta, \varepsilon)$-LCC $C \subseteq \mathbb{F}_2^n$ ($n \ge n_0$, $2 \le q \le n/2$) of dimension $k$ satisfies
   $$\log_2\!\left(\frac{n}{k}\right) \;\ge\; \gamma \cdot \frac{\log_2 n}{\big(\log_2(q + 1)\big)^2}, \qquad \text{equivalently} \qquad R = \frac{k}{n} \;\le\; n^{-\gamma / (\log_2(q + 1))^2}.$$
   *Immediate consequence for `locally-correctable-codes-constant-rate`:* Setting $q(n) = O((\log n)^d)$ for any fixed $d \in \mathbb{N}$ forces $R \le \exp\big(-\Omega\big(\frac{\log n}{(\log \log n)^2}\big)\big) \to 0$, **ruling out constant-rate binary linear LCCs with polylogarithmic query complexity**, while allowing constant rate $R = \Omega(1)$ precisely at the **KMRS threshold** $q = \exp(\Theta(\sqrt{\log n}))$!

2. **Part II — HDX Local-Testing vs. Local-Correction Entropy Dichotomy:** For any sequence of binary linear codes $C_n \subseteq \mathbb{F}_2^n$ of constant rate $R \ge R_0 > 0$ defined as local Tanner / sheaf codes on bounded-degree $2$-dimensional spectral high-dimensional expanders (left-right Cayley complexes or Ramanujan complexes with link expansion $\lambda < 1/2$ and constant local check weight $q_{\mathrm{test}} = O(1)$), the local-correction matching density collapses at every sub-logarithmic query complexity:
   $$\forall\, q = o(\log n), \qquad \rho_q(C_n) \;=\; O\!\left(\frac{\mathrm{poly}(q)}{n}\right) \;\longrightarrow\; 0.$$
   Structurally, **constant-query local testability** requires only *global-to-local syndrome expansion* (every low-weight error hits $\Omega(\mathrm{wt}(e))$ checks in a sparse bounded-degree complex), whereas **local correction** requires *redundant disjoint-matching mutual information* $\rho_q(C) = \Omega(\delta/q)$ at every coordinate—which induces a dense hypergraph of weight-$(q+1)$ dual codewords incompatible with bounded-degree HDX local expansion!

3. **Part III — Coordinate-Transitivity & 1-Orbital Symmetry Collapse (`locally-decodable-codes-3-query`, `orbital-codes-capacity`):**
   - **(a) Transitive LDC–LCC collapse:** Any binary linear $q$-query LDC whose permutation automorphism group $\mathrm{PAut}(C) \le \Sigma_n$ acts transitively on $[n]$ (and decodes at least one systematic coordinate) is automatically a $q$-query LCC, hence obeys Part I (and at $q = 3$, obeys the exponential $n \ge 2^{\Omega(\sqrt{k})}$ lower bound rather than the subexponential Matching Vector upper bound!).
   - **(b) 1-Orbital Symmetry–Entropy Tradeoff:** For Ahlswede's $1$-orbital codes $U = vG \subseteq \{0, 1\}^n$ ($G \le \Sigma_n$) over $\mathrm{BSC}(p)$ (`orbital-codes-capacity`), we conjecture that enforcing **both** transitive codeword symmetry ($1$-orbitality) and **local sparse syndrome structure** (or constant-rate capacity achievement $R \to 1 - h(p)$) suffers an analogous entropy-compression obstruction: no $1$-orbital code sequence can achieve Shannon capacity $1 - h(p)$ on $\mathrm{BSC}(p)$ (confirming Ahlswede's negative conjecture).

## Why This Matters to the Field

One of the starkest conceptual puzzles in modern coding theory is the **asymmetry between local testing and local correction**: why did high-dimensional expanders (HDXs) yield optimal constant-rate, constant-distance, $O(1)$-query **LTCs** in 2022, yet fail to budge the $\exp(O(\sqrt{\log n \log \log n}))$ query barrier for constant-rate **LCCs** (`locally-correctable-codes-constant-rate`) or settle super-polynomial blocklength for **3-query LDCs** (`locally-decodable-codes-3-query`)?

Part I unifies the *entire* landscape of binary linear LCCs—from Hadamard ($q = 2$) and Reed–Muller ($q = 3$, $n = 2^{\Theta(\sqrt{k})}$) all the way to KMRS ($q = \exp(\tilde{\Theta}(\sqrt{\log n}))$, $R = \Omega(1)$) and multiplicity/lifted codes ($q = n^\alpha$, $R \to 1$)—into a **single quantitative entropy–query law** $\log(n/k) \ge \gamma \frac{\log n}{(\log(q+1))^2}$. Meanwhile, Part II pinpoints the exact information-theoretic separator between HDX LTCs and LCCs (sparse syndrome expansion vs. dense disjoint-matching redundancy), and Part III links coordinate/codeword transitivity to both LDC-vs-LCC separations and Ahlswede's `orbital-codes-capacity` problem.

## Intuition & Supporting Evidence

1. **Exact consistency check across all four known LCC regimes for Part I:**
   - *$q = 2$ (Hadamard):* $k = \log_2 n$, so $\log_2(n/k) = \log_2 n - \log_2\log_2 n \ge \gamma \frac{\log_2 n}{(\log_2 3)^2}$ holds easily.
   - *$q = 3$ (Reed–Muller, optimal by Janzer–Manohar 2026):* $k = \Theta((\log_2 n)^2)$, so $\log_2(n/k) = \log_2 n - O(\log \log n) \ge \gamma \frac{\log_2 n}{4}$ holds with room to spare.
   - *$q = \exp(C \sqrt{\log_2 n \log_2 \log_2 n})$ (KMRS 2017):* $(\log_2(q+1))^2 = C^2 \log_2 n \log_2 \log_2 n$, so the RHS $\gamma \frac{\log_2 n}{(\log_2(q+1))^2} = \frac{\gamma}{C^2 \log_2 \log_2 n} \to 0$, cleanly permitting constant rate $R = \Omega(1)$!
   - *$q = n^\alpha$ (Kopparty–Saraf–Yekhanin multiplicity / Guo–Kopparty–Sudan lifted codes):* $(\log_2 q)^2 = \alpha^2 (\log_2 n)^2$, so RHS $= O(1/\log n) \to 0$, cleanly permitting $R \to 1$!
   - *$q = (\log n)^d$ (polylog queries):* $(\log_2 q)^2 = d^2 (\log_2 \log_2 n)^2$, forcing $R \le n^{-\gamma / (d^2 (\log_2 \log_2 n)^2)} \to 0$!
2. **Rainbow-cycle / Kikuchi entropy mechanism:** The recent exponential breakthroughs on linear $3$-query LCCs (Kothari–Manohar 2024; Alrabiah–Guruswami 2024; Janzer–Manohar 2026) proceed by showing that $\Omega(\delta n^2)$ weight-$4$ dual codewords (from linear matchings $\mathcal{M}_i$ at all $n$ coordinates) force dense **rainbow cycles** of length $\ell$ in the associated bipartite Kikuchi graph, compressing the linear dimension $k$ by exploiting repeated cancellations along short cycles. Extending the rainbow-cycle walk length $\ell$ to growing $q$ requires balancing vertex expansion $\sim (\delta n / q)^\ell$ against the universe size $\binom{n}{\ell q}$, where the critical walk horizon scales as $\ell \sim \frac{\log n}{\log q}$—strongly suggesting a $\mathrm{poly}(\log q)$ denominator in $\log(n/k) / \log n$!
3. **Why HDX $c^3$-LTCs cannot be locally correctable:** In a bounded-degree DELLM / Panteleev–Kalachev left-right Cayley complex with local code length $\Delta = O(1)$, every vertex participates in $O(1)$ local squares. Any parity check in $C^\perp$ of weight $q = o(\log n)$ must be supported inside a union of connected components of the Cayley complex of total diameter $O(q)$, which covers at most $\Delta^{O(q)} = n^{o(1)}$ coordinates—far too small to provide $\Omega(\delta n / q)$ pairwise disjoint recovery tuples for coordinate $i$ unless $q = \Omega(\log n)$ (and even at $q = \Theta(\log n)$, expander-ball overlap destroys disjointness!).
4. **Honest tension (what could kill Part I):** Yankovitz (ECCC TR25-168, 2026) achieved constant-rate polylog-query **block-wise** LCCs over growing alphabets ($\log |\Sigma| \le k^\varepsilon$), and Kumar–Mon (STOC 2024) achieved polylog-query **relaxed** LCCs. If a clever alphabet-reduction / expander-composition gadget (similar to Dinur's PCP alphabet reduction) compresses Yankovitz's construction down to binary without blowing up $q$ to $\exp(\Omega(\sqrt{\log n}))$, Part I would be refuted—producing a landmark breakthrough on `locally-correctable-codes-constant-rate`!

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Quantitative scaling audit on Reed–Muller, lifted, multiplicity, and recursive-tensor binary LCCs):** Construct an exact parameter table $(n, k, q, \delta)$ for:
   - Binary Reed–Muller codes $\mathrm{RM}(m, r)$ (where $q = 2^r - 1$ via affine subspaces of dimension $r$);
   - Lifted binary affine-invariant codes (Guo–Kopparty–Sudan 2013);
   - Explicit KMRS-type recursive tensor-code LCCs (for $n$ up to $2^{24}$).
   Plot the normalized ratio $\Gamma(C) := \frac{\log_2(n/k) \cdot (\log_2(q+1))^2}{\log_2 n}$ against $n$ and $q$. Finding **any** family with fixed $\delta > 0$ along which $\Gamma(C_n) \to 0$ (while $q(n) = o(n^{0.01})$ and $k/n$ stays bounded below) **immediately falsifies Part I** (and signals a path to polylog-query constant-rate binary LCCs!).
2. **Test 2 (Explicit local-correction matching density on finite DELLM / PK left-right Cayley $c^3$-LTCs):** Instantiate a concrete left-right Cayley complex over $G = \mathrm{PSL}_2(\mathbb{F}_p)$ ($p \in \{5, 7, 11\}$, giving $n = |G| \cdot |A| \cdot |B| / 4$ in the hundreds to thousands) with small Hamming/Reed–Solomon base codes $C_A, C_B$. Compute the exact dual parity-check matrix $H$ and run an ILP / greedy packing search for the maximum number of pairwise disjoint weight-$\le q$ dual codewords containing a fixed coordinate $i$ for $q \in \{3, 4, 6, 8, 12\}$. Verify whether $\rho_q(C) = O(\mathrm{poly}(q)/n)$ (confirming Part II) or whether unexpected global cancellations in the Cayley group generate $\Omega(n/q)$ disjoint short checks (falsifying Part II!).
3. **Test 3 (Kikuchi rainbow-cycle exponent test for $q \in \{4, 5, 6, 8\}$):** Evaluate the Alrabiah–Guruswami (2024) / Lin (2026) rainbow-cycle / Kikuchi spectral bound on binary linear $q$-query LCCs as a function of $q$ (comparing the current $\tilde{O}(n^{1 - 2/(q-1)})$ linear-in-$q$ exponent against the conjectured $(\log q)^2$ dependence in Part I) to test whether random $q$-uniform hypergraphs of density $\Theta(\delta n^2 / q)$ exhibit rainbow cycles at girth $\ell = O(\log n / \log q)$ or only at $\ell = \Omega(q \log n)$!

## Promising Attack Avenues

- **Milestone 1 (Strengthen the growing-$q$ rainbow-cycle bound from $1/q$ to $1/\mathrm{poly}(\log q)$):** Current rainbow-cycle bounds (Alrabiah–Guruswami 2024; Lin 2026) give $k \le \tilde{O}(n^{1 - 2/(q-1)})$, which becomes trivial as soon as $q = \Omega(\log n)$! Improving the Kikuchi-graph cycle-counting argument to handle *iterated* $2$-step matchings (merging pairs of $q$-tuples into dense bipartite graphs) is the cleanest known route toward breaking the $q = \Omega(\log n)$ barrier for `locally-correctable-codes-constant-rate`.
- **Milestone 2 (Formal proof of Part II via Cheeger / HDX local-expansion isoperimetry):** Use the Kaufman–Oppenheim / Dinur–Kaufman local-to-global expansion inequality on $2$-dimensional HDXs to prove rigorously that every dual codeword in $C^\perp$ of weight $q = o(\log n)$ has bounded geometric diameter in the complex, immediately capping $\rho_q(C_n)$!
- **Milestone 3 (Entropy-chain-rule bound on 1-orbital codes):** Apply the transitive permutation-symmetry constraint of $U = vG$ (`orbital-codes-capacity`) to the conditional entropy of local coordinate blocks to test whether $1$-orbitality enforces an unavoidable rate loss $\Delta(p) > 0$ below $1 - h(p)$ on $\mathrm{BSC}(p)$.

## Related Literature

- J. Katz and L. Trevisan, "On the efficiency of local decoding procedures for error-correcting codes," *Proc. 32nd ACM STOC*, pp. 80–86, 2000.
- S. Kopparty, S. Saraf, and S. Yekhanin, "High-rate codes with sublinear-time decoding," *J. ACM*, vol. 61, no. 5, 2014; A. Guo, S. Kopparty, and M. Sudan, "New affine-invariant codes from lifting," *Proc. 4th ITCS*, pp. 529–540, 2013.
- S. Kopparty, O. Meir, N. Ron-Zewi, and S. Saraf, "High-rate locally correctable and locally testable codes with sub-polynomial query complexity," *J. ACM*, vol. 64, no. 2, 2017.
- I. Dinur, S. Evra, R. Livne, A. Lubotzky, and S. Mozes, "Locally testable codes with constant rate, distance, and locality," *Proc. 54th ACM STOC*, pp. 357–374, 2022; P. Panteleev and G. Kalachev, "Asymptotically good quantum and locally testable classical LDPC codes," *Proc. 54th ACM STOC*, pp. 375–388, 2022.
- O. Alrabiah, V. Guruswami, P. K. Kothari, and P. Manohar, "A near-cubic lower bound for 3-query locally decodable codes from semirandom CSP refutation," *Proc. 55th ACM STOC*, 2023.
- P. K. Kothari and P. Manohar, "An exponential lower bound for linear 3-query locally correctable codes," *Proc. 56th ACM STOC*, 2024; O. Alrabiah and V. Guruswami, "Near-tight bounds for 3-query locally correctable binary linear codes via rainbow cycles," arXiv:2404.05864, 2024; O. Janzer and P. Manohar, "Reed–Muller codes are optimal binary linear 3-query LCCs," arXiv:2611.03145, 2026; A. D. Lin, arXiv:2611.05034, 2026.
- R. Ahlswede, "Codes as orbits," in *Open Problems in Communication and Computation* (T. M. Cover and B. Gopinath, eds.), Springer, pp. 59–60, 1987.

**How this goes beyond prior literature:** Prior lower bounds on LCCs apply only to constant $q$ (collapsing at $q = \Omega(\log n)$), while HDX constructions of $c^3$-LTCs have been studied separately from LCC/LDC lower bounds and orbital codes. This conjecture-bridge proposes a single quantitative rate–query law $\log_2(n/k) \ge \gamma \frac{\log_2 n}{(\log_2(q+1))^2}$ unifying constant-$q$ and growing-$q$ binary linear LCCs right up to the KMRS barrier, isolates the exact matching-density invariant $\rho_q(C)$ separating HDX LTCs from LCCs, and connects permutation transitivity to both LDC-vs-LCC gaps and Ahlswede's orbital-code conjecture.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `9`, novelty `8`, falsifiability `8`, tractability `7`, evidence `5`. Composite: `77.0/100` (capped at `proposed` awaiting fresh-context adversarial review).
- **2026-12-01 (`adversarial-review-1`):** Independent adversarial audit (`review_rounds: 1`). **Core Parts I & II survived all known binary LCC/HDX tests:** (1) Verified Part I ($\log_2(n/k) \ge \gamma \frac{\log_2 n}{(\log_2(q+1))^2}$) in Python and analytically against binary Reed–Muller $\mathrm{RM}(m,r)$ ($\Gamma \to r^2$: $0.89$ at $r=1$, $3.17$ at $r=2$, $6.42$ at $r=3$), KMRS (2017) ($q = 2^{O(\sqrt{\log n\log\log n})} \implies \text{RHS} = O(1/\log\log n) \to 0$), and binary lifted/multiplicity codes (Guo–Kopparty–Sudan 2013). **Important nuance caught:** For *binary* codes with fixed constant relative distance $\delta \in (0, 1/2)$, the binary Hamming bound forces $R \le 1 - h(\delta/2) < 1$ (so line 57's claim "permitting $R \to 1$" is a slip—$R \to 1$ occurs only over growing alphabets or vanishing $\delta$!). Consequently, Part I holds *trivially* by the Hamming bound for all $q \ge 2^{C\sqrt{\log n}}$ and is *weaker* than known rainbow-cycle bounds for constant $q$; its genuine open frontier is the super-constant regime $\omega(1) \le q \le o(2^{\sqrt{\log n}})$ (especially $q = \mathrm{polylog}(n)$). (2) Verified Part II's matching-density bound $\rho_q(C_n) = O_\Delta(\mathrm{poly}(q)/n)$ analytically against tree-expansion of weight-$3$ local checks of degree $D = O(1)$ (doubling set size per depth $r = \log_2 q$ caps pairwise disjoint sets at $D(D-1)^{\log_2 q - 1} = O_\Delta(\mathrm{poly}(q))$; note the degree of $\mathrm{poly}(q)$ depends on $\Delta$). (3) **Novelty trim on Part III:** Part III(a) (transitive systematic LDC $\implies$ LCC) is known folklore, and Part III(b) largely restates `orbital-codes-capacity` with only a qualitative bridge. **#1 next test:** Execute Test 2 (explicit left-right Cayley complex over $\mathrm{PSL}_2(\mathbb{F}_p)$ computing $\rho_q(C)$ for $q \le 12$) and fix the "$R \to 1$" slip on line 57. Calibrated scores: impact `9`, novelty `7`, falsifiability `8`, tractability `7`, evidence `6`. Composite: `76.5/100` → promoted to `active-priority`.
