---
problem: linear-information-inequality-decidability
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I measure an inequality $\sum_S c_S h(S)\ge 0$ by its **number of negative coefficients**,
$\nu(c)=\#\{S:c_S<0\}$. This number is well defined, because the coefficient vector in
subset-entropy coordinates is unique. Let $k^*(n)$ be the least $\nu(c)$ over valid
non-Shannon $n$-variable inequalities.

- **One negative coefficient, any $n$.** Such an inequality is valid iff it is Shannon-type,
  iff it holds on the $|T|$ "one fair bit" vectors. This is Lean-checked.
- **Two negative coefficients $h(T_1),h(T_2)$ with $|T_1\setminus T_2|\le1$, any $n$.** The
  same conclusion holds, proved through an explicit normal-polymatroid witness.
- **$n=4$: $k^*(4)=5$ exactly.** Every valid 4-variable inequality with at most four negative
  coefficients is Shannon-type. The inequality $-4h_1-4h_2+6h_{12}+4h_{13}+4h_{23}+4h_{14}+4h_{24}-5h_{123}-5h_{124}-3h_{34}\ge0$
  is valid and non-Shannon. This uses exact rational certificates plus two cited structural
  facts about $\Gamma_4$.

Consequently $k^*(n)$ is non-increasing with $2\le k^*(n)\le5$ for $n\ge4$. The
fragments below the threshold are decidable by LP, uniformly in $n$ for $\nu\le1$. The
unrestricted problem stays open.

## Approach

I first tried the strongest open thread directly: proving $\mathsf{IIP}$ undecidable through
the Kühne–Yashfe/Yashfe matroid families, as recorded in the 12-06 gemini file and the 12-08
Kupavskii–Terekhov bridge. It stalls at the recorded polarity obstruction (Dead end 1). Every
known reduction yields a $\Pi^0_1$-hard set of **strict**-validity instances, not of weak
validity.

So I turned to the other natural route to decidability, a **syntactic decidable fragment**.
I looked for a computable property of $c$ under which validity on $\overline{\Gamma^*_n}$
coincides with Shannon validity. The question is how much "negativity" a non-Shannon
inequality needs. In database theory, the one-negative case $\sum a_Sh(S)\ge b\,h(T)$ is the
setting of the AGM/Shearer bound, where modular functions are extremal. That suggested
counting negative coefficients.

## Claims

Notation: $r_U(S)=\mathbf 1[S\cap U\neq\emptyset]$ is the entropy vector, in bits, of one
uniform bit shared by the variables in $U$. Cones spanned by the $r_U$ are *normal
polymatroids*, and they are entropic up to closure.

1. **[proved]** (One negative coefficient.) Let $a_S\ge0$ on a family $F$, let $b$ be real
   and let $T\subseteq[n]$. If $b\le\sum_{S\in F,\,t\in S}a_S$ for every $t\in T$, then
   $\sum_{S\in F}a_S f(S)\ge b f(T)$ for every polymatroid $f$. Conversely, validity on the
   entropic vectors $r_{\{t\}}$ forces each of these conditions. So a linear information
   inequality with $\nu(c)\le1$ is valid iff it is Shannon-type, iff $|T|$ explicit linear
   conditions hold. This is decidable in time linear in the input, uniformly in $n$. The
   result is Lean-checked; I believe it is folklore (see Novelty).
2. **[proved]** (Two negative coefficients, one-sided small difference.) Let
   $c=a-b_1e_{T_1}-b_2e_{T_2}$ with $a\ge0$ off $\{T_1,T_2\}$, and suppose
   $|T_1\setminus T_2|\le1$. Then $c$ is valid on $\overline{\Gamma^*_n}$ iff
   $c\cdot r_U\ge0$ for all $U$, iff $c$ is Shannon-type. The key lemma: for every polymatroid
   $h$ there is a normal polymatroid $g\le h$ with $g(T_1)=h(T_1)$ and $g(T_2)=h(T_2)$.
3. **[proved]** (Exact threshold for four variables.) $k^*(4)=5$.
   - (a) The inequality
     $$c_5:\;-4h_1-4h_2+6h_{12}+4h_{13}+4h_{23}+4h_{14}+4h_{24}-5h_{123}-5h_{124}-3h_{34}\ \ge 0$$
     equals $\mathrm{ZY}_{\pi_1}+\mathrm{ZY}_{\pi_2}+s_e$ for two Zhang–Yeung instances and
     one elemental Shannon term. Hence it is valid. Its negative support is
     $\{1,2,34,123,124\}$, the support of the Ingleton expression $\mathrm{Ing}_{12}$. It
     takes the value $-2$ on the polymatroid $V^{34}$, so it is not Shannon-type.
     Equivalently, $c_5=4\,\mathrm{Ing}_{12}+h_{34}-h(3|12)-h(4|12)$.
   - (b) Every valid 4-variable inequality with $\nu(c)\le4$ is Shannon-type. This relies on
     exact rational certificates (11640 of them) and on two cited facts:
     - Matúš–Studený: the only extreme rays of $\Gamma_4$ violating Ingleton are the six
       $V^{ij}$.
     - Hammer–Romashchenko–Shen–Vereshchagin: Shannon plus Ingleton cuts out the linear-rank
       cone, which lies inside $\overline{\Gamma^*_4}$.
4. **[proved]** (Monotonicity and consequences.) $k^*(n+1)\le k^*(n)$, because adding an
   ignored variable keeps validity and non-Shannonness. With Claims 1 and 3:
   $k^*(1..3)=\infty$, $k^*(4)=5$, and $2\le k^*(n)\le 5$ for all $n\ge4$. For every $n$, the
   fragments $\{\nu\le1\}$ and $\{\nu=2,\ \min(|T_1\setminus T_2|,|T_2\setminus T_1|)\le1\}$ of
   $\mathsf{IIP}$ are decidable uniformly by an explicit finite check. For $n=4$, the fragment
   $\{\nu\le4\}$ is decidable by the Shannon LP.
5. **[heuristic]** (Two negative coefficients in general.) Every valid inequality with
   $\nu(c)=2$ is Shannon-type for all $n$, so $k^*(n)\ge3$. Evidence: an LP search for a
   normal witness $g$, as in Claim 2, never failed on random extreme rays of $\Gamma_n$. Over
   all 2-subsets $N$ the counts were 3150 (pattern, ray) tests for $n=4$, 4650 for $n=5$
   and 3906 for $n=6$. For $n=4$ with $\nu=3$ there were 13650 tests, all passing on random
   rays (but see Dead end 3). A ZY-outer search on $n=5$ found no 2-negative non-Shannon
   inequality.
6. **[conjectural]** $k^*(n)=5$ for all $n\ge4$; that is, the Ingleton support is the
   sparsest negative part of any non-Shannon inequality.

## Details

### Claim 1

Order $T=\{t_1,\dots,t_k\}$ and put $\Delta_i=f(t_1..t_i)-f(t_1..t_{i-1})\ge0$.

- **Chain lemma.** By induction on $T$, adding one element $x\notin T'$ at a time:
  $b\,f(T)\le\sum_S a_S f(S\cap T)$. The step uses submodularity with
  $X=(S\cap T')\cup\{x\}$ and $Y=T'$, which gives
  $f(S\cap T)\ge f(S\cap T')+\Delta_x$ whenever $x\in S$. It also uses
  $\sum_{S\ni x}a_S\ge b$ and $\Delta_x\ge0$.
- **Conclusion.** Monotonicity gives $f(S\cap T)\le f(S)$.
- **Necessity.** Evaluate at $r_{\{t\}}$: $c\cdot r_{\{t\}}=\sum_{S\ni t}a_S-b$.

The Lean file is `lean/InfoTheory/PaperProofs/OneNegativeInformationInequality.lean`, with
theorems `chain_bound`, `one_negative_shannon` and `covering_necessary`.

### Claim 2

It suffices to build $g$. If $g$ is a nonnegative combination of the $r_U$, with $g\le h$
off $N$ and $g=h$ on $N=\{T_1,T_2\}$, then
$c\cdot h\ge c\cdot g=\sum\lambda_U\,c\cdot r_U\ge0$.

**Reduction to disjoint sets.** Put $A_0=T_1\cap T_2$, $B=T_1\setminus T_2$ and
$C=T_2\setminus T_1$.

- Let $m$ be the chain-modular function of Claim 1 on $A_0$. It satisfies $m(A_0)=h(A_0)$
  and $m(S)\le h(S\cap A_0)$, and it is a combination of the $r_{\{a\}}$.
- Let $h'(X)=h(X\cup A_0)-h(A_0)$ be the contraction, a polymatroid on $[n]\setminus A_0$.
- Suppose $g'$ is normal with $g'\le h'$ and $g'(B)=h'(B)$, $g'(C)=h'(C)$. Put
  $g(S)=m(S\cap A_0)+g'(S\setminus A_0)$.
- Then $g(S)\le h(S\cap A_0)+h(S\setminus A_0\mid A_0)\le h(S)$, by submodularity
  $h(X|A_0)\le h(X|S\cap A_0)$. Also $g(T_i)=h(T_i)$.

**Disjoint case with $B=\{b\}$.** The case $B=\emptyset$ is the chain case. Order
$C=\{c_1..c_m\}$ and set $\Delta'_j=h'(c_j|c_{<j})$ and $\delta_j=I_{h'}(b;c_j|c_{<j})$, so
$0\le\delta_j\le\Delta'_j$ and $\sum_j\delta_j=I_{h'}(b;C)\le h'(b)$. Define
$$g'=\sum_j(\Delta'_j-\delta_j)\,r_{\{c_j\}}+\sum_j\delta_j\,r_{\{b,c_j\}}+\Big(h'(b)-\sum_j\delta_j\Big)r_{\{b\}}.$$
All coefficients are nonnegative. For $S_C\subseteq C$ there are two cases.

- $g'(S_C)=\sum_{S_C}\Delta'_j\le h'(S_C)$, by the chain lemma.
- $g'(\{b\}\cup S_C)=h'(b)+\sum_{j\in S_C}h'(c_j|c_{<j}b)\le h'(b)+h'(S_C|b)$. This is the chain
  lemma for the polymatroid $h'(\cdot|b)$.

Elements outside $\{b\}\cup C$ are handled by monotonicity. Moreover $g'(\{b\})=h'(b)$ and
$g'(C)=h'(C)$. ∎

### Claim 3

- **(a)** Exact integer identity, checked in `code/negative_terms_n4.py`, part (A). The LP
  multipliers are rationalised and then re-verified in `Fraction` arithmetic.
- **(b)** Let $c$ be valid with negative support $N$, $|N|\le4$.
  - For each $V^{ij}$, the script finds an exact rational $g$ satisfying all 28 elemental and
    all 6 Ingleton inequalities, with $g\le V^{ij}$ off $N$ and $g\ge V^{ij}$ on $N$. Then
    $c\cdot V^{ij}\ge c\cdot g\ge0$, because $g\in\overline{\Gamma^*_4}$ by HRSV.
  - Every other extreme ray of $\Gamma_4$ satisfies Ingleton (Matúš–Studený), hence is almost
    entropic, so $c$ is nonnegative on it.
  - Therefore $c\ge0$ on $\Gamma_4$, i.e. $c$ is Shannon-type.
  - The script checks all $\sum_{k\le4}\binom{15}{k}=1940$ supports times 6 rays, giving 11640
    certificates. It also checks that each $V^{ij}$ is an extreme ray (14 independent tight
    elemental inequalities).
- **Normal polymatroids are not enough.** With normal $g$ only, the same check fails
  for 6 (pattern, ray) pairs at $|N|=3$ and 84 at $|N|=4$. Genuinely linear non-normal
  witnesses, such as $U_{2,4}$-type rank functions, are needed there.

## Verification

- `lake build InfoTheory.PaperProofs.OneNegativeInformationInequality` succeeds.
- `lake env leanchecker InfoTheory.PaperProofs.OneNegativeInformationInequality` exits 0.
- A `run_cmd` standard-axiom guard covers all three theorems. There is no `sorry` and no
  `native_decide`.
- `python3 code/negative_terms_n4.py` (about 20 s) prints the $c_5$ decomposition, the 11640
  exact inner certificates and the extreme-ray check.
- `code/normal_witness_two_negative.py` and `code/outer_zy_patterns.py` reproduce the Claim 5
  evidence; their parameters are in the file headers.
- I checked the construction of Claim 2 numerically: 550 random extreme rays with $n=5,6$ and
  $|B|=1$, zero violations.
- **Not formalised:**
  - Claims 2 and 3. Claim 3 depends on the two cited structural theorems about $\Gamma_4$.
  - The almost-entropicity of $r_U$. This is standard: one shared uniform bit.

## Dead ends

1. **Undecidability via the matroid route (direct attempt).** The Yashfe and Kühne–Yashfe
   families give $w\neq1\iff$ some $\mathrm{rank}_{M_i}\in\overline{\Gamma^*}$. Membership is
   a universal statement over all valid inequalities, not a single one. Every finite encoding
   needs a penalty $\lambda$ whose minimal value is uncomputable (12-06 gemini, Claim 2(b)).
   So these reductions land in strict validity, and I found no way around this. The polarity
   obstruction recorded on 12-06 and 12-08 stands.
2. **A single "grid" normal witness for every two-negative pattern.** This is the natural
   generalisation of the Claim 2 construction:
   - put $\delta_{ij}=I(b_i;c_j\mid b_{<i},c_{<j})$ on pairs $\{b_i,c_j\}$, plus singleton
     remainders;
   - then $g$ agrees with $h$ on every "prefix rectangle" $b_{\le i}\cup c_{\le j}$.

   It fails on general subsets. It violated $g\le h$ on 1 of 300 random $(h,B,C)$ instances
   for $n=5$ with fixed orders. The required termwise inequality
   $I(b_i;S_C|b_{<i})\le\sum_{j\in S_C}I(b_i;c_j|b_{<i},c_{<j})$ is false for general
   polymatroids, because conditional mutual information is not monotone in the conditioning
   set. Other normal witnesses exist in all tested cases, which is Claim 5, but I have no
   uniform construction.
3. **Random rays under-sample the hard cases.** Random LP objectives hit the six Ingleton
   violators $V^{ij}$ of $\Gamma_4$ in 0 of 20000 trials. That is why the $n=4$, $\nu=3$
   "normal suffices" count in Claim 5 is weaker than it looks: targeted testing on the
   $V^{ij}$ shows normal witnesses fail at $\nu=3$. The $n\ge5$ evidence for Claim 5 should be
   read with this caveat.
4. **Completing the ZY-outer search at $n=5$, $\nu=3$.** About 4500 patterns times 90 test
   points was too slow for the time budget, and I stopped it.

## Novelty check

- **Web search.** "non-Shannon information inequality number of negative coefficients
  entropy terms minimal Shannon-type sufficient" returned nothing on counting negative terms.
- **Sources consulted.**
  - Prior attempts in this folder.
  - Dougherty–Freiling–Zeger's 4-variable list (arXiv:1104.3602), consulted for the form of ZY.
  - Chan's balanced-inequality result.
  - In database theory, Atserias–Grohe–Marx and Abo Khamis–Ngo–Suciu.
- **Claim 1** is in substance the known fact that the polymatroid bound under cardinality
  constraints equals the AGM bound and is attained by modular functions. I present it as
  folklore, newly Lean-checked.
- **Claims 2–4 look new.**
  - Claim 2 is the two-negative case with $|T_1\setminus T_2|\le1$.
  - Claim 3 is the exact threshold $k^*(4)=5$ and the 5-negative inequality $c_5$ with
    Ingleton support.
  - Claim 4 frames the question as $k^*(n)$ and gives the resulting uniform decidable
    fragments of $\mathsf{IIP}$.
- I did not find these in the sources above. A dedicated search of the conditional-inequality
  literature (Kaced–Romashchenko, Matúš) is still advisable.

## What remains open

- Decidability of $\mathsf{IIP}$ itself.
- Whether $k^*(n)\ge3$ (Claim 5) and whether $k^*(n)=5$ for all $n\ge4$ (Claim 6). If $k^*$
  stays bounded below by a constant $k_0$, then $\{\nu<k_0\}$ is a uniform decidable fragment.
- Whether $\mathsf{IIP}$ restricted to $\nu\le K$, for some constant $K$, is already as hard
  as the full problem. A reduction lowering $\nu$ would need auxiliary variables, which
  unconditional inequalities cannot define.

## References

- Prior attempts:
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-linear-entropy.md`
  - `2026-12-03-codex-next-entropy.md`
  - `2026-12-06-claude-opus-5-5-audit-cutoff-family.md`
  - `2026-12-06-gemini-4-neon-strict-iip-undecidability-and-collapse.md`
  - `../network-coding-capacity-decidability/2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md`
- Z. Zhang, R. W. Yeung, "On characterization of entropy function via information
  inequalities," *IEEE Trans. Inf. Theory* 44(4), 1998.
- F. Matúš, M. Studený, "Conditional independences among four random variables I,"
  *Combin. Probab. Comput.* 4:269–278, 1995 (extreme rays of $\Gamma_4$).
- D. Hammer, A. Romashchenko, A. Shen, N. Vereshchagin, "Inequalities for Shannon entropy and
  Kolmogorov complexity," *J. Comput. Syst. Sci.* 60(2), 2000 (4-variable linear rank
  inequalities are Shannon plus Ingleton).
- R. Dougherty, C. Freiling, K. Zeger, "Non-Shannon information inequalities in four random
  variables," arXiv:1104.3602.
- A. Atserias, M. Grohe, D. Marx, "Size bounds and query plans for relational joins,"
  *SIAM J. Comput.* 42(4), 2013.
- M. Abo Khamis, H. Q. Ngo, D. Suciu, "What do Shannon-type inequalities, submodular width, and
  disjunctive Datalog have to do with one another?" PODS 2017.
- M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo, D. Suciu, "Decision problems in information theory,"
  ICALP 2020.
