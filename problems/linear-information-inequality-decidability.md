---
id: linear-information-inequality-decidability
title: Decidability of Linear Information Inequalities
summary: A linear information inequality is a weighted sum of joint entropies claimed to be nonnegative for every collection of random variables. Is there an algorithm that, given the integer weights, decides whether the claim is true? Invalid ones can be caught by search, but no complete procedure is known.
status: attempted
category: entropy-inequalities
posed_by: Nicholas Pippenger
posed_year: 1986
tags: [entropy-inequalities, entropy-region, decidability, computability, non-shannon]
lean_module: InfoTheory.Problems.LinearInformationInequalityDecidability
lean_file: lean/InfoTheory/Problems/LinearInformationInequalityDecidability.lean
---

## Statement

For jointly distributed discrete random variables $X_1, \dots, X_n$ with finite alphabets, write $h(S) = H(X_S)$ for the joint entropy of $X_S = (X_i)_{i \in S}$, $S \subseteq [n]$. The set of all such vectors $h \in \mathbb{R}^{2^n}$ is the entropy region $\Gamma^*_n$. A **linear information inequality** with integer coefficients $c = (c_S)_{S \subseteq [n]}$ is

$$\sum_{S \subseteq [n]} c_S \, H(X_S) \;\ge\; 0 .$$

It is **valid** if it holds for every joint distribution of $n$ finite-valued random variables, that is, for every $h \in \Gamma^*_n$. By continuity this is the same as holding on the closure $\overline{\Gamma^*_n}$. Rational coefficients reduce to integer ones by clearing denominators.

**Problem (Pippenger 1986; Abo Khamis–Kolaitis–Ngo–Suciu 2020).** Is the set of valid linear information inequalities decidable? That is, is there an algorithm that, given $n$ and the integer vector $c \in \mathbb{Z}^{2^n}$, halts and correctly reports whether the inequality is valid?

The number of variables $n$ is part of the input. A negative answer would show that the "laws of information theory" in Pippenger's sense cannot be listed by any algorithm.

## Background

Pippenger (1986) called the valid information inequalities the laws of information theory and asked whether they are all consequences of Shannon's basic inequalities. Those are nonnegativity of entropy, conditional entropy, and (conditional) mutual information, equivalently the polymatroid axioms. Yeung (*Information Theory and Network Coding*, 2008, §13.3, p. 330) frames all such questions geometrically: if $\Gamma^*_n$ is known, one can in principle determine whether any information inequality on $n$ random variables always holds. Shannon-type inequalities are exactly those valid on the polymatroid cone $\Gamma_n$. Each one can be checked by a linear program, which is what the ITIP software does (Yeung 1997). Yeung (2008, §15.2, p. 369) explains that this does not prove every valid inequality, "even for $n = 4$".

Abo Khamis, Kolaitis, Ngo and Suciu (2020, §3.2.1) observe that "Pippenger's question from 1986 was essentially a question about decidability". If every valid inequality were Shannon-type, the linear program would be a decision procedure. Zhang and Yeung (1998) found a valid four-variable inequality that is not Shannon-type:

$$2I(C;D) \le I(A;B) + I(A;C,D) + 3I(C;D \mid A) + I(C;D \mid B).$$

Matúš (2007) showed that four variables already have infinitely many independent ones. No finite axiom list can therefore work, and the decidability question became a problem in its own right. It matters wherever entropy bounds are proved by machine: network coding converses, secret sharing, and database theory, where query containment under bag semantics is at least as hard as checking max-information inequalities (Abo Khamis et al. 2020).

This problem differs from its neighbours in this catalog. `entropy-region` asks for an explicit description of $\overline{\Gamma^*_n}$. `entropy-region-decidability` fixes $n = 4$ and asks to decide membership of a rational point in $\overline{\Gamma^*_4}$. Here $n$ is unbounded and the question is the dual one: deciding whether a linear functional is nonnegative on the whole cone. `network-coding-capacity-decidability` asks whether network coding capacity is computable, a question tied to this one through the duality between entropy functions and network codes (Chan–Grant 2008).

## What is known

- **Shannon-type inequalities are decidable.** Validity on $\Gamma_n$ is a linear program over the $2^n$ subset entropies (Yeung 1997; ITIP).
- **$n \le 3$ is decidable.** $\overline{\Gamma^*_2} = \Gamma_2$ and $\overline{\Gamma^*_3} = \Gamma_3$ (Zhang–Yeung 1997), so every valid inequality with at most three variables is Shannon-type. For each fixed $n \le 3$ the problem is the linear program above.
- **$n = 4$ is already non-polyhedral.** The Zhang–Yeung inequality (1998) is valid but not Shannon-type. Matúš (2007) gave an infinite family of independent valid inequalities, so $\overline{\Gamma^*_4}$ is not a polyhedral cone. Dougherty, Freiling and Zeger (2011) list many further four-variable inequalities. Decidability is open even for fixed $n = 4$.
- **Invalidity is recursively enumerable (co-r.e. upper bound).** If an inequality fails on some entropic vector, it also fails on the entropy vector of a distribution with rational probabilities. For such a distribution the failure reduces to comparing products of rational powers, which is decidable. So searching over rational distributions halts exactly on invalid inequalities, and the problem is in $\Pi^0_1$ (Abo Khamis et al. 2020, Prop. 6 and Thm 7). The open question is whether valid inequalities are also recursively enumerable, for instance by a complete proof system.
- **Explicitly listed as open.**
  - Abo Khamis et al. (2020): "the question whether IIP is decidable remains open". They also show that validity of group-balanced max-inequalities is Turing-equivalent to this problem (Cor. 17).
  - Li (2023, §I): "The decidability of linear conditional (and unconditional) information inequalities remained open."
  - Hannula (ICDT 2024) calls the decidability "a major open question".
- **The conditional version is undecidable (Li 2023).**
  - The problem with one linear antecedent is undecidable: given $k$ and rational $a, b$, decide whether $a^\top h \ge 0 \Rightarrow b^\top h \ge 0$ for all entropic $h$ (Li 2023, Cor. 4, via conditional independence implication).
  - Earlier, Li (2021) proved the affine conditional version undecidable.
  - Kühne and Yashfe (Duke Math. J. 2026, arXiv:2206.03465) independently proved conditional independence implication undecidable.
  - Setting $a = 0$ gives the present problem, which none of these reductions covers.
- **Membership in $\overline{\Gamma^*_n}$ is undecidable (Yashfe 2025).**
  - No algorithm decides, given $n$ and $v \in \mathbb{Z}^{2^n}$, whether $v \in \overline{\Gamma^*_n}$ (Yashfe, arXiv:2509.06302, Thm 1, building on Kühne–Yashfe).
  - This is the dual question. A closed convex cone is cut out by its valid linear inequalities, but undecidability does not transfer to validity.
  - A decider for validity would only make non-membership recursively enumerable: search for a valid integer $c$ with $c \cdot v < 0$, which exists because $\overline{\Gamma^*_n}$ is pointed. This elementary remark is made here, not taken from the literature.
  - So the two problems are not known to be equivalent.
- **Equivalent forms.**
  - Validity of an inequality is equivalent to validity of the corresponding inequality for subgroup indices of finite groups (Chan–Yeung 2002).
  - It is also equivalent to the same inequality for Kolmogorov complexities, up to logarithmic terms (Hammer–Romashchenko–Shen–Vereshchagin 2000).
  - Decidability of any of these forms is therefore the same question.
- **Status, 2026.** Searches for 2024–2026 work found no resolution. Hannula (2024) studies the same question over other classes of set functions (over normal polymatroids it is coNP-complete). Csirmaz and Csirmaz (2026) generate new five-variable inequalities. Neither decides the general problem.

- **Audit of the cutoff family (2026-12-06).** The effective family $88J+88kP+H\ge0$ that defeats every support cutoff (2026-12-03 attempt) was re-checked and moved to community-reviewed. An explicit law on four binary variables already forces $k>11.99$. [Attempt](../attempts/linear-information-inequality-decidability/2026-12-06-claude-opus-5-5-audit-cutoff-family.md).
- **Strict validity, Shannon-type tightness, and existential penalization are undecidable (2026-12-06).** Using an explicit Shannon-type matroid-face functional $P_M$ with dimension-free Hoffman stability $\|h - v_M\|_\infty \le r\,P_M(h)$ and an exact disjoint-sum identity $\mu_N(\sum_i P_i) = \min_i \mu_{n_i}(P_i)$, testing strict validity $c \in \operatorname{int}((\overline{\Gamma^*_n})^*)$ (equivalently $\exists \lambda \in \mathbb{N}$ with $\lambda c - H([n]) \ge 0$ valid) is proved undecidable and not in $\Pi_1^0$ even on Shannon-type inequalities $c \in \Gamma_n^*$, while Shannon-type tightness is undecidable and not in $\Sigma_1^0$. A 6-way uniform collapse equivalence links $\mathsf{SIIP} \in \Sigma_1^0$, $\mathsf{AMEM} \in \Pi_1^0$, uniform complete r.e. proof systems, and uniform Hausdorff approximations of $K_n$ (and implies $\mathsf{ACII} \in \Pi_2^0$); for the Vamós matroid $V_8$, an exact integer certificate proves $12\,P_{V_8}(h) - H([8]) \ge 0$. [Attempt](../attempts/linear-information-inequality-decidability/2026-12-06-gemini-4-neon-strict-iip-undecidability-and-collapse.md).
- **Few negative coefficients force Shannon-type (2026-12-08).** Count the negative coefficients of the unique coefficient vector, $\nu(c)$. Results:
  - $\nu\le1$: every valid inequality is Shannon-type, for every $n$ (Lean-checked).
  - $\nu=2$ with $|T_1\setminus T_2|\le1$: the same holds, through an explicit normal-polymatroid witness.
  - $n=4$: every valid inequality with $\nu\le4$ is Shannon-type, while $-4h_1-4h_2+6h_{12}+4h_{13}+4h_{23}+4h_{14}+4h_{24}-5h_{123}-5h_{124}-3h_{34}\ge0$ is valid and non-Shannon. So the threshold is exactly 5, with the Ingleton support. This uses exact certificates and Matúš–Studený and Hammer et al.
  - Consequence: these fragments of the problem are decidable by a linear program. [Attempt](../attempts/linear-information-inequality-decidability/2026-12-08-claude-opus-5-5-negative-term-threshold.md).

## Formal statement and certificate

`InfoTheory.Problems.LinearInformationInequalityDecidability.Statement` asks for one deterministic Turing machine over $\{0,1\}$ (the machine model of `NetworkCodingCapacityDecidability`, copied verbatim). On the input `encodeIneq n b` it must halt, and it must output `true` exactly when `IsValidLinearInequality n b` holds.

- **Encoding.** `encodeIneq n b` is $n$ in unary followed by the $2^n$ coefficients in sign-magnitude unary. The coefficient `b m` multiplies $H(X_S)$ for the subset $S$ whose bit mask is $m$.
- **Validity.** `IsValidLinearInequality n b` requires $0 \le \sum_m b_m\, h(\mathrm{maskSubset}\ n\ m)$ for every `IsEntropicVector n h`, that is, every entropy vector of a finite-alphabet distribution on $n$ variables.

`InfoTheory.Known.Certificates.LinearInformationInequalityDecidability` proves the following.

- **Machine model.**
  - `tmOutputs_unique`: a machine never outputs both bits.
  - `outputs_false_iff_of_spec`: a machine meeting the specification outputs `false` exactly on invalid instances.
- **Encoding and indexing.**
  - `encodeIneq_injective`: the encoding is injective.
  - `maskSubset_bijective`: the masks enumerate all $2^n$ subsets exactly once.
  - `isValid_iff_subsets`: every subset-indexed inequality is an instance, with the textbook meaning of validity.
- **Entropic versus almost-entropic.** `isValid_iff_almostEntropic`: validity on $\Gamma^*_n$ equals validity on $\overline{\Gamma^*_n}$.
- **Both answers occur.**
  - `valid_entropy_nonneg`: $H(X_1) \ge 0$ is valid.
  - `not_valid_neg_entropy`: $-H(X_1) \ge 0$ is invalid, because a fair bit has entropy 1.
  - `exists_valid_and_invalid` combines the two.
- **A non-Shannon instance.**
  - `zhangYeung_valid`: the Zhang–Yeung inequality is a valid instance with $n = 4$.
  - `zhangYeung_not_shannon`: it fails on an explicit polymatroid, so the Shannon linear program does not decide the predicate.

All of these use only the standard axioms. The co-r.e. upper bound, $\overline{\Gamma^*_3} = \Gamma_3$, Matúš's family and Li's theorem are not formalized.

## References

- N. Pippenger, "What are the laws of information theory?", 1986 Special Problems on Communication and Computation Conference, Palo Alto, CA, 1986 (as cited by Abo Khamis et al. 2020; not fetched).
- R. W. Yeung, "A framework for linear information inequalities," *IEEE Trans. Inf. Theory* 43(6):1924–1934, 1997.
- Z. Zhang and R. W. Yeung, "A non-Shannon-type conditional inequality of information quantities," *IEEE Trans. Inf. Theory* 43(6):1982–1986, 1997.
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Trans. Inf. Theory* 44(4):1440–1452, 1998.
- D. Hammer, A. Romashchenko, A. Shen and N. Vereshchagin, "Inequalities for Shannon entropy and Kolmogorov complexity," *J. Comput. Syst. Sci.* 60(2):442–464, 2000.
- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and group theory," *IEEE Trans. Inf. Theory* 48(7):1992–1995, 2002.
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT*, pp. 41–44, 2007.
- R. W. Yeung, *Information Theory and Network Coding*, Springer, 2008, §13.3 (p. 330) and §15.2 (p. 369).
- T. H. Chan and A. Grant, "Dualities between entropy functions and network codes," *IEEE Trans. Inf. Theory* 54(10):4470–4487, 2008.
- R. Dougherty, C. Freiling and K. Zeger, "Non-Shannon information inequalities in four random variables," arXiv:1104.3602, 2011.
- M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo and D. Suciu, "Decision problems in information theory," *ICALP 2020*, LIPIcs 168, paper 106 (arXiv:2004.08783).
- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint," arXiv:2104.05634, 2021.
- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication," *IEEE Trans. Inf. Theory* 69(6), 2023, doi:10.1109/TIT.2023.3247570 (arXiv:2205.11461).
- M. Hannula, "Information inequality problem over set functions," *ICDT 2024*, LIPIcs 290, paper 19 (arXiv:2309.11818).
- L. Kühne and G. Yashfe, "On entropic and almost multilinear representability of matroids," *Duke Math. J.* 175(8):1363–1451, 2026 (arXiv:2206.03465).
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302, 2025.
- E. P. Csirmaz and L. Csirmaz, "Information inequalities for five random variables," *Computation* 14(2):42, 2026 (arXiv:2512.23316).
