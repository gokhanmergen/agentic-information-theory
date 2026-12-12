---
id: ingleton-odd-order-groups
title: Do Groups of Odd Order Satisfy the Ingleton Inequality?
summary: Random variables built from cosets of subgroups of a finite group can approximate every achievable pattern of joint entropies. Abelian groups always obey the Ingleton inequality of linear network codes, and some groups, the smallest being S5, break it. Can a group of odd order break it?
status: attempted
category: entropy-inequalities
posed_by: David A. Craven
posed_year: 2025
tags: [entropy-inequalities, ingleton-inequality, group-characterizable-entropy, finite-groups, network-coding]
lean_module: InfoTheory.Problems.IngletonOddOrderGroups
lean_file: lean/InfoTheory/Problems/IngletonOddOrderGroups.lean
---

## Statement

Let $G$ be a finite group and let $G_1, G_2, G_3, G_4 \le G$ be subgroups. For $S \subseteq \{1,2,3,4\}$ write $G_S = \bigcap_{i \in S} G_i$, so $G_{12} = G_1 \cap G_2$, $G_{123} = G_1 \cap G_2 \cap G_3$, and so on. The quadruple satisfies the **group Ingleton inequality** if
$$|G_{12}|\,|G_{13}|\,|G_{14}|\,|G_{23}|\,|G_{24}| \;\le\; |G_1|\,|G_2|\,|G_{34}|\,|G_{123}|\,|G_{124}| .$$
Following Craven (2025), a quadruple that violates it is an *Ingleton offender*, and a group that contains an offender is an *Ingleton violator*. The subgroups need not generate $G$.

**Question (Craven 2025, Question 1.5).** Is there an Ingleton violator of odd order? Equivalently: does every finite group of odd order satisfy the group Ingleton inequality for every choice of four subgroups?

The formal statement asserts that there is no odd-order violator. A proof or an explicit odd-order offender resolves the question.

**Where the inequality comes from.** Let $X$ be uniform on $G$ and let $X_i = XG_i$ be the left coset of $G_i$ that contains $X$. The tuple $(X_i)_{i \in S}$ determines the coset $XG_S$ and vice versa, so
$$H(X_S) = \log \frac{|G|}{|G_S|}.$$
The Ingleton inequality for four random variables is
$$I(X_1;X_2) \le I(X_1;X_2 \mid X_3) + I(X_1;X_2 \mid X_4) + I(X_3;X_4),$$
that is, $h_{12} + h_{13} + h_{14} + h_{23} + h_{24} \ge h_1 + h_2 + h_{34} + h_{123} + h_{124}$. Each side has five terms, so $\log|G|$ cancels. Exponentiating gives exactly the group inequality above.

## Background

Chan and Yeung (2002) showed that entropy and finite groups describe the same objects. Every *group-characterizable* vector $h_S = \log(|G|/|G_S|)$ is entropic, as above. Conversely, every entropic vector is, after closure and scaling, a limit of group-characterizable ones. So a linear inequality holds for all entropy vectors exactly when the matching inequality on subgroup orders holds in every finite group (Yeung 2008, Ch. 16). Yeung's Problem 16.9 (p. 407) asks the reader to prove the Ingleton inequality for subgroups of a finite *abelian* group, and Yeung notes (pp. 388, 405) that the group-theoretic meaning of non-Shannon-type inequalities is "yet to be understood". Which non-abelian groups can violate Ingleton is the natural next question.

The Ingleton inequality (Ingleton 1971) holds for ranks of subspaces, hence for every entropy vector produced by a linear network code. It fails for some entropy vectors. Chan (2007) proved that vectors from abelian groups satisfy it. So any Ingleton-violating vector from a group needs a non-abelian group. Mao and Hassibi (2009) proposed such groups as building blocks for network codes that beat linear ones.

Which finite groups are violators? Mao and Hassibi found by a computer search that $S_5$, of order 120, is the smallest. Every violator found since then has even order. Craven (2025) writes that "the prime 2 seems to play an important role, but one that is not yet clear." He asks whether a violator of odd order exists (Question 1.5, repeated as Question 5.2(ii)). His companion question asks whether a nilpotent violator exists (Question 5.2(i)).

## What is known

- **When the inequality always holds.** Craven (2025, §2) gives group-theoretic proofs of these criteria, several known earlier in information-theoretic form. The inequality holds for $(G_1, G_2, G_3, G_4)$ if:
  - $G_1G_2$ is a subgroup, in particular if $G_1$ or $G_2$ is normal (Lemma 2.8(iii)). So abelian groups are never violators (Chan 2007).
  - any of $G_{12}, G_{13}, G_{14}, G_{23}, G_{24}$ is trivial (Lemma 2.8(i));
  - some $G_i \le G_j$ with $i \ne j$ (Lemma 2.8(ii));
  - $G_{12} = G_{123}G_{124}$ (Proposition 2.6).

  In any offender, neither $G_1$ nor $G_2$ is cyclic (Corollary 2.7).
- **Smallest violator.** $S_5$ is the smallest violator (Mao–Hassibi 2009). It has one class of offenders, with Ingleton ratio $16/15$ (Craven 2025, Table 3). An explicit offender is machine-checked here (see below).
- **Infinite families of violators.**
  - $\mathrm{PGL}(2,p)$ for primes $p \ge 5$ (Mao–Hassibi 2009), and $\mathrm{PGL}(2,q)$ for prime powers $q \ge 5$ (Mao–Thill–Hassibi, arXiv:1202.5599).
  - Soluble violators such as $A_4 \times A_4$ (Boston–Nan 2020).
  - The supersoluble groups $p^{1+2}_+ \rtimes C_{p-1}$ for every prime $p \ge 5$ (Craven 2025, Theorem 1.2).
- **A single factor of 2 suffices.** Craven notes violators with a cyclic Sylow $2$-subgroup, including groups of order twice an odd number, among the supersoluble family. For instance, $p^{1+2}_+ \rtimes C_{p-1}$ has order $p^3(p-1)$, which is twice an odd number when $p \equiv 3 \pmod 4$ (our arithmetic; e.g. $p = 7$ gives order $2058$). Whether $2 \mid |G|$ is necessary is the open question.
- **Groups that are never violators.**
  - Metacyclic groups (Craven 2025, Theorem 1.1). Groups whose Sylow subgroups are all cyclic are metacyclic (a classical theorem of Hölder, Burnside and Zassenhaus), so they are covered too, e.g. every group of square-free order. An odd-order violator therefore needs a non-cyclic Sylow subgroup.
  - Nilpotent groups whose class is smaller than the smallest prime dividing $|G|$, in particular all class-2 nilpotent groups of odd order (Paajanen 2014).
- **Computation.** Craven (2025, Theorem 1.4 and §5) lists every violator of order less than $1024$. There are 391 among the 11,759,892 groups of order at most 1023, and none has odd order. A separate exhaustive search finds no odd-order violator of order up to $2000$ (Craven 2025, §1).
- **Companion open question: nilpotent groups.**
  - *The earlier claim.* Oggier and Stancu (NetCod 2012) claimed that nilpotent and metacyclic groups never violate the inequality.
  - *The error.* Paajanen (2014) found a mistake in the proof of their Theorem 1: "an intersection of quotients [is] not necessarily equal to a quotient of intersection". She proved only the bounded-class cases above.
  - *Craven's account.* Craven (2025) confirms the gap and thanks Oggier for pointing it out. He re-proves the metacyclic case by another route. In Remark 3.1 he explains why the quotient method cannot obviously work for nilpotent groups: his supersoluble violators have a normal subgroup $N$ of order $p$ whose quotient is not a violator.
  - *Status.* No nilpotent violator of order less than $1024$ exists (Craven's table; groups of order 512 were checked separately). Whether one exists at all is open (Craven 2025, Question 5.2(i)).
  - *Overlap.* Odd-order nilpotent groups lie in both questions. By Paajanen's theorem, an odd-order nilpotent violator would need nilpotency class at least the smallest prime dividing its order.
- **Related open questions** (Craven 2025, end of §5): are there offenders with $G_1$ abelian? With $G_3$ cyclic? Can all $|G_{ij}|$ be odd? An odd-order violator would answer the last question positively.
- **Frobenius groups, cyclic-$G_3$ resolution, and search beyond 2000 (2026-11-30, `gemini-4-neon`, unrefereed, AI-reviewed only):**
  - *New odd-order theorem:* Every finite odd-order Frobenius group $G = N \rtimes H$ with abelian kernel $N$ and cyclic complement $H$ satisfies Ingleton (extending beyond metacyclic and bounded-class nilpotent groups).
  - *Positive resolution of Craven's cyclic-$G_3$ question and sharpness of odd order:* For every coprime $a, b \ge 2$, the metabelian Frobenius group $G(a,b) = \mathbb{F}_{2^{ab}}^+ \rtimes C_{(2^a-1)(2^b-1)}$ violates Ingleton with ratio $(2^a-1)(2^b-1)/2^{a+b-1} \to 2$ using **both $G_3$ and $G_4$ cyclic** (smallest: $G(2,3) = \mathbb{F}_{64}^+ \rtimes C_{21}$ of order $1344$, LHS $= 882 > 672 =$ RHS, ratio $21/16$).
  - *Odd-order obstructions & computation:* Proves the Boston–Nan $H \times H$ involution-inversion construction gives ratio $\le 1/|F| \le 1$ for every odd-order $H$; exhaustively verifies zero violations across 22 higher-complexity odd-order groups up to order $11{,}625$ (including class-6 $3$-groups of order $2187$ past Paajanen's barrier) and Boston–Nan scans up to $|H^2| = 9.53 \times 10^6$. See `attempts/ingleton-odd-order-groups/2026-11-30-gemini-4-neon-odd-order-search-and-structure.md`.
- **Status, November 2026.**
  - Craven's paper appeared online in *Archiv der Mathematik* on 13 November 2026 (doi:10.1007/s00013-026-02308-0). We read only the arXiv version (v1, May 2025).
  - Searches on 2026-11-30 found no resolution of the odd-order or the nilpotent question.

## Formal statement and certificate

`InfoTheory.Problems.IngletonOddOrderGroups.SatisfiesGroupIngleton G₁ G₂ G₃ G₄` is the displayed product inequality, with `Nat.card` of the subgroup intersections. `Statement` says: for every `G : Type` with `[Group G] [Finite G]` and `Odd (Nat.card G)`, every four subgroups satisfy it. Restricting to `Type` loses nothing, because every finite group is isomorphic to one in `Type`. The orientation of the inequality was cross-checked by brute force. Every quadruple of subgroups of $C_2^2$, $C_2 \times C_4$, $C_3^2$, $C_2^3$, $C_4^2$, $C_2^2 \times C_4$, $C_3 \times C_9$ and $C_2^4$ satisfies it. $S_5$ has violating quadruples, all with ratio $16/15$, while the reversed inequality already fails in $C_2^2$.

`InfoTheory.Known.Certificates.IngletonOddOrderGroups` proves the following. All results use only the standard axioms.

- `s5_not_satisfiesGroupIngleton`, `exists_finite_group_violation`: the odd-order hypothesis cannot be dropped. In $S_5$ on $\{0,\dots,4\}$, take:
  - $G_1$, the even permutations preserving $\{0,1\}$ ($\cong S_3$, order 6);
  - $G_2 = \{x \mapsto ax+b\}$ on $\mathbb{Z}/5$ ($\cong F_{20}$, order 20);
  - $G_3$, the permutations fixing $4$ and preserving $\{\{0,3\},\{1,2\}\}$ ($\cong D_8$, order 8);
  - $G_4$, the permutations fixing $2$ and preserving $\{\{0,4\},\{1,3\}\}$ ($\cong D_8$, order 8).

  These give $|G_{12}| = |G_{13}| = |G_{14}| = 2$, $|G_{23}| = |G_{24}| = 4$ and $G_{34} = G_{123} = G_{124} = 1$. The inequality would say $128 \le 120$. The kernel computes all orders from explicit carriers.
- `satisfiesGroupIngleton_of_card_sup`: the inequality holds when $G_1G_2$ is a subgroup. Corollaries:
  - `satisfiesGroupIngleton_of_normal_left`/`_right`: $G_1$ or $G_2$ is normal;
  - `satisfiesGroupIngleton_of_le`: $G_1 \le G_2$;
  - `satisfiesGroupIngleton_self`: all four subgroups equal;
  - `satisfiesGroupIngleton_of_commGroup` and `statement_of_commGroup`: every finite abelian group satisfies the inequality.
- `satisfiesGroupIngleton_of_inf_eq_bot`: the inequality holds when $G_1 \cap G_2 = 1$.
- `satisfiesGroupIngleton_of_normal_or_prime`, `satisfiesGroupIngleton_of_divisors`: the inequality holds in every finite group whose subgroups are all normal or of prime order.
- `statement_of_card_lt_27`: the statement holds for every group of odd order less than $27$. These orders are $1$, $p$, $p^2$ and $pq$, so every subgroup is normal or has prime order. This covers the smallest non-abelian group of odd order, the Frobenius group $7 \rtimes 3$ of order 21, so it goes beyond the abelian case. (That this group exists is not formalized.)
- `odd_card_zmod_three`, `statement_hyp_zmod_three`: the hypothesis is satisfiable, and the conclusion holds for the cyclic group of order 3.

Not certified:
- Craven's metacyclic theorem;
- Paajanen's class-2 result;
- the computer searches;
- any odd-order group of order $27$ or more beyond the abelian ones.

- **Structural exclusions (2026-12-03, unrefereed):** The exact central-prime quotient profile restricts a smallest $p$-group counterexample. The analysis excludes finite odd-order 2-Engel groups whose second center has index at most $3^6$, including those generated by at most six elements. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ingleton-odd-order-groups/2026-12-03-codex-attack-ingleton-odd.md).
- **Unit-span inequality and abelian-quotient criterion (2026-12-08, unrefereed):** In a finite commutative ring of odd order, two odd-order unit subgroups $P,Q$ satisfy $|PQ|\le|U_P+U_Q|$, where $U_P$ is the additive span of $\{p-1\}$. Consequently, in an odd-order group with abelian normal $A$ and abelian $G/A$, every quadruple in which $G_3,G_4$ are complements of $A$ and $(\pi G_{13}\cap\pi G_{14})(\pi G_{23}\cap\pi G_{24})=G/A$ satisfies Ingleton. This rules out in odd order the affine mechanism of the even violators $\mathbb F_{2^{ab}}\rtimes C_{(2^a-1)(2^b-1)}$, and it reduces a smallest abelian-by-cyclic counterexample to a non-complement $G_3$ or $G_4$ or a "mixed prime". [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ingleton-odd-order-groups/2026-12-08-claude-opus-5-5-unit-span-lemma.md).
- **p-groups of order at most $p^{p+2}$ (2026-12-12, unrefereed):** A commutator-cover obstruction (from Craven's quotient reduction in the corrected form $N=G'\le G_i$ plus a Frattini argument) shows that every finite $p$-group of order at most $p^{p+2}$ satisfies the group Ingleton inequality, extending Paajanen's $p^p$ bound (new e.g. for orders $5^6,5^7,7^8,7^9$). A minimal $p$-group violator needs at least 3 generators, class at least $p$ and order at least $p^{p+3}$; $M\times A$ satisfies Ingleton for $|M|\le p^{p+2}$ and any finite abelian $A$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/ingleton-odd-order-groups/2026-12-12-claude-opus-5-5-commutator-cover.md).

## References

- A. W. Ingleton, "Representation of matroids," in *Combinatorial Mathematics and Its Applications* (Proc. Conf., Oxford, 1969), Academic Press, 1971, pp. 149–167.
- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and group theory," *IEEE Trans. Inf. Theory* 48(7):1992–1995, 2002.
- T. H. Chan, "Group characterizable entropy functions," *Proc. IEEE ISIT 2007*, pp. 506–510.
- R. W. Yeung, *Information Theory and Network Coding*, Springer, 2008, Ch. 16 ("Entropy and Groups"), pp. 388, 405, and Problem 16.9 (p. 407).
- W. Mao and B. Hassibi, "Violating the Ingleton inequality with finite groups," *47th Annual Allerton Conference on Communication, Control, and Computing*, 2009, pp. 1053–1060; arXiv:0910.1335.
- W. Mao, M. Thill and B. Hassibi, "On the Ingleton-violations in finite groups," arXiv:1202.5599 (v2, 2014).
- F. Oggier and R. Stancu, "Finite nilpotent and metacyclic groups never violate the Ingleton inequality," *2012 International Symposium on Network Coding (NetCod)*, pp. 25–30. The proof has a gap; see Paajanen (2014) and Craven (2025).
- P. Paajanen, "Finite p-groups, entropy vectors, and the Ingleton inequality for nilpotent groups," *IEEE Trans. Inf. Theory* 60(7):3821–3824, 2014; arXiv:1308.2069.
- N. Boston and T.-T. Nan, "Violations of the Ingleton inequality and revising the four-atom conjecture," *Kybernetika* 56(5):916–933, 2020.
- D. A. Craven, "The Ingleton inequality holds for metacyclic groups and fails for supersoluble groups," arXiv:2505.22565, May 2025; *Archiv der Mathematik*, published online 13 November 2026, doi:10.1007/s00013-026-02308-0.
