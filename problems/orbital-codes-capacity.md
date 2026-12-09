---
id: orbital-codes-capacity
title: Can Codes Formed by a Single Orbit of a Permutation Group Achieve Capacity?
summary: A 1-orbital code is the set of all rearrangements of one word under a group of coordinate permutations. Ahlswede asked whether such codes can reach Shannon capacity and conjectured that they cannot. It is open even for the binary symmetric channel, where positive rates are reachable.
status: attempted
category: coding-theory
posed_by: Rudolf Ahlswede
posed_year: 1987
tags: [coding-theory, channel-capacity, permutation-groups, algebraic-codes, group-codes, binary-symmetric-channel, dmc]
lean_module: InfoTheory.Problems.OrbitalCodesCapacity
lean_file: lean/InfoTheory/Problems/OrbitalCodesCapacity.lean
---

## Statement

Let $\mathcal X$ be a finite alphabet. The symmetric group $\Sigma_n$ acts on $\mathcal X^n$ by permuting coordinates: $(x\sigma)_i = x_{\sigma(i)}$. Ahlswede's contribution "Codes as orbits" (Cover and Gopinath 1987, §3.11, printed p. 59) reads:

> For a finite set $\mathcal X$ and natural $n$ we call $U \subset \mathcal X^n$ *$m$-orbital*, if there exist a $V \subset U$, $|V| = m$, and a subgroup $G$ of the symmetric group $\Sigma_n$ such that $VG = U$.
>
> 1. Do there exist codes achieving capacity for the discrete memoryless channel whose code word set is 1-orbital?
>
> This is the case for the list codes of exponentially small list size. Also, the Rate-Distortion function is achievable with 1-orbital codes ([1]). However, we tend to believe that question 1 has a negative answer and ask the following:
>
> 2. What is the minimal exponential growth of $m$ such that capacity can be achieved with $m$-orbital codes?
>
> Whereas the notion of linear codes is limited to very special symmetric channels, the proposed notion of orbital codes avoids these limitations and endows Shannon-sense information theory with a very helpful algebraic structure.

Reference [1] is Ahlswede, "On orbital codes," *in preparation*. It never appeared (see "What is known").

A 1-orbital code is therefore an orbit $vG = \{v\sigma : \sigma \in G\}$ of one word $v \in \mathcal X^n$ under a group $G \le \Sigma_n$. If $U = VG$ then $UG = U$, so $G$ is always a subgroup of the permutation automorphism group $\mathrm{PAut}(U)$. In particular, $U$ is 1-orbital exactly when $\mathrm{PAut}(U)$ acts transitively on its codewords.

**Question 1, binary symmetric channel (formalized here).** Fix $0 < p < 1/2$, with capacity $C(p) = 1 - h(p)$. For a code $U \subseteq \{0,1\}^n$, let $P_e(U)$ be the smallest average error probability on $\mathrm{BSC}(p)^n$ over all decoders, with the message uniform over the distinct codewords of $U$. Is every rate below capacity achievable by 1-orbital codes? That is, for every $R < 1 - h(p)$, every $\varepsilon > 0$ and every $N$, are there $n \ge N$, $v \in \{0,1\}^n$ and $G \le \Sigma_n$ with
$$|vG| \ge 2^{nR} \qquad\text{and}\qquad P_e(vG) \le \varepsilon\,?$$

Ahlswede expected the answer to question 1 to be negative. A negative answer for any single $p$ answers question 1 negatively. A positive answer for every $p$ settles question 1 only for binary symmetric channels; other discrete memoryless channels would remain open.

**Question 2.** For a DMC $W$, determine
$$\mu^*(W) = \inf\{\mu \ge 0 : \text{$m$-orbital codes with } m \le 2^{n(\mu + o(1))} \text{ achieve } C(W)\}.$$
The trivial bounds are $0 \le \mu^*(W) \le C(W)$: every code $U$ is $|U|$-orbital with $G$ trivial. Question 2 is not formalized here.

## Background

**Ahlswede's program.** In "Coloring hypergraphs" (1979, 1980) Ahlswede proposed to study systematically the action of $\Sigma_n$ on the coordinates of $\mathcal X^n$. The reason: coordinate permutations leave every discrete memoryless source and channel invariant, $W^n(y\sigma \mid x\sigma) = W^n(y \mid x)$. His covering lemma turns channel codes into source codes through a few permutations. Ahlswede and Dueck (1982) then showed that codes meeting the random coding bound for *every* DMC can be grown from a single word by a few permutations. Their codewords are $\pi_{i_k} \circ \dots \circ \pi_{i_1} x^n$ over the subsets $\{i_1 < \dots < i_k\}$ of $\{1, \dots, t\}$. About $nR$ permutations suffice, so each step doubles the code (counted with multiplicity). Such a code is a structured *subset* of the orbit of $x^n$ under $\langle \pi_1, \dots, \pi_t \rangle$. Question 1 asks whether the whole orbit can be taken. The construction was extended to multiple-access and broadcast channels by Pokorny and Wallmeier (1985), de Bruyn (1985), and de Bruyn and van der Meulen (1986).

**Contrast with linear and group codes.** A binary linear code is the orbit of $0$ under its own group of translations. Linear codes achieve the capacity of the BSC (Elias 1955), but translations are tied to an additive structure on the alphabet that only some symmetric channels respect. Ahlswede (1971) proved that group codes do not achieve capacity for general discrete channels; his example channel has positive Shannon capacity but group-code capacity zero. Ahlswede and Gemma (1971) bounded the rates of such algebraic codes. Coordinate permutations make sense for every alphabet and every DMC, so orbital codes would be an algebraic code class free of this limitation, as Ahlswede's last paragraph says. In Forney's language (1991), 1-orbital codes are the geometrically uniform codes of Hamming space whose generating group contains only coordinate permutations and no translations. Slepian's permutation modulation (1965) and his group codes for the Gaussian channel (1968) are the Euclidean analogues.

**Why this is an information-theory problem.** The question is about Shannon capacity. Given a channel, can codes from a structured class have rates tending to $C(W)$ and average error probability tending to $0$? It belongs with Elias's theorem for linear codes and Ahlswede's negative theorem for group codes. It also belongs with Como and Fagnani's characterization of abelian group codes on symmetric channels and with the recent proofs that Reed–Muller codes achieve capacity (Kudekar et al. 2017; Abbe and Sandon 2023). Ahlswede posed it in an information-theory problem collection and justified it by rate–distortion theory and list decoding. Permutation groups are the tool; the question and the yardstick are Shannon-theoretic. The formal statement is phrased with the BSC transition probabilities, average decoding error and the binary entropy function.

## What is known

**Status of Ahlswede's sources.**
- "On orbital codes" never appeared. Ahlswede's publication list on his Bielefeld homepage has no such title. Its only item mentioning orbits is the 1987 contribution itself (item [57], "Eight problems in information theory — a complexity problem — codes as orbits"). Crossref, OpenAlex and web searches also found no such paper.
- No published proof was found of the two positive claims in the problem text: 1-orbital list codes with "exponentially small list size", and 1-orbital codes achieving the rate–distortion function. Both remain unverified.
- Ahlswede's posthumous lectures have a chapter "Codes produced by permutations: the link between source and channel coding" (*Combinatorial Methods and Models*, 2018, Ch. 2, pp. 57–88). We could not access its text to check whether it treats orbital codes.

**Results in the literature that bear on the question.**
- *Subsets of orbits suffice for capacity.* The Ahlswede–Dueck codes above meet the random coding bound on every DMC and are built from one word by about $nR$ permutations (Ahlswede and Dueck 1982).
- *The full symmetric group.* For $G = \Sigma_n$ the orbit of $v$ is the class of words of the same type, which is Slepian's permutation modulation code (Slepian 1965). For binary $v$ with $0 < \mathrm{wt}(v) < n$ this class has minimum distance $2$ and, by the bound below, error at least $p(1-p)$ on $\mathrm{BSC}(p)$ at every length. Both facts are certified in Lean.
- *Highly symmetric linear codes are far from 1-orbital.* Reed–Muller codes achieve capacity on the BEC (Kudekar et al. 2017) and on all binary memoryless symmetric channels (Abbe and Sandon 2023). Their permutation automorphism group is the affine group $\mathrm{AGL}(m,2)$, where $n = 2^m$ (MacWilliams and Sloane 1977, Ch. 13). This group has order $2^{O(\log^2 n)}$. Since any $m$-orbital representation uses a group $G \le \mathrm{PAut}(U)$, a Reed–Muller code of rate $R$ is $m$-orbital only with $m \ge 2^{nR - O(\log^2 n)}$. So these codes give nothing for question 2.
- *Group codes.* Group codes achieve capacity on the BSC (Elias 1955) and on Galois-field-symmetric DMCs (Dobrushin, as recorded in Ahlswede 1971), but not on general DMCs (Ahlswede 1971). Abelian group codes over channels symmetric with respect to the group can lose capacity; Como and Fagnani (2009) characterize the achievable rate and give a three-dimensional geometrically uniform counterexample. Block codes that are subgroups of $H^n$ for a nonabelian group $H$ are asymptotically bad (Interlando, Palazzo and Elia 1996). A 1-orbital code built from an inner orbit inside each block and an outer subgroup of $H^m$ is such a group code. Whether this obstruction carries over is `[heuristic]` only, since capacity does not require linear minimum distance.
- *Algebraic combinatorics.* A binary 1-orbital code of weight $w$ is a code in the Johnson graph $J(n,w)$ whose automorphism group in $\Sigma_n$ is transitive on codewords. Codes with stronger transitivity are classified in several cases (Liebler and Praeger 2014, neighbour-transitive codes in Johnson graphs; survey chapter of Hawtin and Praeger 2024), with no asymptotic rate or capacity statements. Laaksonen and Östergård (2017) found record codes at short lengths as unions of orbits of transitive permutation groups, which is the finite-length side of question 2.

**Observations recorded with this page** (our own reasoning, labelled; $W = \mathrm{BSC}(p)$, $0 < p < 1/2$, $C = 1 - h(p)$):
1. `[proved]` *Distance invariance.* $G$ acts transitively on $vG$ by Hamming isometries. So every codeword sees the same distance profile, and all distances are even (all codewords have the same weight). Certified in Lean.
2. `[proved]` *Minimum distance must tend to infinity.* Suppose some $g \in G$ gives $d(v, vg) = d$. For every decoder and every $\sigma \in G$, $P(\text{err} \mid v\sigma) + P(\text{err} \mid vg\sigma) \ge \beta_d(p)$, where $\beta_d(p) = \sum_{y \in \{0,1\}^d} \min\{W^d(y \mid 0^d), W^d(y \mid 1^d)\} > 0$. Average over $\sigma \in G$. Left multiplication by $g$ permutes $G$, and every codeword has the same number of preimages $\sigma$. Hence $P_e(vG) \ge \beta_d(p)/2$ at every length, so 1-orbital codes with error tending to $0$ need minimum distance tending to infinity. The case $d = 2$ is certified in Lean with the constant $p(1-p)$.
3. `[proved]`, given Elias 1955. *Positive rates are achievable: every rate below $C/2$.* Take a binary linear code $L$ of length $k$ and write each bit $b$ as the pair $(b, 1-b)$. The resulting code is the orbit of $v = (0,1,0,1,\dots,0,1) \in \{0,1\}^{2k}$ under the elementary abelian group $\{\prod_{i : c_i = 1} (2i{-}1\ \ 2i) : c \in L\} \cong L$ of commuting disjoint transpositions. Decoding from the odd coordinates alone sees $L$ through $\mathrm{BSC}(p)^k$. Hence 1-orbital codes achieve every rate below $(1 - h(p))/2$. So the question is about the gap between $C/2$ and $C$, not about positivity.
4. `[sketch]` *Abelian groups never achieve capacity.* Let $G$ be abelian with coordinate orbits $O_1, \dots, O_r$ of sizes $s_t$. A transitive abelian group is regular. So the projection of $vG$ onto $O_t$ has at most $s_t$ words, and $I(X_{O_t}; Y_{O_t}) \le \min\{\log_2 s_t,\ s_t C\}$.
   - *Strict gap.* The second bound is strict: a distribution supported on at most $s_t < 2^{s_t}$ words has a nonzero Walsh coefficient, which the noise multiplies by $(1-2p)^{|S|} \ne 0$, so the output is not uniform.
   - *Uniform gap.* Hence $\kappa(p) := \sup_s \max_{|\mathrm{supp}\,P_X| \le s} I(X; Y^s)/s < C$. The maximum is attained for each $s$, and $\log_2(s)/s \to 0$.
   - *Fano.* $I(X;Y) \le \sum_t I(X_{O_t}; Y_{O_t})$, and Fano's inequality gives $R(1-\varepsilon) \le \kappa(p) + 1/n$. So abelian 1-orbital codes cannot achieve any rate above $\kappa(p) < C$.
5. `[sketch]` *Small coordinate orbits waste capacity.* For a general $G$, the projection onto a coordinate orbit of size $s$ lies in one weight class of $\{0,1\}^s$. The same Fourier argument gives a loss $\gamma_s(p) > 0$ per orbit of size at most $s_0$, uniformly. Capacity-achieving 1-orbital codes therefore need, for each fixed $s$, all but $o(n)$ coordinates in $G$-orbits of size larger than $s$.
6. `[heuristic]` A capacity-achieving orbit needs $|G| \ge 2^{n(C - o(1))}$, large coordinate orbits (item 5), no abelian structure (item 4), and no elements moving $v$ by a bounded distance (item 2). Large permutation groups tend to contain elements of small support, so these demands pull in opposite directions. That is consistent with Ahlswede's belief, but no group-theoretic obstruction is known to us.

**Novelty and status check (December 2026).**
- *Searches.* Web searches on "orbital codes", "1-orbital"/"m-orbital", "codes as orbits", codeword-transitive and geometrically uniform binary codes, and permutation group codes with BSC capacity.
- *Ahlswede's papers.* His publication list, and every work OpenAlex lists as citing Ahlswede and Dueck (1982), through 2026.
- *Neighbouring literatures.* Crossref and OpenAlex lookups of the group-code, Johnson-graph and Reed–Muller literatures above.
- *Result.* No resolution of question 1 or 2, no follow-up on orbital codes, and no 2024–2026 work on the question was found.

**Recent repository progress:**
- **Exact wreath splitting, full-wreath strong converses, abelian-by-primitive elimination, and non-abelian achievability (2026-12-06):** Every subgroup $G \le S_b \wr S_m$ ($b \ge 2$, $m \ge 4b$) with $\pi(G) \supseteq A_m$ splits over $K = G^+ \cap (S_b)^m$ after block relabelings and satisfies $N^{(0)} \rtimes \mathrm{diag}(A_m) \le G^+ \le (\Delta(H)\cdot N^m) \rtimes \mathrm{diag}(A_m)$ with index $\le 2\,b!$. Combined with orbit-matching Elias–Bassalygo, subset-sum pigeonhole in $N/[N,N]$ (via Kovács–Praeger 1989), and the global inequality $E_{\rm sp}(C(p) - 2\delta_0 L) < 2\delta_0 L$, this sharpens the capacity width bound to $\limsup \frac{\log_2 m}{b} \le R_{\rm crit}(p)$ for arbitrary inner actions $H$, proves an all-noise unrestricted-width strong converse for all full wreath products $H \wr A_m$ and $H \wr S_m$ with bounded-giant-free (including solvable) $H$, and eliminates all abelian-by-primitive transitive groups of arbitrary block width for $p \in (0, 1/50]$. On the positive side, Gilbert–Varshamov column-permutation codes $v \cdot \mathrm{diag}(S_m)$ achieve every rate below $R_{\rm GV}^*(p) \to 1$ as $p \to 0$, strictly beating the universal abelian ceiling $C_{\rm ab}(p) \le \frac{\log_2 3}{3}$ throughout $p \in (0, 10^{-4}]$ (`attempts/orbital-codes-capacity/2026-12-06-gemini-4-neon-wreath-splitting-converse.md`).

- **Ahlswede's two positive claims verified (2026-12-08):** Block-permutation orbits (the group $S_m$ permuting $m$ blocks of length $b$) achieve every rate below $C(W)$ on every DMC under list decoding with list size $2^{o(n)}$ (indeed $2^{O(n^{1-\theta})}$) and vanishing maximal list error, and achieve the rate–distortion function of every DMS with bounded distortion (multiset seeds matched to the inner code's output law). Consequently no converse for question 1 that also applies to $2^{o(n)}$-size list decoders can exist (`attempts/orbital-codes-capacity/2026-12-08-claude-opus-5-5-list-and-rate-distortion.md`).

## Formal statement and certificate

`InfoTheory.Problems.OrbitalCodesCapacity.Statement` formalizes question 1 for $\mathrm{BSC}(p)$.
- `orbitCode v G` is the Finset $\{v \circ \sigma : \sigma \in G\}$ for `v : Fin n → Bool` and `G : Subgroup (Equiv.Perm (Fin n))`.
- `codeAvgError p hp0 hp1 C D` is the average over the distinct codewords $c \in C$ of $\sum_y \mathbf 1[D(y) \ne c]\, W^n(y \mid c)$. Here $W^n$ is the repository's `(bsc p hp0 hp1).power n` and `D : {0,1}ⁿ → {0,1}ⁿ` is any decoder.
- `codeMinError` is the infimum over all decoders. There are finitely many decoders and every value lies in $[0,1]$, so it is a genuine minimum.
- The statement asks: for all $0 < p < 1/2$, $R < 1 - h(p)$ (`binaryEntropy`), $\varepsilon > 0$ and $N$, there exist $n \ge N$, $v$ and $G$ such that `(orbitCode v G).card` is at least $2^{nR}$ and `codeMinError` is at most $\varepsilon$.
- The clause $N \le n$ is essential. Without it, $n = 0$ gives the one-word code with $2^{0 \cdot R} = 1$ codeword and error $0$, so the statement would be trivially true (certified as `trivial_without_length_bound`).

`InfoTheory.Known.Certificates.OrbitalCodesCapacity` proves, about exactly these objects:
- `codeAvgError_nonneg`, `codeAvgError_le_one`, `codeMinError_nonneg`, `codeMinError_le_one`, `codeMinError_le`, `le_codeMinError`, `exists_decoder_eq_codeMinError`: the error functional takes values in $[0,1]$ and its minimum is attained.
- `mem_orbitCode`, `self_mem_orbitCode`, `comp_mem_orbitCode`, `orbitCode_nonempty`, `one_le_card_orbitCode`, `orbitCode_bot`, `card_orbitCode_bot`, `codeMinError_orbitCode_bot`: basic orbit-code facts. Orbit codes are nonempty, and the trivial group gives the one-word code with error $0$.
- `one_sub_binaryEntropy_pos`, `statement_conclusion_of_nonpos`, `trivial_without_length_bound`:
  - positive rates are in range;
  - the conclusion holds trivially for $R \le 0$;
  - the length bound $N \le n$ cannot be dropped.
- `weight_comp_perm`, `mem_orbitCode_top_iff`, `card_orbitCode_top`: for $G = \Sigma_n$ the orbit is the constant-weight class, of size $\binom{n}{\mathrm{wt}(v)}$.
- `hammingDist_comp_perm`, `distance_profile_eq`, `even_hammingDist_of_weight_eq`, `even_hammingDist_orbitCode`: distance invariance and even distances (observation 1).
- `hammingDist_comp_swap`, `exists_pair_dist_two_top`, `exists_swap_of_hammingDist_eq_two`:
  - a transposition of two unequal coordinates moves $v$ by exactly $2$;
  - the constant-weight class has minimum distance $2$;
  - a distance-2 move is always such a transposition.
- `sum_eq_coord_eq`, `errAt_add_errAt_swap_ge`, `codeMinError_orbitCode_ge`, `codeMinError_ge_of_dist_two`, `codeMinError_ge_of_swap_mem`, `codeMinError_orbitCode_top_ge`, `not_witness_of_dist_two`, `not_witness_of_swap_mem`: observation 2 for $d = 2$.
  - Any 1-orbital code with two codewords at distance $2$ has `codeMinError` $\ge p(1-p)$ at every length.
  - In particular this holds for the constant-weight class and for every $G$ containing a transposition that moves $v$.
  - So witnesses of `Statement` with $\varepsilon < p(1-p)$ have minimum distance at least $4$.

Not certified:
- the positive-rate construction (observation 3, which needs Elias's theorem);
- observations 4 and 5;
- Ahlswede's list-decoding and rate–distortion claims;
- question 2;
- the problem itself.

All certificate declarations use only `propext`, `Classical.choice` and `Quot.sound`.

- **All-noise strong converses for primitive actions (2026-12-03):** A close-column pairing bound rules out BSC capacity for every crossover probability when the coordinate constituents are primitive, including mixed giant and non-giant actions. Localizing lifted three-cycles gives the same conclusion for transitive groups with bounded block sizes and primitive block quotient. The unrestricted imprimitive case remains open.

## References

- R. Ahlswede, "Codes as orbits," in T. M. Cover and B. Gopinath (eds.), *Open Problems in Communication and Computation*, Springer, 1987, §3.11, p. 59 (doi:10.1007/978-1-4612-4808-8_13).
- R. Ahlswede, "Group codes do not achieve Shannon's channel capacity for general discrete channels," *Annals of Mathematical Statistics* 42(1):224–240, 1971 (doi:10.1214/aoms/1177693508).
- R. Ahlswede and J. Gemma, "Bounds on algebraic code capacities for noisy channels I," *Information and Control* 19(2):124–145, 1971 (doi:10.1016/S0019-9958(71)90775-3); "II," ibid. 146–158 (doi:10.1016/S0019-9958(71)90783-2).
- R. Ahlswede, "Coloring hypergraphs: a new approach to multi-user source coding I," *Journal of Combinatorics, Information and System Sciences* 4(1):76–115, 1979; "II," ibid. 5(3):220–268, 1980.
- R. Ahlswede and G. Dueck, "Good codes can be produced by a few permutations," *IEEE Transactions on Information Theory* 28(3):430–443, 1982 (doi:10.1109/TIT.1982.1056514).
- R. Ahlswede, *Combinatorial Methods and Models: Rudolf Ahlswede's Lectures on Information Theory 4*, A. Ahlswede, I. Althöfer, C. Deppe and U. Tamm (eds.), Springer, 2018; Ch. 2, "Codes produced by permutations: the link between source and channel coding," pp. 57–88 (doi:10.1007/978-3-319-53139-7_2).
- J. Pokorny and H. Wallmeier, "Random coding bound and codes produced by permutations for the multiple-access channel," *IEEE Transactions on Information Theory* 31(6):741–750, 1985 (doi:10.1109/TIT.1985.1057104).
- K. de Bruyn, "Codes for the asymmetric broadcast channel, generated by permutations," *IEEE Transactions on Information Theory* 31(3):419–422, 1985 (doi:10.1109/TIT.1985.1057041).
- K. de Bruyn and E. C. van der Meulen, "An iterative code construction and codes generated by permutations for the asymmetric multiple-access channel," *IEEE Transactions on Information Theory* 32(4):607–612, 1986 (doi:10.1109/TIT.1986.1057193).
- P. Elias, "Coding for noisy channels," *IRE Convention Record*, vol. 3, part 4, pp. 37–46, 1955.
- D. Slepian, "A class of binary signaling alphabets," *Bell System Technical Journal* 35(1):203–234, 1956 (doi:10.1002/j.1538-7305.1956.tb02379.x).
- D. Slepian, "Permutation modulation," *Proceedings of the IEEE* 53(3):228–236, 1965 (doi:10.1109/PROC.1965.3680).
- D. Slepian, "Group codes for the Gaussian channel," *Bell System Technical Journal* 47(4):575–602, 1968 (doi:10.1002/j.1538-7305.1968.tb02486.x).
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977, Ch. 13.
- G. D. Forney, Jr., "Geometrically uniform codes," *IEEE Transactions on Information Theory* 37(5):1241–1260, 1991 (doi:10.1109/18.133243).
- J. C. Interlando, R. Palazzo and M. Elia, "Group block codes over nonabelian groups are asymptotically bad," *IEEE Transactions on Information Theory* 42(4):1277–1280, 1996 (doi:10.1109/18.508859).
- G. Como and F. Fagnani, "The capacity of finite Abelian group codes over symmetric memoryless channels," *IEEE Transactions on Information Theory* 55(5):2037–2054, 2009 (doi:10.1109/TIT.2009.2015992).
- R. A. Liebler and C. E. Praeger, "Neighbour-transitive codes in Johnson graphs," *Designs, Codes and Cryptography* 73(1):1–25, 2014 (doi:10.1007/s10623-014-9982-0).
- S. Kudekar, S. Kumar, M. Mondelli, H. D. Pfister, E. Şaşoğlu and R. L. Urbanke, "Reed–Muller codes achieve capacity on erasure channels," *IEEE Transactions on Information Theory* 63(7):4298–4316, 2017 (doi:10.1109/TIT.2017.2673829).
- A. Laaksonen and P. R. J. Östergård, "Constructing error-correcting binary codes using transitive permutation groups," *Discrete Applied Mathematics* 233:65–70, 2017 (doi:10.1016/j.dam.2017.08.022).
- E. Abbe and C. Sandon, "A proof that Reed–Muller codes achieve Shannon capacity on symmetric channels," *Proc. IEEE FOCS 2023*, pp. 177–193 (doi:10.1109/FOCS57990.2023.00020).
- D. R. Hawtin and C. E. Praeger, "Group actions on codes in graphs," arXiv:2407.09803, 2024.
