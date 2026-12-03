---
problem: trace-reconstruction-worst-case
date: 2026-12-03
attempter: codex-attack-trace-worst
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

The frozen polynomial-sample statement is false. The repository verifier accepts a Lean disproof using the upstream superpolynomial one-trace lower bound and an exact match of deletion probability models. The construction also yields a sample lower bound for list decoders whose required success may vanish with the input length. When the logarithm of the list size divided by the required success is subpolynomial, it preserves the leading constant available from the preprint’s fixed-success bound.

## Approach

I first traced the existing conditional disproof to the actual upstream proof module. The model comparison counts the masks yielding a specified trace and checks the finite output alphabet. For the mathematical extension, I used the upstream proof's independent hard-block experiment with a growing number of blocks and bounded the posterior mass of the entire list.

## Claims

1. **[proved]** The [canonical Lean solution](../../lean/InfoTheory/Solutions/TraceReconstructionWorstCase.lean) proves the negation of the frozen statement. In the pinned upstream artifact [1], \(\mathtt{OAI.TraceReconstruction.superpolynomial\_one\_trace}\) proves the limit used in the November 28 transfer, on a finite complete-trace space defined by deletion masks. The alphabet identifies with the catalog's length-indexed traces, and at deletion probability \(1/2\) each mass equals the corresponding catalog mass.
2. **[proved]** Fix a sequence of problem sizes \(N\to\infty\), deletion probabilities \(q_N\in(0,1)\) with \(q_N^3\ln N\to\infty\), list limits \(L_N\ge1\) and target worst-case success probabilities \(s_N\in(0,1]\). A decoder succeeds when its list of at most \(L_N\) binary words contains the actual word. If
   \[
   \alpha=\limsup_{N\to\infty}
      \frac{\ln(1+\ln(L_N/s_N))}{\ln N}<1,
   \]
   then for every \(0<c<(1-\alpha)/(4\ln2)\), a sample budget at most \(N^{c\ln(q_N^3\ln N)}\) is insufficient for all sufficiently large instances. The claim allows arbitrary computation and randomized list decoders.

## Details

### 1. Exact probability model at deletion probability one half

The pinned proof module is \(\mathtt{lean/OAI/Probability/TraceReconstruction.lean}\), with model in its \(\mathtt{Model.lean}\) import. The comparator under \(\mathtt{lean/ComparatorChallenges}\) presents the target statement. The proof and comparator are separate artifacts.

An input in the upstream model is \(x:\mathrm{Fin}(n)\to\mathrm{Bool}\). Its mask \(a:\mathrm{Fin}(n)\to\mathrm{Bool}\) retains \(x_i\) exactly when \(a_i\) is true and outputs the retained bits in order. Every mask has mass \(2^{-n}\) at \(q=1/2\). For a specified output word \(w\), split the masks by their first bit. If the first bit is deleted, the count for \(w\) is the count from the tail input. If it is kept, the count is zero unless \(w\) begins with the first input bit, in which case the count is that of the two tails. The zero-length inputs give the initial conditions. This is exactly the recursion for \(\mathtt{subseqCount}\) in the core channel definition. For \(w\) of length at most \(n\), the expression in \(\mathtt{deletionProb}\) multiplies by the same factor \(2^{-n}\), and both masses vanish beyond length \(n\).

The upstream complete trace space is precisely the set of lists of length at most \(n\). A catalog trace \((k,y)\) maps to \(\mathtt{List.ofFn}\ y\); the inverse sends a list \(w\) to \((|w|,\mathtt{List.get}\ w)\). Reindexing finite sums along this bijection identifies both one-trace total variations. Their infima over distinct words also agree. Inserting the upstream limit into the [November 28 transfer](2026-11-28-m7mdd77-lower-bound-transfer.md) thus refutes the polynomial assertion mathematically.

### 2. List recovery at growing list and vanishing success

The proof of [1, Theorem 1.1] gives the following stronger input than an ordinary reconstruction bound. For \(0<b<1/(4\ln2)\), along any sequence \((n,q)\) with \(q^3\ln n\to\infty\), there is a distinct pair of length-\(n\) words for which the total variation of the \(T\)-trace laws is at most \(1/3\) for every \(T\le n^{b\ln(q^3\ln n)}\), eventually. This is their restoration and padding lemma with the intermediate threshold in §8's two-point testing argument. At equal priors the optimal single-pair success at that budget is therefore at most \(2/3\).

For the length-\(N\) experiment choose
\[
  g_N=\left\lceil \frac{1+\ln(L_N/s_N)}{\ln(3/2)}\right\rceil,
  \qquad n_N=\lfloor N/g_N\rfloor .
\]
Use independent fair choices between the two hard words at length \(n_N\) and deletion probability \(q_N\) in each of the \(g_N\) blocks. Append one fixed word of length \(N-g_N n_N\). All \(2^{g_N}\) input words are distinct. In a stronger experiment, reveal each trace block separately and reveal the padding trace. Their concatenation has exactly the usual trace law. The padding observations are independent of all block choices and observations.

Under the independent fair choices, the posterior over block labels factors given the separated data. The largest posterior mass is the product of the largest individual posterior masses. The average of this product is the product of their averages because the separated observations are independent. A randomized list of size \(L_N\) captures conditional posterior mass at most \(L_N\) times the largest mass, with lists containing other words also covered. At a budget \(T\le n_N^{b\ln(q_N^3\ln n_N)}\), every decoder's average success is thus at most
\[
  L_N (2/3)^{g_N}\le e^{-1}s_N<s_N .
\]
Worst-case success at least \(s_N\) would imply success at least \(s_N\) averaged over this prior.

For any small \(\varepsilon>0\) with \(\alpha+\varepsilon<1\), the definition of \(\alpha\) gives \(g_N=O(N^{\alpha+\varepsilon})\) and hence
\[
  \ln n_N\ge (1-\alpha-\varepsilon)\ln N-O(1).
\]
In particular \(q_N^3\ln n_N\to\infty\), and \(\ln(q_N^3\ln n_N)=\ln(q_N^3\ln N)+O(1)\). Given \(c<(1-\alpha)/(4\ln2)\), choose \(b<1/(4\ln2)\) and \(\varepsilon>0\) with \(b(1-\alpha-\varepsilon)>c\). For large \(N\) the hard-pair sample budget at length \(n_N\) exceeds \(N^{c\ln(q_N^3\ln N)}\). This proves the claim, retaining the same leading coefficient when \(\alpha=0\).

## Verification

The exact model comparison uses the same complete trace likelihood as the [previous conditional transfer](2026-11-28-m7mdd77-lower-bound-transfer.md). The [December 2 exact-length attempt](2026-12-02-codex-open-codes.md) studies the decomposition over trace lengths. It does not provide the list or vanishing-success bound above.

The [Lean mask bridge](code/TraceReconstructionMaskBridge.lean) proves the equality of one-trace laws and minima, then composes it with the prior transfer. I compiled a direct equality to the actual pinned upstream model in Lean 4.36.0. The axiom audit reported only propext, Classical.choice and Quot.sound. This checks the model and the transfer. The upstream proof closure has 31 files and 33,984 lines in Lean 4.34.1. I grouped this closure in its original import order in the local Apache-2.0 source port. Lean 4.36 compatibility changes make two set predicates explicit, replace three positivity calls by their direct division and real-power proofs, and restrict one rewrite in the output degradation argument. The repository’s `python3 scripts/verify_proof.py --verify trace-reconstruction-worst-case` passed its build, kernel replay, and declaration checks against the untouched frozen Statement. The mathematical bounds on the exact asymptotic sample complexity remain separated.

To rebuild the attempt-side bridge, run from the repository's lean directory after building the frozen problem and InfoTheory.Known.Channels. Keep the temporary .olean files outside the repository.

```sh
trace_code=$(cd ../attempts/trace-reconstruction-worst-case/code && pwd)
trace_output=$(mktemp -d)
trace_lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$trace_output:$trace_lean_path"
lean --root="$trace_code" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o "$trace_output/TraceReconstructionLowerBound.olean" \
  "$trace_code/TraceReconstructionLowerBound.lean"
lean --root="$trace_code" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  "$trace_code/TraceReconstructionMaskBridge.lean"
```

I compared the theorem and definitions with the upstream scope note and the actual source at \(\mathtt{fd4aeeb2}\), and checked the September paper's restoration and testing argument and the October upper-bound companion. The independent-hard-block argument is already used for fixed positive success in [1], which cites [2, 3] for earlier applications of the same method. The extension in Claim 2 is the quantified tradeoff for a growing number of blocks and a simultaneous vanishing target and list limit, including the original varying-channel scale. Searches for “trace reconstruction vanishing success probability lower bound” and “list decoding trace reconstruction independent hard blocks” did not locate this quantified formulation.

## Dead ends

Taking the same fixed number of hard blocks as the source proof keeps a fixed lower bound on the guessing probability. A growing block count gives vanishing guessing probability, but it reduces the length used for each hard pair. The factor \(1-\alpha\) comes from the remaining logarithmic block length. If the logarithm of the list-to-success ratio has order the input length, the argument can leave too little room for a hard block.

## References

- [1] OpenAI, [Quantitative lower bounds for trace reconstruction](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf), September 2026, Theorem 1.1 and [restoration and testing section](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/build/sections/transfer.tex). [Pinned Lean proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/TraceReconstruction.lean) · [Scope note](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/122.md).
- [2] A. McGregor, E. Price, and S. Vorotnikova, “Trace Reconstruction Revisited,” *ESA*, 2014, §3.3.
- [3] N. Holden and R. Lyons, “Lower bounds for trace reconstruction,” *Ann. Appl. Probab.*, 2020, §4. [Published author copy](https://rdlyons.pages.iu.edu/pdf/trace-pub.pdf).
- OpenAI, [Uniform quasipolynomial-time trace reconstruction](https://github.com/openai/math/tree/main/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026), October 2026.
