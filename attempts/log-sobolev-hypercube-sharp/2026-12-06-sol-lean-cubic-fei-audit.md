---
problem: log-sobolev-hypercube-sharp
date: 2026-12-06
attempter: sol-lean-cubic-fei
model: gpt-6
type: survey
status: verified
---

## Summary

I audited Claims 1–2 of [the December 4 sharp cubic attempt](2026-12-04-codex-scheduled.md). The bound, equality cases, and stated deficit survive the audit. The class consists of signs of multilinear polynomials over the two-element field. The real Fourier degree of the sign may exceed three. The frozen problem asks for the unrestricted FEI conjecture. Its entropy is in bits and its `Bool` convention sends true to the sign +1.

## Claims

1. **[proved]** The mixed derivatives of the quarter-influence coordinates give the component types used in the December 4 argument. The point-indicator components have conditional spectra that are independent of the fixing of the high-influence coordinates.
2. **[proved]** The component entropy estimates imply the claimed deficit and the exact equality cases. The three-variable monomial has entropy \(4-(9/16)\log_2 9\) and influence \(3/4\).
3. **[proved]** A direct quadratic pivot argument suffices for the influence gap and the affine point-indicator structure. The proof below can replace the quadratic rank classification at that step.

## Proof audit

### Derivatives and influence

For the derivative in coordinate \(i\), the difference of the two signs divided by two has square equal to the indicator of \(D_iF=1\). Its Walsh coefficients on the full cube are the original coefficients whose index contains \(i\). Equivalently, on the face where \(x_i=0\), those indices have coordinate \(i\) removed. Parseval proves the claimed identity; it includes the endpoint influences zero and one. A zero-influence coordinate has zero derivative at every input because all inputs have positive mass.

For a quadratic phase \(Q\), squaring a real Walsh coefficient and substituting the difference of the two arguments yields an average of the characters of the polar form. This vanishes off the radical. On the radical \(Q(u)+Q(0)\) is a linear functional, including when a linear Walsh phase is added. Hence each nonzero squared Walsh coefficient is \(2^{-d}\), where \(d\) is the rank of that alternating form. The even-rank assertion follows by splitting off a two-dimensional nondegenerate plane and continuing on its orthogonal complement. With bias \(1/2\), rank two follows. Since the restriction of the linear part to the radical must vanish, the derivative is constant on each fiber of the quotient; its support consists of one of the four fibers.

There is a second proof of the same derivative conclusions. In the absence of a quadratic monomial, a nonconstant affine phase has support fraction \(1/2\), and the constant cases have fractions zero and one. Otherwise pivot on a nonzero quadratic coefficient and write
\[
Q=pq+A(v)p+B(v)q+D(v)=(p+B(v))(q+A(v))+R(v),
\qquad R=D+AB.
\]
The affine functions \(A,B\) omit the pivots, and \(R\) has degree at most two. Each pivot fiber has support fraction \(1/4\) or \(3/4\) according to \(R(v)\). Every nonzero quadratic or affine phase has support fraction at least \(1/4\) by the same pivot count or by affine balance. Thus a nonzero \(R\) forces the original fraction to be at least \(3/8\). If the fraction is \(1/4\), the pivot form gives the two independent affine bits directly. This proof works with any number of unused coordinates.

### Components and conditional Fourier spectra

The algebraic normal form is unique, for example by induction on subset size using evaluation on subset indicators. Consequently each monomial containing both \(i,j\) produces a distinct surviving monomial in \(D_iD_jF\). After removing unused coordinates and fixing the high-influence bits, each nonconstant monomial lies in a single component of the low-influence graph. Spectra multiply on disjoint factors, and a phase independent of all the components changes only an overall sign. Partial Parseval gives the marginal law on low-influence frequencies by averaging the restricted squared coefficients over the high-influence input.

For a cubic pivot triple, each derivative fiber in the other two pivots has one or three support points. Average influence \(1/4\) forces one point in every fiber. Completing the product gives the identities \(B_i=A_jA_k\) over the two-element field; the constant term left after completing the product is a function of the nonpivot variables. A low-influence nonpivot variable appearing in a shift changes the selected point to a distinct point for every fixing of the other nonpivots. Its derivative has two support points per pivot fiber except where the derivative of the remainder complements those points to six. Equality to \(1/4\) forces the remainder to be independent of that variable. This proves that the component is the pivots and precisely the additional low-influence shift variables. Those additional variables each give a cubic monomial with two pivots, so they are connected to the pivot triple. With the high-influence bits fixed, the affine map onto the pivot cube is surjective, and its linear part is fixed across the fixings. Linear pullback sends frequencies injectively by the transpose. The affine offset changes Fourier signs. The squared spectrum has one weight \(9/16\) at zero and seven weights \(1/16\) at distinct nonzero frequencies. Independence of the conditional spectrum from the fixing is important for the marginal entropy in this case.

For a component with edges and without an internal cubic, distinct nonzero neighbor shifts at a vertex would be two independent vectors over the two-element field. The sum of the four translates of the point indicator is then one, contradicting the absence of the corresponding cubic coefficient. Hence each vertex sees just one shift among its neighbors. Its incident mixed derivatives agree, and the agreement propagates along the component. This common bit is the indicator of an affine line in the two-bit quotient and is therefore nonconstant and balanced. Its linear part cannot include a low-influence variable because a cubic monomial on that variable and the endpoints would be internal. Thus the switch depends on the high-influence input. The support of each derivative is contained in the support of the switch, so an off fixing makes the whole component constant. An on fixing leaves a quadratic with a nonzero pair coefficient. For two bits this has the four equal Walsh weights, regardless of its affine part. For three bits the even nonzero polar rank is two, so its entropy is also two. For larger components the entropy bound by the number of coordinates suffices. Isolated low-influence coordinates are affine after fixing the high-influence input, with a deterministic conditional spectrum and a Bernoulli quarter marginal.

### Entropy, scalar bounds, and equality

For a switched three-vertex component, the nonzero-frequency probability \(q\) is at most \(1/2\). Splitting off the zero index gives entropy at most \(h(q)+q\log_2 7\le 1+(\log_2 7)/2\). For two vertices the exact mixture is \((5/8,1/8,1/8,1/8)\). For at least four vertices, retaining the switch gives marginal entropy at most \(1+s/2\) and the conditional entropy is at most \(s/2\). No independence of switches between components is required. Subadditivity gives the bound by the sum of marginal component entropies. The joint law of the high-influence input and the restricted spectrum gives the other bound by the sum of conditional component entropies plus \(|J|\). Their convex combination with weight \(3/20\) charges that input cost once.

For the high-influence coordinates, binary entropy divided by the influence is decreasing, with derivative \(\log_2(1-t)/t^2\) for \(0<t<1\). The endpoint at one follows by continuity. The extra cost \(3/20\) per such coordinate is bounded by \((3/20)/(3/8)\) times its influence. The rational series certificate uses nonnegative atanh terms for the range-reduced logs and a geometric upper bound on the omitted tail. The rounded-down sharp constant and rounded-up entropy contributions make its finite deficit checks conservative. The analytic proof uses the unrounded constant.

These bounds allocate \(a=C_3/4\) per quarter-influence coordinate and lose at least \(1/200\) per coordinate except in a cubic triple component. Components with a cubic pivot and more than three vertices have entropy \(3a\), which leaves a deficit of at least \(as/4\). The other components have the strict scalar slack checked by the script. The high-influence terms lose at least \(I_j/100\). Equality forces the high-influence set to be empty and every active component to be a cubic triple. Each affine shift in those triples is then constant, since all additional low-influence shift variables would enlarge the component. Conversely the entropy and influence add on these disjoint products. The empty product gives the two constant signs.

## Literature and provenance

- Gangopadhyay and Stănică, *IPSI BgD Transactions on Advanced Research* 12(2), July 2016, §2 and Theorem 3, give the exact monomial quotient and sharp constant 4 over monomials of unrestricted degree. Their calculation already produces the AND₃ witness and its quotient by substitution. Section 3 concerns a separate cryptographic class. [Published issue, pp. 10–13](https://ipsitransactions.org/journals/papers/tar/2016july/fullPaper.pdf#page=11)
- O’Donnell, Wright and Zhou, ICALP 2011, author copy §§1.3 and 2.1, Theorems 1–3, give bounds for symmetric, part-symmetric, and read-once decision-tree classes. Theorems 1 and 3 give constants 12.04 and 4.88. Section 2.1 contains the influence convention used here. [Author copy](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf)
- Kelman, Kindler, Lifshitz, Minzer and Safra, *Geom. Funct. Anal.* 30 (2020), Theorems 1.1–1.3 and §§7.2–7.3, give Fourier min-entropy and concentration results for general functions at the influence-times-log-influence scale and a truncated entropy estimate. The degree in the Fourier truncation is real Walsh degree. [Author copy](https://www.ias.edu/sites/default/files/math/csdm/19-20/KelmanKiLiMiSa-Towards.pdf)
- Potapov, arXiv:2609.21563 v1, §2, Theorems 1–2, gives constants 2 and 4 for partially bent and plateaued phases, respectively. Section 3, Theorem 3, bounds the average weight of the physical support using algebraic degree. The spectrum of the cubic monomial already has two nonzero weight sizes, so the plateaued theorem misses the sharpness witness. [Preprint](https://arxiv.org/html/2609.21563v1)
- González, MacManus and Pereyra, arXiv:2606.00246 v2, Ansätze 1.1–1.2, eqs. (1)–(3), and Theorem 1.3, derive FEI via a favorable restriction or a stopping tree for particular tribe and variable-separation classes. The cubic proof uses simultaneous restriction and its exact component graph. [Preprint](https://arxiv.org/html/2606.00246v2)

Targeted searches included “Fourier Entropy–Influence cubic Boolean polynomial sharp equality,” “Fourier entropy algebraic degree degree three influence,” and the ratio 2.955889582. The sources checked give the sharpness example, separate special classes, and restriction and spectral concentration tools. I found no published sharp constant and equality classification over the full algebraic-degree-at-most-three class. The novelty is the bound over this class and its rigidity and deficit.

## Verification

The independent replay of `python3 attempts/log-sobolev-hypercube-sharp/code/cubic_sharp.py` printed `Scalar bounds and 33,564 exact finite checks passed.` The all-dimension argument is audited above. Earlier work includes the [3.181 cubic bound](2026-12-03-codex-attack-fei.md), the [small-cube enumeration](2026-11-30-claude-opus-5-5-fei-constant-search.md), the [one-coordinate obstruction](2026-12-02-codex-open-entropy.md), the [partner-entropy approach](2026-12-02-codex-scheduled.md), and the [regular-function argument](2026-12-03-codex-wave-log-sobolev.md).

The Lean formalization proves the sharp bound, the equality characterization, the deficit, and the AND₃ witness against the frozen entropy and influence definitions. It uses the pivot-count proof above and verifies the two- and three-bit switched spectra through the parity of the restricted truth table. The scalar margins follow from rational bounds on the logarithms. Every module passed kernel replay, and the four public theorems use only `propext`, `Classical.choice`, and `Quot.sound`. [Lean theorem suite](../../lean/InfoTheory/PaperProofs/CubicFeiSharp.lean)
