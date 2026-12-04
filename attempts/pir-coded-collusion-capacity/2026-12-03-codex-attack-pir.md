---
problem: pir-coded-collusion-capacity
date: 2026-12-03
attempter: codex-attack-pir
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

Conditioning on fewer than \(K-1\) servers strengthens the storage-sum converse at finite file counts. The improvement uses conditional subset entropy averaging on the \(K\) reconstructing shares. It applies to arbitrary nonlinear answers and to retrieval of multiple files. The proof also extends to the previously analyzed secure, robust, and Byzantine model.

## Approach

I tried to sharpen the existing finite-file inequalities toward the unrestricted two-file case. The codimension-one storage-sum argument fixes a set of \(K-1\) known shares. Decreasing the size of this set leaves more desired-file entropy after storage is given, at the cost of expanding the number of unconditioned servers outside the privacy comparison. Averaging over all conditioned subsets recovers the correct factor for an arbitrary number of missing shares.

## Claims

1. **[proved]** In the frozen filewise MDS storage model, for each integer \(j\) with \(1\le j\le\min(K,T)\) and \(K+T-j\le N\),
   \[
   C(N,K,T,M)\le\frac{N-K-T+j+KT/(Mj)}{N}.
   \]
   In particular, \(C(8,3,5,4)\le31/64\), whereas the codimension-one bound gives \(19/32\) and the earlier file-conditioned recursion gives \(2560/4601\).
2. **[proved]** If the demand is a \(P\)-element subset of the \(M\) files and any \(T\) queries must hide that subset, the per-file normalization changes the numerator to \(N-K-T+j+(P/M)KT/j\). More generally, use the filewise \(X\)-secure, \(U\)-unresponsive, \(B\)-Byzantine model from [the prior attempt](2026-12-03-codex-wave-pir.md). Put \(J=K+X\), \(n=N-U-2B\), and \(n\ge J\). For \(1\le j\le\min(K,T)\) and \(J+T-j\le n\), the total desired entropy \(PF\) and answer cost \(D_H\) on a fixed responding set \(H\) satisfy
   \[
   \frac{PF-\Delta}{D_H}
   \le
   \frac{n-J-T+j+(P/M)JT/j}{N-U}.
   \]
   Here \(\Delta=0\) for the zero-error problem. In the vanishing-error version under the adversary assumption in that attempt, \(\Delta=h_2(2\varepsilon)+2\varepsilon PF\).

## Details

### Conditional storage and answer entropies

Use the notation of Claim 2, with \(F\) denoting the entropy of one file. The joint database consists of \(M\) independent files. A share refers to the stored symbols of a single file at one server. Every set of \(J\) shares of a file determines that file. The aggregate storage of any \(X\) servers is independent of the database, and each server's sum of share entropies across files is at most \(MF/K\). Let \(Z\) be the user's private seed and write \(h(\cdot\mid\cdot)=H(\cdot\mid\cdot,Z)\). Let \(d_j\) be a per-server bound on the entropy of the truthful answer given \(Z\), such as its fixed log alphabet size, and let \(d(D)=\sum_{j\in D}d_j\).

Fix \(n\) servers \(Q\subseteq H\). From the earlier puncturing argument, the truthful answers on \(Q\) decode the desired tuple exactly in the zero-error case. In the stochastic version, two databases drawn independently given the punctured truthful transcript can be forced to give the same response to the user, by corrupting disjoint \(B\)-subsets of \(H\setminus Q\) in the two worlds. The adversary can simulate this drawing with the full local-query tuple and all storage. Thus the tuples disagree with probability at most \(2\varepsilon\), so the punctured posterior mode has error at most \(2\varepsilon\). Fano's inequality bounds the residual entropy of the desired tuple given \(A_Q,Z\) by \(\Delta\). The same argument uses the entire requested tuple as a single variable of entropy \(PF\).

Choose \(C\subseteq E\subseteq Q\) with \(|C|=J\) and \(|E|=J+T-j\). For any \(D\subseteq C\) of size \(J-j\), put \(T_D=E\setminus D\), of size \(T\). Denote the demand by \(\Theta\), its desired tuple by \(W_\Theta\), and the shares of those files on \(D\) by \(S_{D,\Theta}\). Extra conditioning on the shares of all files makes the answers on \(D\) deterministic, so
\[
h(W_\Theta\mid A_E^{[\Theta]},S_{D,\Theta})
\ge h(W_\Theta\mid A_{T_D}^{[\Theta]},S_{D,[M]}).
\]
Replace \(A_{T_D}^{[\Theta]}\) on the right with the corresponding answers to one fixed demand \(\Theta_0\). This replacement is justified inside the entropy conditioned on the full seed. At a fixed seed the answer mapping on \(T_D\) uses only the corresponding local query tuple, and the seed is independent of all files and stored shares. Averaging over seeds then uses the equality of local query laws under the two demands.

Average this inequality over all \(P\)-element demands. Conditional subset entropy averaging bounds the resulting right-hand side from below by
\[
\frac{P}{M} h(W_{[M]}\mid A_{T_D}^{[\Theta_0]},S_{D,[M]})
\ge \frac{P}{M}\left(\frac{MjF}{K}-d(T_D)\right).
\tag{1}
\]
For the storage term, there are at least \(X\) servers in \(D\), since \(j\le K\). By secrecy the first \(X\) shares give no information about the database. The other \(|D|-X=K-j\) shares per file give at most \((K-j)MF/K\) bits of information in aggregate. For the answer term use the entropy bound \(d(T_D)\).

For the other direction, fix \(\Theta\). The full \(C\)-shares determine \(W_\Theta\). Conditional subset entropy averaging again gives
\[
\begin{aligned}
\mathbb E_D h(W_\Theta\mid A_E^{[\Theta]},S_{D,\Theta})
 &\le\mathbb E_D h(S_{C,\Theta}\mid A_E^{[\Theta]},S_{D,\Theta})\\
 &\le \frac jJ h(S_{C,\Theta}\mid A_E^{[\Theta]})\\
 &\le \frac jJ\bigl[d(Q\setminus E)+\Delta+H(S_{C,\Theta}\mid W_\Theta)\bigr].
\end{aligned}
\tag{2}
\]
Here \(D\) is uniformly chosen among the subsets of \(C\) of size \(J-j\). For the second line, subtract the average entropy of \(S_{D,\Theta}\) from the joint entropy of \(S_{C,\Theta}\), both with the answers and seed given. This average is at least \((J-j)/J\) of the joint entropy by conditional Han. For the last line, add the desired tuple to the conditioning calculation and use punctured decoding on \(Q\).

The mean of the storage randomness term over demands is at most \((P/M)\sum_m H(S_{C,m}\mid W_m)\le PXF/K\). Indeed, \(S_{C,m}\) determines \(W_m\), so \(H(S_{C,m}\mid W_m)=H(S_{C,m})-F\), and the sum of \(H(S_{C,m})\) is at most \(JMF/K\). Comparing (1) and (2) and multiplying by \(J/j\) therefore gives
\[
PF-\Delta\le d(Q\setminus E)+\frac{P}{M}\frac Jj\,\mathbb E_D d(T_D).
\]
Averaging over \(C\subseteq E\subseteq Q\subseteq H\) of the specified sizes gives mean costs \((n-J-T+j)D_H/(N-U)\) and \(TD_H/(N-U)\), respectively. This proves Claim 2 and, by taking \(X=U=B=0\) and \(P=1\), Claim 1. The integer \(j\) can be optimized by checking where the successive difference \(1-(P/M)JT/[j(j+1)]\) changes sign, subject to the displayed feasibility interval.

At \(N=8,K=3,T=5,M=4\) choose \(j=2\). The new bound is \((8-3-5+2+15/8)/8=31/64\). For the earlier recursion the product maximum is \(6\), so its parameters are \(\beta=6/5\) and \(a=9/40\), giving \([1+(5/8)\sum_{i=0}^2(9/40)^i]^{-1}=2560/4601\).

## Dead ends

The larger-subset converse still does not close the central \((N,K,T,M)=(4,2,2,2)\) gap. The only choices \(j=1,2\) both give \(3/4\), while the storage-conditioned finite-file bound gives \(8/13\) and \(3/5\) is achievable. The linear converse in Sun–Tao–Xu–Zhang uses intersections of coefficient subspaces. Arbitrary deterministic answer fibers need not be affine subspaces, so that method does not give a replacement for the missing nonlinear inequality.

## Verification

The frozen asymptotic statement already has a kernel-checked proof. Claim 1 sharpens one finite-file inequality used in that proof without changing the storage model or relying on linear answers. Claim 2 uses the stronger adversary observation assumption from the prior attempt for its stochastic puncturing step. I checked the integer example against both prior formulas using exact fractions. The proof compares only the two stated closed-form bounds at that example. I searched for “MDS-TPIR converse conditioning J shares,” “finite-file multi-file PIR arbitrary nonlinear Han capacity,” and checked the cited primary work on multi-file and robust PIR. The original storage comparison and file-conditioned recursion are prior work. The additional storage subset averaging and the resulting optimized finite-file converse are the contributions here.

## References

- Earlier attempts [2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md](2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md), [2026-12-01-claude-audit.md](2026-12-01-claude-audit.md), [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md), and [2026-12-03-codex-wave-pir.md](2026-12-03-codex-wave-pir.md).
- H. Sun and S. A. Jafar, “Private Information Retrieval from MDS Coded Data With Colluding Servers,” IEEE Trans. Inf. Theory 64(2), 2018. [Author copy](https://escholarship.org/uc/item/39b4z1qn).
- R. Sun, R. Tao, J. Xu, and Y. Zhang, “A Disguise-and-Squeeze PIR Scheme for the MDS-TPIR Setting and Beyond,” Section VI-A. [Author version](https://arxiv.org/html/2603.10769v1).
- R. Sun and Y. Zhang, “The Capacity of Private Information Retrieval from Coded Storage Systems with Colluding, Robust and Byzantine Servers,” 2026, including the multi-file results. [Author version](https://arxiv.org/html/2610.37412v1).
- R. Sun and Y. Zhang, “Refinement for Multi-File MDS-TPIR,” ISIT 2026. [Published record](https://doi.org/10.1109/ISIT62367.2026.11654006).
- Z. Jia and S. A. Jafar, “X-Secure T-Private Information Retrieval From MDS Coded Storage With Byzantine and Unresponsive Servers,” IEEE Trans. Inf. Theory 66(12), 2020. [Author copy](https://arxiv.org/abs/1908.10854).
