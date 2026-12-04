---
problem: regenerating-codes-exact-repair
date: 2026-12-03
attempter: codex-attack-regenerating
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For every $n\ge8$, the exact-repair and original-variable Shannon regions for $(n,4,7)$ coincide with the four-corner Cascade region. Exact rational combinations of original-variable Shannon inequalities establish both missing interior facets. This settles the first open $k=4$ instance of the earlier tradeoff conjecture.

## Approach

I first tested the distinction in the frozen statement between actual codes and arbitrary polymatroids. For $d=k$, the natural place to look is $(8,7,7)$, where Tian's conditional-copy converse gives the exact achievable region and leaves open whether the same bounds follow from original-variable Shannon inequalities. The conditional sampled joint law requires extra variables. Shannon monotonicity and submodularity on the original variables do not supply that construction directly. The previous repository attempt's restricted-LP optima also cannot serve as feasible points of the unrestricted Shannon outer region. I then looked for a new original-variable converse for four-node reconstruction, starting with the first missing helper count in the two earlier exact characterizations.

## Claims

1. **[proved]** For every $n\ge8$, the original-variable Shannon region in the frozen statement for $(n,4,7)$ satisfies
   $$150\bar\alpha+313\bar\beta\ge57,\qquad 28\bar\alpha+134\bar\beta\ge15.$$
2. **[proved]** For every $n\ge8$, the exact-repair and Shannon regions for $(n,4,7)$ both equal
   $$\left\{(a,b):4a\ge1,\ 3a+4b\ge1,\ 150a+313b\ge57,\ 28a+134b\ge15,\ 22b\ge1\right\}.$$
   Their four corner points are $(1/4,1/16)$, $(85/339,7/113)$, $(27/104,3/52)$, and $(7/22,1/22)$.

## Details

### 1. Converse

Fix eight nodes of a witnessing polymatroid. Keep the eight storage symbols $W_i$ and, for each $i$, the symbols $S_{j\to i}$ for the repair using the other seven selected nodes. Pull back the set function along these 64 labels. This preserves the polymatroid axioms even if two labels denote the same underlying variable. Four selected storage nodes already have joint rank one. The selected eight storage nodes have joint rank at most one by monotonicity and at least one by reconstruction. All chosen repair messages are determined by those storage nodes, so the rank of the full labelled ground set $V$ is also one.

Average the restricted function over all permutations of the eight nodes, including their induced permutations on the helper messages, to obtain $h$. This preserves all constraints and the two singleton upper bounds. With $\operatorname{cl}(X)$ denoting the result of adjoining outgoing messages of present storage nodes, storage nodes whose full repair input is present, and all of $V$ when four storage nodes are present, we have $h(X)=h(\operatorname{cl}(X))$. Indeed if adjoining a variable to its determining set costs zero, submodularity and monotonicity give zero cost when adjoining it to any superset of that determining set.

Each certificate in Verification is a nonnegative sum of elemental submodularity inequalities
$$h(X+a)+h(X+b)-h(X+a+b)-h(X)\ge0$$
and monotonicity inequalities $h(Y)-h(X)\ge0$ for $X\subseteq Y$. Apply the closure identity and permutation invariance to collect the coefficients. After dropping the zero coordinate $h(\varnothing)$, the weighted sums are
$$150h(\{W_0\})+313h(\{S_{0\to1}\})-57h(V),\qquad 28h(\{W_0\})+134h(\{S_{0\to1}\})-15h(V).$$
The singleton bounds and $h(V)=1$ prove Claim 1.

For scale, the point $(3/10,49/1000)$ meets the functional cut-set bound, since the four terms sum to $207/200$, and meets every conditional-copy inequality in [the earlier attempt](2026-12-03-codex-wave-regenerating.md). To check the latter, multiply each slack by $1000$ before normalization by the coefficient of the file size. At $q=1,2,3,4$ it is, respectively,
$$396\binom r2-100r+196,\quad592\binom r2-400r+441,\quad
788\binom r2-700r+735,\quad984\binom r2-1000r+1078.$$
The first three are positive and increasing for integers $r\ge1$. The fourth has its minimum at $r=2$, where it is 62. The $28\bar\alpha+134\bar\beta$ inequality excludes the pair because its left-hand side is $7483/500<15$.

The other inequality rules out $(51/200,299/5000)$, since its left-hand side is $284837/5000<57$. This pair meets the cut-set bound with sum $5021/5000$ and the $28\bar\alpha+134\bar\beta$ inequality with left side $37883/2500$. Its conditional-copy slacks, scaled by $5000$ before division by the file-size coefficient, are
$$1296\binom r2-1175r+1196,\quad2492\binom r2-2450r+2691,\quad
3688\binom r2-3725r+4485,\quad4884\binom r2-5000r+6578.$$
Their minima over integers $r\ge1$ are $21,241,723,1462$, respectively, by successive differences.

For the same two pairs, the repair-matrix bounds on normalized file size from Sasidharan et al., Theorem III.4 and Table I, give $1117/1100$ and $15031/15000$. The improvements over the functional upper bounds are $5\theta/11$ in the first case ($\mu=0$) and $\bigl(4(\bar\beta-\theta)-\theta\bigr)/9$ in the second ($\mu=2$), where $\theta=(7-\mu)\bar\beta-\bar\alpha$. Their Theorem V.1 gives minima $703/700$ and $95619/95000$ over the nontrivial split cases $p=2,3,4$, using quotient and remainder of $4$ divided by $p-1$ in equation (49). The unsplit cases $p=0,1$ of equation (46) give $4\bar\alpha$ and $(10\bar\alpha+8\bar\beta)/3$, also above one at both pairs. Thus these published bounds allow both normalized budget pairs at file size one.

### 2. Attainment

The four-node chain rule and the repair dependencies also give
$$1\le \sum_{i=0}^3\min(\bar\alpha,(7-i)\bar\beta).$$
Indeed order four reconstructing nodes. For the $(i+1)$st node, conditioned on the first $i$, at most $7-i$ unknown repair messages suffice. Its conditional rank is also bounded above by its unconditioned rank. Taking the storage terms for all four nodes gives $4\bar\alpha\ge1$. Taking the storage terms for the first three gives $3\bar\alpha+4\bar\beta\ge1$. Taking the bandwidth terms for all four gives $22\bar\beta\ge1$.

These three inequalities and Claim 1 make the polygon in Claim 2. Checking its pairwise intersections gives exactly the four stated vertices, as reproduced in the verification block. Its recession cone is the nonnegative quadrant since the two coordinate bounds force nonnegative recession directions and all other coefficients are positive.

Elyasi and Mohajer's Theorem 1, equation (3), gives the unnormalized storage, per-helper bandwidth, and file size triples $(7,1,22)$, $(27,6,104)$, $(85,21,339)$ and $(256,64,1024)$ at Cascade modes 1 through 4, respectively. It applies to every $n\ge8$. For the frozen model, enumerate the field-vector alphabets of these finite linear codes. Their logarithmic alphabet ratios equal the ratios of symbol counts, giving the four vertices. Take independent concatenations of the four codes over a common field. The fractions of total file symbols assigned to the four modes are dense in the simplex, since each mode can be repeated any nonnegative integer number of times and each file size is a fixed positive integer. The exact-repair definition includes the closure, so it contains the convex hull. Both budgets may be increased independently, giving the whole polygon.

Here the inclusion of the exact-repair closure in the Shannon region uses compactness on a fixed labelled ground set, for any admissible $(n,k,d)$. Use labels for storage and all valid helper triples, with one common label set for all codes in the sequence. Give each finite file the uniform law and divide the entropies by the logarithm of its size. Reconstruction and determinacy ensure that the full entropy is one and all coordinates belong to $[0,1]$. A convergent subsequence preserves every polymatroid inequality, reconstruction equality, repair constraint, and singleton upper bound. This gives the inclusion for the actual model with helper-set-dependent messages.

## Verification

The certificate for $150\bar\alpha+313\bar\beta\ge57$ uses 2,681 submodularity rows and 238 monotonicity rows. The second certificate uses 41 and eight, respectively. The Python verifier checks set inclusion, coefficient positivity, and the exact rational identity. To collect coordinates it uses an orbit representative obtained by permuting within groups of equal storage status and equal in- and out-degrees in the non-forced repair graph. Every candidate is an actual relabeling of the closed set. Isolated vertices have no non-forced edges, so their ordering within a group cannot affect the result. The larger certificate is stored as lossless compressed integer tuples. Its common denominator is 186620768905177404. I also verified it with the existing exhaustive permutation verifier. On December 3, an independent agent checked the helper-set reduction and reproduced both identities using a different graph-refinement representative, then checked all four vertices against the published Cascade formula. Execute the following block from the repository root.

```python
import base64
import json
import sys
import zlib
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb

sys.path.insert(0, "attempts/regenerating-codes-exact-repair/code/n56")
from verify_n56 import ExactShannonVerifier

verifier = ExactShannonVerifier(8, 4)
facets = [(4, 0, 1), (3, 4, 1), (0, 22, 1)]

@cache
def representative(mask):
    closed = verifier.close(mask)
    if closed == verifier.full_mask:
        return closed

    stored = {i for i in range(8) if closed & (1 << i)}
    edges = tuple(
        (i, j) for (i, j), bit in verifier.edge_idx.items()
        if i not in stored and closed & (1 << bit)
    )
    colors = {}
    for i in range(8):
        degree_out = sum(i == source for source, _ in edges)
        degree_in = sum(i == target for _, target in edges)
        color = (i not in stored, degree_out, degree_in)
        colors.setdefault(color, []).append(i)

    ordered_groups = [
        ((tuple(group),) if color[1:] == (0, 0) else tuple(permutations(group)))
        for color, group in sorted(colors.items())
    ]
    forced = sum((1 << i) | verifier.out_mask[i] for i in range(len(stored)))
    candidates = []
    for picked in product(*ordered_groups):
        order = [i for group in picked for i in group]
        position = {i: j for j, i in enumerate(order)}
        remaining = sum(
            1 << verifier.edge_idx[position[i], position[j]] for i, j in edges
        )
        candidates.append(forced | remaining)
    return min(candidates)


verifier.canonical = representative

# F1: compressed integer witness tuples in the same format as F2.
payload = (
    b'c-'
    b'oZx&5ka+vi%L+%iEp}f7{8e{6zyq2ML4(ybZ+76Te|QpQ^{<I*Wad_Fikws4S<`j?WPz{=fg*|LcGMKmXtVAODyC'
    b'{r~oV`hWgk|KI<g|Ly<qzy4QDA@$UAEh+R~N~$6K3-'
    b'*8U|M>5JwcJbSb+nvIDs|+V)?YUJ+fw<v6k`sL{geH4`uC)ib59|+QA@YK4#UJ#Fme0wR!XnssZWa~wBkzlf5U{6'
    b'{c(=r8KK%=mUI=aJUX^oTS}olwU-'
    b'z|$oXGsCKStvwUm}?9G#`d2k~To7@sHC7J3;qwBd@^e@#m%F+U|g{VAh7sa<4Qc8xua5=QJJ)e*1H)v9ZZA&+dYl'
    b'Ahk4mVztY=7x0J?GkFp_NqPfc9AWa7Yr$l8lRryXyM_XZ{kDZHIFjv>*o|=DaF26PWgF8EY-em&5;jayEoslw3?H'
    b'xd6Zb}uZt@^HzYp6-'
    b'YyRNjy;Fk;<yM$)@|SVi8X{iY&Yzr)OwLFoX%+9+)hawPqhO)@@3if4T?$IQL;aKa(Rj!728c$IL7sowjpgEs1Ra'
    b'~&6l=sSxtK6XY^oqA&lB=*|t-$*#Wb+u=T~-ZH4x6O<sr9?u`A39b}WKwOoV~M>Y3gAKiA*zI!Wnx-'
    b'P<5pFP_r@1u{<vVGn$T;cIA>&xU8vK@_-8rRxh$d!)v{~hs?IoFRJtrkqsUv+x^Wu!~7PhMJo>^jz9Uu=Yj&CA(-'
    b'VdqKzvOQXo$+lqd#lzrjec8m$JvlwO+v&F>+JoIOPxhJ0$=<Ftd#hrX-'
    b'9FWDWmEZAw20PpE8<8kMblIEBB7YHJ)@_Zs&;2CA`e@`7_Fqvl^vdFn(vk(3bdePo??r)mn+R)ve<?tE>WzeEbJE'
    b'QT<GxF59CnT<`!JxKCf(#$*xq))js$WQ<r`;#rh=lVzD2ocH6eXOQtX$UM+U6zMW=In1yTEBR$RZc{R0e+w$~y71'
    b'uS)W1z0n==N=NQ%p11?=dA|`U;)0?Fnksj<fwm@4>#fE4uD$vP)7sSG9y_cec2~c3(@^noB6ALphnY?jF{Xn`x<G'
    b'uWp;z*lA>2jloPBiePY(OiO#hXewUM4ol6wHrwy;m|D0A^Ju#Tw#b+=_ArL#3)`Z#(YfSoroz+-'
    b'hu?IhFJ0!H8mR=?m6Eb4%B!$+<8ex-u-'
    b'%$$hty70O~baMu?$<PeNnrsoo~x2^@P_Op4zLG$4;)P8<RJ?qhIzfM^|S!vZgYsUN76rnYuMIWcn_pAB!-'
    b'}!rdKZ9V6SXI82uZy|w9%i!6E|+I2R?-'
    b'|92a+2bagimQxlpNAbd+kj}>Qy+Ak3|p}!pfr1}kA3Y??KYUBFnToYYqp}9MohZftQg_gILaa0Uq@fq&P6Tr{hD1'
    b'BGp^l^vROpLlP%7SfL$?rm!8VNXwF?`i_MF%D`+RL1y^`_5&5Zh=((ujF~dEID{DGN3JKHN&1tLIwmJ+~c3(hStZ'
    b'j*DJNC`4l{pu77pi?vQ(i3u^BxnHd%mC<g=){X)nFj1`Ba{CpI(6-'
    b'`FZp0JP*^}H(8!+pV>ZXo2Sgat}DB4w%wv^3d^2~C&;VVa%}bXtxTEQM-'
    b'B4T=6$M|VDmA|AMR#AeBm~QO)uMFG2>`{!mwX@kzT5Nm{P3O1nhpBg7sxFUpzS^44`Q{d(GZB8K%>t{bMtSI-t-'
    b'n`*qr%Z2z%`VhGJAj#8JNaK=X1(YNan>}GSZ?D#cTy3a#r8gAIhwVk$=*cPXYaIRX%WA@tK(N2cB9Nia=7(DKZZC'
    b'b+5wf`x7+@#~bwm*yoC#GM_m+5j#9O31sMT=ET-I^C+i+^rUw(qFpZ|-'
    b'^NreIA;o532GyvR;wdzoe~lYI#D6zV*9hiUU=r&IS|WY-tRx;Fk}UP&zIDo@z<P9M>Hb9;ws0hxSPojg~%Om$}l-'
    b'X3aK(RAcfk}qv0g=hDkOrZxeGZBT;eQ8tYk~STdvCtfn)UdH8XWso|CSaIO=0=8nYt6hCbJc1@gXw_y!pm8+k7EA'
    b'5t-'
    b'@jo+mMT_4z=l+fKGVKI9jOd%G%O`_f<Su)Ez6fOIbK`!(vg)h`)+$+sx3R6U`2pVnWcBwo9Z%XEQeqH<ggdt^(d<'
    b'wvXDeV)&G-'
    b'5vN#M+T1zJrbQt3<;@4RhgVFNY58FK#Db*2ga18q9i|p71~*|lA9hAO*}gn;yuhCL>K3;XcAcW@kYd?PlQ(Qo;O9'
    b'KqXT}}!=FDiCuVIRM1_y^MCv>jC!W0Y9apDJR>>}KzyKU#t_Q^h@IsE9Pi*THqYzo$tS0airH_#Pc#x3KdSy+V?G'
    b'QT5TWVMPi9_~^kL^0po-HL=`!HOH2#g0BMYm>QggvWlpXNDR$b>^-'
    b'W_t81dZGOyjSS%sCS(5v9c3TTtk?0wBn(T_1l=g;T_L=NLnCoLpNOQ&Z>+QG=GeC7Td(1^v3pQO*%&Jv<4%>}1Jl'
    b'QhyCe6b0Vg?WQ@(I46T(pF?x0n^hZ2^M5g(ItY_|&uL3w!rYz=tcQ*mAzu_i6WKb#}P1W)#e=u&B<WuYWAwuBZ86'
    b'c$<Ywx;NomuPa=pbd%1sEim5_PwgMt&}^*9o5y9Uccx*cV~Y+V8)5Hn{y_6&<G%K$+_RDt9cR)Ll%leuWsyVS`<l'
    b'*)?laRgV&^?}WwQczJ^*IJ?0Ts!xw3hBW#$Vj#gdEeTMV9T|M$4s!4WkTJeO-'
    b'qb_`OA=39j5??Tuo*VKo?vVo&e-S3d{v>SG8Y|j#bxQX=iNeDcs@T9P8S^n=Y5%FpZhr#ZvJ--ksYrUkZ8ab$px>'
    b'kVi2-'
    b'_2?7wwUyvNf24YrczVdz|;VW#)u+Q#aU`%E?1nqJB($53{L}kYKLB&OlN^qLchYIT1P858M8kXZu*FWFLLS6&8D&'
    b'V`>_huzW{Z-'
    b'?H29CJrNXvJY&oN^xalo)#eY$2QkYA7OHCS6QiPbG9u+CtR)MBc>~D(f*@I)lNvk2VVXix7glqkik|G%NH*z$ISl'
    b'P{+NlW#R6d4`E2o<`RQh??L3hh7=&5V?>MxHCv59hWN+8PTmjSX=8IXFF>`D7{hE1a11CS==1fh=sT?E&&GmlRJW'
    b'q6f6m!5rC81i)=XhpP(h-#hW~#T?9(TNX()6xupNH5CrUKVKRaJ9k$9y%jux8rK7c6MI$6tean6=G>E=ev^+X2-'
    b'Y{U>jy%6w6?wYbIhV<nEyIm)DLnsT7q<u)B`X10_0vr~=x<Oy56Qf|qUQ&z{~Kgsff@s`5*7N&ObxLb!8X!~Qnh2'
    b'4jol({HMY2D9TL61I!k?Gwz((&dqniv0II?XTrhf`qtW46kaS5r<bOJSIcYw=NFlTEobIR}ntnhArLD;aRik?nZ!'
    b'WZMktm4qj6XkLef-!=W%i)yOP4!1ms`uDbdMElH7*;T3*n%b|o?_!7E7p7*>+zb`gnW%=q4~HU-HxCg@FndcmBg@'
    b'fHv|}32l!d9}Y$_??uFZ1IpUY@?{zKu<<FCTPGW&eCX%Y89c_%w?vwV<=scNtTZE+P&f@ymavzS=h=Qw7V&XUck#'
    b'NbrISJI{S2_ve}zEq=Xf?=3RQS7Y+Cl>iz?3k1CH>a#=EM+e3?@V)>JDF{hOw$%gcl-'
    b'5rRI1&F%<fDz6uGu$8*IbK#0P?~M$)>FM$Tqnlt)_8KX%j%h-'
    b'qRwvPF@gD_o}|_SiEMIVt;8w?}_6j1~%Z`&bWFLgrp!m8r==+6s+ozi-'
    b'~_!>YT&Wrj*;lF^l3xf8sgV4;$2c_Uc42}>85*Jw^w#p4Ln7_N_2FlgVyzL%ZStRhgm2}|8lW-'
    b't#uv1j%6hAYCOIAQmKT%-9wd=)$L_NK)ggG@-I7}HO<da|ofX;G-'
    b'zQd9ZG++Fi`P#9+1EWRm9s$%h1+0l%(DZGaarrkLEf#3<RIM*&mD-nfZE5VSsqPik>-'
    b'dl^xTJ}C>i0Q~m!6{Kkt=sg1=>kPRj;xa3Ui5Rwu5#JwZ~C&jPPSv5_s5RCY5XzQVD3;epVCxQB8Qdci6>ZVn7d|'
    b'9V0nTky7E`{7Zp#Q(54JeurDRwv;IR`GMO_p+^6oO(P=)+8rV0q>t*_~n-'
    b'!~^rhhHF7u1n$D~HA}<UE*HPwn3qo?wE9yKH*UuJJQsyNN1PF`bh+__gpU$oROj(>E=qTkQ=^4a;dvH{rByJ-'
    b'@u*fy8)S@B}oNJ8BzgYHXM?9m!t?Vf{S9_}#;9ZAkW>=_;%<VMivb(uopU7LRzeRbUZ>8z$VBr*N#plg=ykL3yBI'
    b'EO4E*X8e-;@IP33e06hf+?`9LB0J^JraUgr-_pe7*DQp$@G)bciYJ?AQO5iOGlt5#+uJoMe@8aeX`)TFn)nkVNQ|'
    b'd>!fkp%7L(fH0bY{GyyWD|$~XcOF*8bNVK>)*x0Q3`YTDnKgKo-l^x(c*S_Qy_H{VnXwN38q1aV%qsMbQ0$G+%L-'
    b'a#RuU1#&>?Qe+!%sURAEMaN#5ArEoS6parkSQv&<fh)tRbQ?q@hCTvu#%*gY(Y^f6E)RP@fa^(SSc9O9p)g~@eFq'
    b'R+M6jcQ)bG*v|z^d+eMRam+<poG8c9P*dE)B;T`#l@Vp=2tEg1A?W|Wa2j&gTy884#?0)6U88@qEA8iDEzfcqznK'
    b'#xlPT~xaEjSKj9789}3hP{a$;M}gLS44pd?q{mb*xWqF^oQHn2LYZ^uDuPp5%m{m<M6rm2?F-'
    b'ku)yC)7`Z%7f8!RN`}gDp2B@TxwBQ&*(e`Tik`9|;Jh|`>M+YNaaOS+X={$K`Qy3me8nI*qYgu2LN8}tOhBVx7EP'
    b'<v<cli&9~R5lB_-mp%NK8=<9a(z*~cx9+hMW~ND{|98}jjZ{j+9tl*MrSarej+Cj96}^%v=Fr-'
    b')`=#UOI3*<J?sMUkc~^qG3)*(BYcB)31uPk4143f?JTg24D$oMBP*3x{i1?Mz~*kby0(F#9RrDuTu{bz$*`qMjvf'
    b'?|{uT2eOf5S%E^7hs%qT<gn-Y(q%zOj#Iy+&FeDjW-'
    b';>9#tS^jSWzBJQYPdmkel6fTXu_u`YZm^ijXaqvXk7CDkQ16l69GNZ|}Zkca8i&)_B4jSwrH)4t*!mH#c_p!aK$?'
    b'ca&^V;yxwnZddW>=cmY5nlEp+$If^tbJ;peXQaL#jSEb&Wz0%w`g23RgjHj;MG!Cn6r${g>*0#${SobJo0>2q4}#'
    b'9TT07Q!<_0n#0dW$f;a|I40Z&#wwT0A!Q${>w*1I-'
    b'Wc(3DhRDVkMG@YorHssXho^*Tfz<0#{TbkR?ZR{S{!Cb5kR>ZCa@Pi^(cWJ!SZd({NOjFr!vad_Aw$F0!Oeqr!m='
    b'|oZyR8N%-'
    b'}Z&VPr<}L+K=g<$ts##V%oP2Z~?CDiw*Rge0v89AEx~}R=`$Vr)fL&DS@YH!eM@e`5fGIl?$i0ajwMFPe-'
    b'X#5=WdE#XI#s3(w+#6DsQsGZD9im>52`qj?v=UN{1W>nz$%w5hRm>`3DBp&~kA@LW%}PoRixOR>*pR+A!sNGrcxh'
    b'(Sp6gG7p-7~GKtRNWQc5I)-FZ!6}Bl)fK8-FyiZNAzg>H*?->hnqlrX=WKt^L-'
    b'Jn^0IAj?QYp$bd31606izl)j_G`_hKcB&;nVl0p6~H!UMcwCJqdzJvIm)sF?Y*EnE~c{O0SK!%~$*T)yRLD?Hg(%'
    b'^Yc3vjrv?NRL;X@0r~y=|2mXnQ%O7FBD76eA|iXpf*Tg<CT|-'
    b'ma$cb2kf=|WhKq?FNJIHjN^)T(@;MIFI>ZUJRDSsDR|Q_!ribU`?5Q9jrJr9)<#m17;~|eG}gkdZ=B#K#pM=JMbJ'
    b'THDNNVcKfBU1k$Bi4Pt;y=!dM-n#pdDOKNfGAjl&(;zz93jt#&&~@zJr7v|XzKgsy?(S5oy-'
    b'{Pl!iU*f+>ucFk|)><SHDbnTeqndEHo`MRPcBfuFHQ0R}k-8`ew5lwDFKkY!nMTkDkKF-b%Km{9khf_@-'
    b'=1YRE1TCFvy6p#rS=mR&zf3Nr7}<B`Tb<lyNzsCd}dier$ZT&LzaSkCmF%%i-'
    b'3sR(xVpSfSEKiV%Mnwab^jXQZfk|ixUOZo=d18B_EQJDGJNc$cQ~;+k+X;XUFCT0?d)z*b@t%@k;EvDM?F;7htdH'
    b'E8DPL0;;ao@`Q7oIr(h*wP8{T2UjN53>sdL{cM>I^bVhGs~(y;5}3r^iZ4AAncf#ZW&48LQYIo2px$>|g&pC!jEC'
    b'KN04Wc<)cg%8K=aQcg+<c!AkhEKnhKQw!eY}!A<Sxc&nmxKyaY&m`3+|IY`+3EB`W2s%Kjyq;#%*K$+UGO;stX`g'
    b'_q)tPOqroJCQ-QCk+`@iy?uRad<k_&9ePIOc2pD0Ve0)73~XM*NFST1)#+V<UHxJG%Q$AdO-jK=OOT=orc6gjyQw'
    b'VhNfGjVDRApJ?zGqK+LfsHhW=^@`V0^@lGfZRWi_CAOln#@`R_3Ju@Y)s8sBKm7Pgd?SCc{MLDv$!mAK<@fp5^S3'
    b'8CsOLIoL%G_1CHcvS9>pJ8_naVU{6>;t5H0Ws1{ADJ|j9ADG%!+Elq@FUB{Tk*n+Dvo-`LBY3fRudQEedYtqE-'
    b'8KtBzs%-'
    b'JWR=F#SkTeoViG>M`y$xkH?%X(4ZcYbR0wkx<8LApMZ>TlRHa9M==&N$$wrm<rsqOLamto2h_I3K5KJaHVsZ(vGd'
    b'6k;(R@n3V;=3|Km?UH(-bu*YDB&4R^Fg-m92CU?#S*CFd@-iSH=_8(#Bv+Fx~vVHqmU-'
    b'z2T0*x_MY(^qyt)ebp$aTt0(*bItqK6H7jX$R<n$hgE)<wnCukp9%3$fEKg_57f9Mm*AHt(*muX4uJE#}pMd$%V<'
    b'wF-4db-R-JrnC4r)O_Lf!gNpT`WmMzoAvW3WmEKo(YkgnjL07R$XZ({05X>{RGyV{ziGr=QoD_v@*L&it&;s@)I9'
    b'KYrC;N8t^CZyxA1a+?!tlxt-y2j9@%zwnmY)Ydn!MV#6t@O1&;lZEiyM#-'
    b'hoh(kn?3%>eJreoGN>J_BD_2`}A~NvOyDU@hkoI3GIuTjsk{hdMJJDqXP>dIfx^oUNi74|JE5kQE1e5N#D~i(CKe'
    b'ui>0j0z62qL6MdrN*X<xpfzb=w4f{S5uR9N3H4VX)g8!Kp2xX@23MHhly}JXjLZ1fxqz|DjQ0<&vcl${8ce7<WfO'
    b'dpCPTA_*R9tUrFHte=6(_FjFsP|mMH40d_EN<cltu#i6+mVZWt2+}z!7b`bLRV8rhOzD`o~sJZfNF1PT>#wgQ~eX'
    b'KIH{;IKml^mI@8{I137UyG3G(QUDKEQnBV#&!Uw~?g0RsK$w)|GUH846;D)&`{3uHVWP=}6s+6dwzUX?6FUNS-rD'
    b'Qd_y(!+i7UO#bg}I89%WyPXoeX}^A>Px)~4BsDj*MrknAaVvOmyKT@4Uz?B>A3iN?xgYRrXB5pz7=^L}=daMy8O)'
    b'hbrN-n6$-g))x??)KNpQel12Pmk?xYlL-'
    b'W`Br%~Ke98O)@|)37|w@asy+P1NH6F{4WH6`<4kMNKoqIsu2r9aWLJ2p`6m|rQ38uY2yEZS{IXDFp9tvF*ofp*RW'
    b'T<|kVtR4vT0&qlqITaKgpFge^+?Je7|&sFDesu;#(cr-'
    b'Q=CPFin_uKBK~`2P}wPj9Ar6J>tGi$0`O9k(o!+iezBB(t6QL^Xo=~Q7o91h*9Zj<DJRM+Qn0I*@L$JN5!QHWio)'
    b'hs>HtP#SVP8(P&NMal(NSPGka}%^rZIMwhB=V%ORXU^5*^;)rtB*cs{*INRv4q(a-'
    b'V5+J6x&a|szD;i)lNkdK0Y+8-gI0>_1Tjn`YZ&U-'
    b'V`Vw8yw|m2Gc(<6HdJgHZ%Y)aEKVeaL%@$4D$5TO{YVl5H*oJb)0?lM{?-'
    b'G~DH0!{}Ex`Fy4C}XRY6^i`zFG4zZR75O`+7lirrj5^KW2fNEX@q$pVDQhhJp%GSAnJ-ytqhK8fRgL+jjI&?&kej'
    b'h{<8}g_j9C)*ICNfyV$&w1AL95f&d-'
    b'QVO@efTf;InWgLun*B5_H3NVa#W!_NbqjVgden55x+YgD+pL;>z6hU&oRj7XTO>W>rLzIF+8KPJ;HWjnnQ-'
    b'0(1_1RIy5Zmg0twq&5OTskO-ylr><+OA=J7F0<jU<$rs+DN+MYOzkm%zA^sz)i;z`u69$WG#qyriq2l+|9@M`u=B'
    b'*-mJu{+%<K@DGeqe>q^Im~w?iGUVyrT12xHj=uMIhsK%EL;-'
    b'xQrw^ng(hYSA*SeN3qo3+#bFmdoA;3W*3noQVdoVC?jioanG4XNQ^on<WV-IL(X@M)tWutB-gJ5o-'
    b'C3SMs@v{gSFS2dq)k)XP$P9dz{w`^F@?+(F0Fl3f`4@+u5uuG22&#R$yM^tu4wdCatvZoAsa!<Xtd4T*6DD(3!Z6'
    b'IXhg}I6y)-'
    b'ShON=Oj$GyL<4fbN2#A7{5!BKVeYeSu1Oz*%bUx@)luuYig$g+dPN1Ee>2rXeCuah}A_&K}>uDtTY#%{r;i{NLHo'
    b't=J2F@pt2UZq%VU2@&6HLV3Fu9_sF8xiX2rM~Jq}W<EtTj`BBdO4S<TWw+z@_U$MmqK83orW*I6~AKb`sPf?aNMh'
    b'B!6OYQpJX*U5QL|Gy_j7tqZ6swwXqPLtnszgD+eEEi69a5@9fDBVV+wBy-XQGNT!F<cBNVUmyw~q$EUXy2@5J(XO'
    b'N#SD-;31UT(wGRTe0wb{9V02wqfD-'
    b'3F!X*N3JNf$qX?}=V&Ohr<8*~c)u0p^$Z_M{!rwtBt}u(cx_H%Y^(PRt3QHVUo8Ofk>Oz?q{+M6(vKDS({$jJNs3'
    b'!!5%SLj8?yWBFTc);uuLv_+XfrGcScgav8$q2#tJ)N+7jq?w^wZAr&ER8O&^3YC-HTXN&~dJ3Kch81!Q`WNJZOt@'
    b'nrb72u%R<iOU+I)pVYNFB1o$*K>yy#~ojZW;~K))q{?o_>rZ%^@m6Mp7-'
    b'KQVs7liHt{7MQ#U8yG^?(AKF=T6^GdMf0NbIx9P;EQc-'
    b'n^dZE>wrV@lv=IVKx}~|G41qjjbR{kAXSOIgOZzt(kI9xT+@O6!ZgGtnqkz*U-'
    b'=oo<X2*<LZ3r_rh)JY#oP<r?p`Gbvx~Iqq!eTUvE4$DH=cjlIo(Ba!Xv4<RJYHpKP>-IBJEN(shQ($-'
    b'N{aOL%DH?%#mISfJ8lbLZuS+TAKYB3e$%NtFS1w&8oiPFjOB$kIc@8<_m8s47VDW#$s22vD16cKSG&?qt0vI{Hv_'
    b'cNOy*9C0&^bC1-'
    b'Fk2M&&9iyy+!3`XwBfv~4P2ia;rZ;`miMPX>@Nn=LW3Iqk#%sW1y~7sz@C!)J$_vcDE6+SkJsQA9tz{X<KwgU<h$'
    b'sJ+V%C3RjRYz9gXTTScxhgadU8-=>FIX$uWrG}H+cQf-kZDynDqf4}1=kKg}C9z|U3RuX8YB!dkE##}6Ys%e3JNU'
    b'vhbCKC0HY85zdHWl5xuDtkvy}1-'
    b'siLhXC8BYA=SRTT*UEjj{wRk4r3e9M5{_tPj1pbyW;`gM6Y%)Lt0rI;hBm5B|3}JdMSxwdhy(%(7_4HQ%WxbNvil'
    b'Vl9Q&c!ZZ;W_oOFumb$eLAp{vwl-@@<rQz_7zw@!eSXs6IaYj*d+k)7@6hu`H$mZc*Ej-'
    b'!*>4x)H)PSKSzb6N@lYOo7xY~dr_%(j9V{B=5Gh<wd>QhD}dcWK7S&m6Kd(s3-'
    b'kUF${_f)B}t%Tt|+pCi%%k=+Gug#B`e2SuOEQS2mh?0|rhQn$g6X7E$7znP!PhZhjPP2|59>O{(rDgc_+t~0N7YZ'
    b'FkiK>&7|O<I^;jj3OHSg58bTMa@leCqqhm21!+*dI>1l&*w%zc_Vj6R>M#C%uXkPi$p3BbNo02AGOXECT*31AcBY'
    b'UoXhxp_&{BSU0@RSw$wOBG*;~K_s`{|J?!tHsTSX&O=p1A-'
    b'mfH0s5CcgX^r4<QZcVNuJeSPk51h91ouHFBSDdg&fMW?T(*$gQ_yP8IK@X_;}Os=cXzArKrO3DTK|tl!S6_BpHis'
    b'LcrddEZkd<fZ$ziK1)+NpnFF)uF#%0rA8lcA{Qly-'
    b'L@$F5TQZY9`ku1JlW;io;r<)%dAxaazJ7WoA~CFU>@wc_dqkzRFS?8y6@Bkvwgqso<~P=_xgYTev-'
    b'3b{><B@;L_ro-Z<LfM#C!FA*;ZL(`e-'
    b'*ism%mRq48&87}5?!5d0<lfX1nnb2y9xv)5c4QsA&o5J_Qz{ZRc<0MgWcj0ZS7~pjUFxx)mA!_#8?qd?eRZ&$k_-'
    b'dq53NqK;^z0z@J6@O4@nC2q=8BVYg)&Mpjvsk*63Ky3cQHQ|KD~X&Pt0Z!7nbQ*{s6kwPcHo%&}jZW-'
    b'8OK%b#NrJ9jE)f^-AVhU}hhqfF~)tFm=@DJkb>m@j5NykPIT|aFLw~ot6VrZk_Z>BvIhVmj6GNyTPbLQg;8$Z-'
    b'hjO+v7=ZX4mryd&^jvN>AE;MW@IBjLUTBi_AH(+Y<m`|7SkONCJ6n-'
    b'Yp+jRfMLcggx(ZoVKNc4x~ZeBEdoeb824@;dChDw2CoE)m0MHbh87GOJut};SJ4IDG-'
    b'z~9bI;`T;V>`rS_^)BncE>oc9wqj6#c@U{mZ*8n<FTdM%O!5Cg(PTIP+7e9$VmATkER*x!lr=3VL-'
    b't1d*ciV73pnuU6$-?Gl;FBL-'
    b'Y;KhSd<cY6~2kAB*G7L0D1td>+ed)tD=^$4M#e+yNHNtDQ3TzwPOVmB6nU%i=GhiO1c?fVHzi1HWgV-'
    b'$$oGfz}O_xt*gg)C9%v?cy2aBBj9H|J^Id~@I#nN^wCv)~#2){#FlRhYT(YN6`m0Q7dV&cRjSH|>CiVx6N%ubxxp'
    b'kk5*&#T0H$f~kAb4Aeq>R7C-'
    b'fvrA)!Ks87vNMh>jirzOWThh#L|FDunW{^>P?A70ZcarA9j;a(3i53yR%a`KfU11qc#&1kwqcYWI&UnxC3}VupHw'
    b'c9)(SJW*kgQ?r7P?Z!I?T#ncRW+Da<QS$fd6sW`#D!RSA(A0{@x_6js)9Q`0+I7D6LCuF&(?7q2fN!6|IFh14pQ2'
    b'l)y#?&nKp#QuevX$DbgdgM_E(bC_Vf-oox*HA7-7mvp@G-VCaeSNktb~ikN#yg6N*Yq#|!RNh5M-'
    b'=m*up8G)*ia7fn|k{?l?&k^rX5mpATnMYp=WEj9u%b-gnZBVaA1AQqFsr+!5`!}LA|Sa<w!@EKL+;`Zvnw>h<%3-'
    b'4hB3>!Xuc3204i5w$EhC`Cz1hHi2M)g=6M9lArj8+y9|lOF8U;o^C5aN=YaXDvh+{PPYbkoOuo+g6P|~I-'
    b'yb!9OKZCYPAKX4~FJQq<gXpf$>0+K`n}w#)jR>|LC;KaI;TdVK$!N+3XWwUemi<V$~OcSli0GUBk#Jj^9Hogxia|'
    b'x}JqGXwVLjLkt($$;bymc!hKghG%kM-4)-'
    b'=QM7p3Jr^Mgjes}dnSmu01jSIJtV4Aqy7HvNmm0B~3Q0B$h2?vG#*(fJ*<N6Nq)2a(@zfc=rbSSstwfR<q<}`S`w'
    b'd*$4lMWF6_3v<(gKRMO{Co*z{meJN`bl|DdDLq8y1aVrU^2E?)BxzWO2x9938+}O}CJf@4qJ#=yCS_7X-'
    b'qLE5!0#G7uoa6^6uic1aPl@Egox3aaf%=dh*eupwU-RR1o&XBmJ7wk_u%25%vb?8_6Xj^9p^riFY=1~3g%fs4<4a'
    b'uKVfIZ`74cpB-8y`NUt=e-Y^s{I3q1WPZbcUSz`E@Y-^!E6Wn&0-'
    b'7u#mW!uedgoLj(pQM`19~t@OKB(K2?VNqW?@~FxS8i7Fs;Hvdd{PVROhHg)IHa&6SOd|KUQ0e+aAd$7$enq;uarn'
    b'cq!So^)CCngmY|eB;zv<ijNh=Sjmhbs-D_hE?`C$Z#B4pu)aUbA<C^xFEBLLuD(b<@#$j0C+zWUK*A8Admv!U~0I'
    b'7Cz}^@#-Pdeft;Txthlmm)z$1vpp5L;*g+39xWWs+`4@-'
    b'(PvKdb&3tZX5x|vvj{k3A)THuw8mofs#W@27`g1}7S%~-'
    b'o^$xewkzK7=<^f^N0E^NgQ@(}{z?I(x09J5FXND;fMQ*X=<V(j@EC1FTuJ9s&vZ%nkF#5GY5!EswwP3FZ;|4*z9h'
    b'BYH?!+UW^j0*9=$Ekl=|U@i%`|w(#u2?F5zC^ZsAy?|i}c1RY`<~N2T+G=inFcbq3Zc-'
    b'_5g6(7GE_3c(bGP$msXv%9eFu?a0Hy-MhJoV(9vs5CF|g$JBK(BR}Xl(yMr&t+~Q!k8Ox>#Y6iamH7N-'
    b'^2cOWs_~b)kte+v0=?c|Pk3TVikbu}7#kwh%R+YKg(KHtLa7i|$9xkXi*~b$nT!<E0Ml3Q;!{Bmg`TuHL`Bv9uIz'
    b'1Tbb?0By|7R8d<`KWJ}{TgjCo$}Ss;IdDKNA9&Hn$9F0*5t%CcE>a_>sN`{H8(wlmSn2nvQD@f0}H)GDTf#-'
    b'N3)vZ^}EJYiaKr%Obc0LYKIMkRc4`jf&g&)dg*@W^?>ae<F49$>cto6`T{Kbh^DO?g=pl|q_Xl6IAzQ_}`))m1%M'
    b'bT0oUu?HS+UP#?-'
    b'YaI+B^)3?SrMbczXnLR_JYmSH<RKEJkXXhMj%E15>$Fllctk@&Augwzu$0tLa6Sl5E1fZ}uy_Y&A)Y^=;}E~4_>0'
    b'a9I7Mj!{vz9z7Ii#+Q~IMyUqc#c{GuP_q04ae<V*L7VmBFbDj9dE!8kU4lf7$1!4CP(x{4#a4-'
    b'>(DrW1z{ns&vD@Vo%#WY7pfk_lGy;4Z@sQ*&u^f3dhX(r_=~Amnkjs}VqmxSCv98UKSn-4WfMucLu~QNDwwj{o-'
    b'c&iJx83#3YY(Xw-7Y6u!^w4I0I3-5U3NF%$8c(&(u%pUteOHK!4-(0-'
    b'^MYK;yG4KFbAc|B?x`?JV*(On4RAwc9vvG^yVbf;uCCY%ZCO(=<;mgkX7#&(1z||1qJ;Rl4mlV<$Yqz;0D*~A<jh'
    b'#Grn4AbgcKu@F79%ZQY5uE&?OXWLspv{Cv=dEHkuSoJftmi|wzhqL*pGO7$y4~Xf}+`jWR*ZG{@ChCEB%l`11M7N'
    b'ZEWANlZ6t@5HHA37I+U`;hmiMMXlfqE>1~X0^GL*dNjFQgj@Kp%U!vz|AC78l}!uT0<{)d#6HqRbOKBM+hcu34o`'
    b'N|yWCIPB<&WjG)HrFggr4aCWQGuv3_xD1BHn@OYbmp9HM(4G}H`pLOCp?@|!L@Qp||EmG8b0KSaa&%4d@P7qd3KQ'
    b'~i|&RS&riEI25R^qW~bQw7?Mf99hC1p=539jGtq_s%<_ai8_0gWnTwvmT6&3L)YB+bQmv^m8sET%5gMOyKy(4++d'
    b'!1vwu4n+Y6t{Jb!)VzY{%=&6qN_C?suh!=(NLIOT!lK|3?C~MI0dBU^Ol;EIvm=Tj`v~Rxbn}73|VqPL}9%C+KoB'
    b'rkrCiqR)-'
    b'DXs`@}m_*JkyoP1k#au6P|b+fZxECDlu?yh2L>Zw6lsg3%;o2KRKsMdE+;oHEHU)NyCSlwkSY=4A6s5*>dY$_k`<'
    b'WSUXOqC%neb(RoVFjSfIY4*nvOw&mGD-'
    b'Q#6p)CKKD_X$<c;mO8j9Z%*OUwBp(J7Zdbj2B|FbbE4LW1iF#L$!@Aq~DCv)J@QBrF#vjzqyWa-'
    b'0SXEpg=HSItYv`PQ#U5CfA(dG~~O+Iw|x$;pLJ7`?i~`c5(>(uEN8;PwtY-'
    b'<^(;fbf<LQO~uEvfAce&d297k`(TJwof&@h(fy`JeyIOHyP5$stf}Zt{Qkva{EE)J5tz}3&&=Fd^|qg~TX#BG?o*'
    b'iAI%T1%NF3WCKsCP5b85&qq4d0dw6a&6#-'
    b'!Q}W_~UsrO~uA&3iss1q>3;3W@O|)A9g(9ak1Nt>^_cO)KB}tABDHn-UHWT%%LFFnTYMuz~oc_`-'
    b'4VSKSw4ZZ3>p_{nuETh|rI;+O~;$nd;8-wv(7Pwr)NA4WGFm#0%^ry&D#VW@F$-)zd_URX^h4iAeX+b*HdFXm-CT'
    b'ofV}u{3nc%`U~jj@pL*=2EUyCI2nH$q4YqBEkyVt*hhhlr4D*9~{D-'
    b'?05}(7cv=^v)sxCpwnv(R?R|nS@wRp)^u&c@JR1wWUSLCg8UX9!VW`mW51H-'
    b'*1qo^qaiDhJ`ghD2Yn>d5~vgQw<Oq@Gao?cf!qtj7v3{F|0WQI5@}Y2{vdeSB)_Jw3CW&SjiH)nH#h-'
    b'xeB$`c@vGqz(GMzo!J9ArvM^H9w;+-d+3M<nzNtaihiX-Yhg5n-?-'
    b'TNv@1m^#>_?qE=Vo+Nu^6tfaz)Ft7!=)Lt_mOe;)GhFJCbzq<v_TyahBcwdcBs3(DCW(^eh+w571lW^F>iQScRwo'
    b'f{jmYpKg~EPO7b+>);jb_x<BG)s<<->c&LTE&X73q(GU1NNJQ1uYa&Gp-'
    b';@EYoKrDA&S><2=;%dQ0Y0Fd8{%E)=ZK?4e>kZDgymlnF0sFN&pgHZ?qy4ab})Vq^HNeEUQ?xgu`2(jklUbj&`CG'
    b'WEZir#vO2P;4K(4=UaqO4p=Fs?!4J&djH{CBqQ|fRQ0zo)h3xTdQ7m2ILsrsvZb#{mI><y^Go4S&DviOY@vvrrm5'
    b'_v94^D0!Ep<JZT^BQo1ba+h|v;!OMuaIQ-5<20}|;Qo(iLkaB{Y-WlrMpWalWCV-'
    b'+*KSuw~|^KD6eGclfnWaZXz`bHW;_SI)5e3tGks*#f>VJc$nlP`%r%SiiHdUjnA#8XonAMh%YL!R*dfX9=6b1i4M'
    b'mj12p2hcwP95p}8qNO@q;WfL9HbS`e3vF6M16_V_Efbxq?maIc=nXkZBsudM><P0T04{Xx42q_mHXUngZroPjP+z'
    b'pnb{}$IfUnBv5c2RHy274{E8BOo5#++qZ}9t`4=v?naDJe9)m5E6Jm)T>h{!5KnvrLSxbYw73$AQr)66^?75a{r5'
    b'B<X9LY=ea85od-ifGw0exenC=2=j7YIl6SiJgI`oF1V8@j+FygeTm5husryi##8DVX;U<$Hu<L17O)3k&m4Fw&%U'
    b'hws07N2mP<XmEMVDw?Xk+82wVbb*#Yyw)1eB&;mxeYF_POfex<-NH2)7MWmM{i#9eEs9QG}&>d-TN-yBIw+vT!4L'
    b's$1@fEWOYZN7d{)wEpB=F}30|&qx`fCnG7_Mx5X;Hqzxy{+FK__6p!cISRShmSFXj+;$UnbjRrU=OyOIsAD+3q@U'
    b'7V|(&6}qzRpC90RvU?`je-g&7&Iz=IYykXTA{2R1?OB88Y5(qT-Ogjx{y|9o#Hd)O>>!^MYSHj-'
    b'a0%looo;N8VlO8xr3Q3``O!Oc8-'
    b'SWJz3E*#f1SB+7ub>9K$7EF_`;?9N$ia)fbl^kUX!`MSk6r`)4+T2mVeWW17MGLMzmk#;s84dbQa|A+f|)(;fVo&'
    b'Ljg9{VPQ0ZTts@!8H}-`REnic5hVHeyt(}|r2Wn5%^7EQ#-'
    b'hDE#<2XR(xy6??}y@xO1mowzW7tVpWFfAlHuX~1_<l;A}0RuJv$f%Q#!9V`NxAHsHQ7@@5SLCPGgNyqC!f5q<p6j'
    b'C6k(c)F8lk-'
    b'f8;E1^4|$E<Auu>~4VLnlAlTf!0&jEVDq|{aWiOoAZsjaMF3(M!*h7iLLe*6W}H>;cp~X1`R<w=3Ym|1VzT8H~iG'
    b'M(S36Oci43{XIBJ1N3{ZAz-QRaZ`r!)9bRGLTQ)7@{y%XGcVK*P59_(lt0Ray2BTQh%(&DG8egqOv(-'
    b'SYR_~hsfbQGRnB!IBr=;vI;}G87wZC<n<QS5u_Q|lFDjXUH2(ifTREUquvq*_NSBI3!kn4|wRl;Ag8N)pQjL|trf'
    b'^FVwC+0%gKt;;B0CYb$V*20Q$z$vSTexAY=12qx<GVCWezO=iEigd$(UG^J5<hJIOfHB7RWOIwZFhVUOjFJFaFJk'
    b'|!}GlS<$n^cG5{{WO78Df%*o$zeUURQKoAZ@URfH=ZrlrYAc-=R#LOfRVQ5x5Wl`3AX9Zs7SNu`);-'
    b'dY?(sReh{>}V~39C!g3EWT7>Ob|ZrK-~yB8~QJ|H(UV;*+&ahbkmbkA3o@{-'
    b'%5WP5N47*6%LBY=o(kMf_0+Mcr)tDa_30!ij!fFqLo1)L#dmDQV~zEbC*-'
    b'xQs+>i5Bsk{~OsUW4Qb4pdNgA3>ShKv5By-mXDE4z>vVkLmXK8Np>n|?(PIW0fnA0=?B#hYy-'
    b'@+Sm=nqOE(^Tl(uYMWJFU2<h9F!?N~6<v8=$49^sdN@u;>U<os-'
    b'9PmCUF5D7qg*oG_HZfpKcq6&Gz2V&`Tv;U$cg@z#R=-'
    b'Pj_I+V;Ewg4AwWPUNbB%eEZ3Alzd(eF3AWq~Alckt4dB<Ckl^drh=f}ySl_?u3KIbS=ZUE$rs>%=5K$uQ|W>>tM3'
    b'GfdQ^KlC86ndk{W8K7ep;v}jk`AM5glSO;+tgbkf9$tfzN(;IHJ0kyzZee3H(`q}{;q&hOy#r=5vLX$LzL-'
    b'_=#c_$EQ5JUc>BKbaoEBC@W>)-WxO`?`#Ri!iovy!0AUVL#t3e+oMKB**W17Ec9cdJtHqg!Ed%}B;i8q?-'
    b'7p)^RsopTuk^V*OSiouIw+Hguy8h;M1U2=1T8zM@66uS-ynK;07U5D?CFr;<KWQuN@qv%M{EWk@sfn%Wv%tNTlz6'
    b'O{Io5SzCrr&STDCxrs8pK^5_&xiuo?Dqv#H{lJ13?IG3$aJ6-NMh4Lh9N-'
    b'8h56cgpbhqvs214h``J&8En%NUe!V5Na9{DgZC3b4FMpsQ#55OaacN0af*_ImG#pe35S7njlwDT$&&y<RGmNd(O~'
    b'7@AI2Al1yjbY@a-arVN4nRTcY9?f9t7ly8g;5d;LCkhVW+1B&-'
    b'SO25bwfiP6`?X7bBn;fr`RU|JyGx^`C#GTKS5u(^NJ~j7)ykeH~HPD6+)s!`U!>K>H=_c6cm3AKegKzGE{{hW)p^'
    b'c?yiR^NL9d5fDxq9yh`j4D2HyUqr_H30)oc4=y&J0a^-C(Cc?+D+40-p4}cl#%u-'
    b'7`N*yETPRjyR1|<C~~y>oWgf)5&prK*9&LY{lpHejjo+;RR#^^Yh2}l}s0L!A1~4?7X;>H2Oj1#<Yq@eP$Qpnjh+'
    b'jn#qtmT=!@3fvmJ*GNRek%p(Y}&xKM2K!c+(F?Wk&ty_2zW|#_X%R{YuGiCeVWfzmhF|p<IRT%S;?b_BqGC?ae$U'
    b'vt^tcQ3-'
    b'7fTT^U<`6Dy5c{eEN8)_i#4j4Xu3st4zb<C2x?<c%KfNh)4P`RTtaWy(Exoy;6u|F=pFTjDAYe7a=%IKV32)XzyF'
    b'D+PMEm&aQ@9F*A{58U+^)%8RZ~HSFgw8u0vE`)adclX&_V^-'
    b'RkE)h3!z9S?5BFf$0+rdsv|lSsXg;$C6Lr+b{ApxZ*#}3a2oJo2b3gU={5<x3~4rz1GY7WZVVg-'
    b'e2$YfdBkr@TwfnPhQ9A*8joE1ps$DI!?S{c8rvKnc6U=@D{KfM`u15)JB6GrHq|5KE371K5kY!Ho3KG|6QN&^zvs'
    b'y3<5pcsYRglaRm;q_LN<p+Vwm+WmFO})j#;H)}1~aPo+O23>hRegH&P8dl<|2k|BO$0u*zYXgHEmUd3h)8)|w65-'
    b'y9PEp9Br^sfOuFax018FB{z;5Tg%O-COr+v#IC!rN_k(}SmU-p-DbdHlh0L?c$-'
    b'ddu|%;5TF*3*;KHeGr4fte`XK&F(Xm_~9b5!!O{;ngM^Nfx5``Eu>>tSJ+j$?*X5(J27|Egr&g2w-'
    b'bv(d=s}W@=_(lXF#s)q$}*do+1UqFk*?jsw;HeVExnN1c5}L1`tUqt<tZ_IX}lkL<{=`el6`C+xU84dKyU)Ms*S5'
    b'@9%N?X4|e8`pAgXCbA&qOQ86J&!+I|JC^e*SU>1&%n*Mp>XBcbCy2O=G%OXlyrBYTQVhKUO=1vcOj>!VPM@ToSkO'
    b'WsG0~;0lwa~0Vpg0ll>?8(Ajx#8x=mgbbFwtMoRnf+xV|HjgPaDFLzpA}^7009XVk}N5y~qZDLWy2@O|8rUWA&F4'
    b')Qt&bwrI5phHn<?!{$_PNt@Y?}bC)i%yJyc$Jw#L(-'
    b'XCk=PhXE)xPo0ihOZvJ&4`0nD%s#g$#!%3cIA4EtTwBymxKC%&8R86R!?O1jKcVrWyAy@Ediz)V-'
    b'SXS(p|dBU?~+a8Lz=FpI|&{zQpKcJ*J&(G{5UEPgULrKj4;ioh)Ei#9c6FKO7{LlngIL_V50D2x#DLS%o^(~O_e#'
    b'j^k?zCik20{~n!7x<rt+tal2c4lpIJ`rS?Ax!1VI;nPghQ?FgEvpd$s-'
    b'D;(EKrsx;>~*aN(pd4)XNqGl``4!xk2G1Vg^@=vO6}Zo7gu1Eeu7qI2-'
    b'~UA7mYT2@sqO%N2#7qQNXY@CTfIuPV9Fj5%cUq_F#lbIaD7|`m9#x?Mh-dH-'
    b'O><D#o8;mwe4CR9e0%N5vq{S&xXW|hhiSqD7SHbuxBAUn305}pn(cMRWurZoarA?ceu%u|WL;tK!Xgdus^Z}f^hz'
    b'j2gEDrD|^9XU_$>qX&Z5uh5oE#R=ZFYnNpvra}3*8uI2f!uqgM~iRzM`e6D8a1JPB37H&D^&EE3_Gaz%cn7K6&k<'
    b'+nk9f5pAmU6ub#E-'
    b'86S*wg_`0;|uVQ1HA_CeWQ}Z7!Q(^APOz8<SLKJj0a#jiN0t;azHSczu#yxO~n_S=s7d#Fb}KB(ljUFlwJ0Pq$?%'
    b';qHtU@e@@xHCMw$QMk;8Hq4VZmyAOUZ@|mD^g!e_p?3ot^FhqlyZ^GlQhrh*NJ^Ve@XwDKWRb)$KA^WGgWg-'
    b'!p2!i1xnB98G0n~la6I|3zBSUVk2z3;@bQM-'
    b'+Us8tVBxE{8H_gov_OIcGcBbJ&Qh270zUI;oI>Myob@u_4iQzej&M3Z1?touFrvX}7#OxLxFcGbgp#<ydi1tZ|+u'
    b'5|-M0`@jt>K9#cVL?%idDSKVL2DO#@yHi%0pSc7Q|Hf%5no3X8f#<LQRdw5w-'
    b')zz5e;!kL+d+hsrq)nBOSVhfqA>)i8B`w~uICBWrI5;@5h29qF(!KgVHGvwUWM$xIQ(4o?;2N5ee2$<J5k`1psRh'
    b'04O{yOA(}LYQ|n^ZJh%G@+@;fA*mw<GTE3rrDL96fro3<QJ(Wsv8}i9nj6pK$#}7?L#J>oG9vcSkqk5*)C4Zrs~X'
    b'~FrKE8(9l=dR3JXi`ICt{bT;#$DD1<}Oh%CyZPrVGTf!ly0QhN(<lKz6xl9ynCMdBySN;AayYFU_Mgv*V*J&Vw2*'
    b'Ykl6aN-'
    b'>L4zW+c|Fwd10$e3;n{2ibu2`y%x*6+%+q^{uIK?C%|utWh53Z`zVLL@j{J`+TPB_cz%`tUO^qVqvfkm&QT0USL{'
    b'zXEc0Fl7=()M8jdeK@g>F#t-'
    b'V8yk{yv~d<}l!bAN;^q8~RmrOnPs~VIJMhklZ)hKBcRC8>kd~a8lNN`uOsg@njhMXg5RH^NVnH)%s-FB)n#1b7n-'
    b'E0s^Vuto~}ga}d&TtvS<FYA=&ieW{B#30)02dZM4Pk8%-'
    b'~>jS$e_&r$IHT~NaepZ_;!6iNGVU8v7WPv!fn^9&nGDW#oh2aEfS8oRK5Pnu~+cCs&ucCt!hhK5$*S&E0kbMV|A0'
    b'e7B227133nu>L&&FkD-'
    b'e*CAY_GF?T!`p_m8ki0rbo;4lqgy#VSrN^*OF0ZgT4WU8)fCf?K6OBrM%vo$c#MMGFuXuBPpT|^Y+tolO1y|DdRg'
    b'*6sguG5dJM%7yrHdir$o~+>YJ1EQh|#5qPkhJ;3t`CdNg$w5z80EemPoqCCRRGP9MC(tWPQc#}5}d~jtVEj16#)^'
    b'mj0+=+7$$^1k+e<J*ZpJ&9q!_EP6g!f*Y(+h6Wely%fSf3Ac2H@a1L&tyezI%>m?n_J6)3YfyIomkWUj9PzN@AX4'
    b'>-'
    b'auhfx0OLdY|&UAyGpVNC~KST|?y^>0OdD!$%f?mU|5bT3<0j>>pPb#T>~C;7_3Y!Cih2{+Fbm<a0z*n+opq!#v@&'
    b'%gz8lPj)VXMpF)vU21guKalcK9LGQ&X*=KRJ&&9tYa6V*z_A8Tc4c#qI=dsA-'
    b'Z@j>AFgX4f!(n{blw#bubAVQ@p+22OLEp1b<f#5SfkH&+$O$9RRWk8k1B48443ze&jwL_2w`@U-K_MYx9-'
    b'#oA_ds#;K}~e={5kD(%8}VftWK%8T>BxVf%234Ir!_Y=+}xycxb<qQE9+f&`Bmx6Rxzi0?gNQVw&-'
    b'xF~9QdW27>y+eBJ6%rfr%r>>*5<qyuSTR9Jfjxp*(Fl)pd30RY<0u|@!k<LRmrdXMOv49h*`lJ^49Z=XMcaYL9wt'
    b'@tA~Od%92)(~m9j^1g(2UV?!1^f$S^@d5MSj+w*%b+O}&wIvoM!g?Gm<o=C)nw;zw;$y8-'
    b'm11ch;#N_m#T7*IlD4VKpUIZ746^*(E)oDWUqpkpKe<zNu<6N)EHVokm;d=tR)==2ipwI^KXHxvVNrqC(k+~^BGi'
    b'z=l<IKg0YLB(2FI)mYorQv$u@ugJ~Kf()N__BAN@LF@H3>P3M%$%C`*}5zups;EKH?QGKk_AsZGRRz$vpA<}w(wF'
    b'LjMl;p6GQUEDni-Mw+)O(CF1pDXUMC{=|j6H+z_$3qC0LO2Lsdt+NmeDAMxh5v_cp9n(SPHutTZ+R9*tm2%Ei@kr'
    b'inJA?ZYuKemFoEO{pT{|V~GH+aOIIe@DbUv$=gGx(7}Rt-Xl<~}xVz8|zuZkh-UXm$MDH}yJ{@|M_Wey}L70*%nP'
    b'rJqkujUuoJrX~;Ntm76Tx9e;80LsHPD2#L7E#0Kz?W-'
    b'`^y@ue4z8+juff(12K`L!{!knMUd_QPT5dD5_nmF$Y&**}@E?{F?uhm=rc|FaRc$B65H&GqAKrLV&H$X2iJkh<!f'
    b'V=|{3z?E<l#A>{GEnU$YeG9i%DK5~Sl8pYO3MP%_>$n#7LZ{jY#A?-3vnQ1-'
    b'@oq%VNrNq__01DgJ=lB>23P42%uwW5q`P1!xeRlo#sS|a2D4VWKsX5<sD8LNG{3KbvnLsR#IxlZYKfU6vkoESh6?'
    b'?4=!cCAJPvUDljeY^bx7r0)CNldK$BCMuHQ_Ojj@ZCapWNiH_uM^`M$Uc6bi#X})O7H;@k$ma5$|1BzC}viMxjZK'
    b'GOcp$@Q1ktT&7U9tz5%3LB{s;ZP`oHhI6QxmQSgGv+-ZBloJzh(J+N*ljG&4blG!Jo=F(q~f9)fv&3+5Ur#H-'
    b'DkQL_R3#P>TY(%}@`@ddokZi4!UanG+_=t}9E*!Yvv_ycE!YxZf-'
    b'&QpkKZv*h8zQAamlicDyEX6NarX#FisLk*5KiBo35lov|jJh?_veY1d;HBIjw?0E=lvN1#gq%awCHFldERQYx=X%'
    b'T`JiQE^O-'
    b'E@TA1JnHJM?2J+7@voZeTR@a2)!QbrOQ|>eiW>SCVPgw@(aEas5o5s*^uTBK_piK?yP4zvbWs04jnBa%AVQfT`P|'
    b'NRd_QP+;1SjO?;u!)B|7LiFo@`4aT57wa&t7dj7txSb$9FAC-~*Tm=aIh&Iq>)ap+jYLl}b$Eb>(>-'
    b'MSFsZjsbfZIZ#ne0w9neT=(&YU)MZQtdnlNETXIKpLyt568uIEFty2Pi3eKJ!b6cc^c`dFmS}fPO?GwCCO&;3&8~'
    b'==p{Pu7h5GLzc4{GS@i!j~e%@#rM@L3^G;vFsDN7ljX;r!9NdP`elCcgx{A-'
    b'j8RY)`Ci#j51jmrhj~=@VvuA<fUFRPWth{}H$HQ>nsdgOfx$@ZKB0B}kEhbEfzIk8tXc(C=ey~-'
    b'X41^*g2XX@7>w?+I6NgxDBv7O@|`{|LoOc-S_*bBAa9QDur_a94sF-'
    b'_?7pAHpd+N2Pwr^XH0Lyb5VPm$sdy<5%$?%*uN%VTSyE~M9gm2C8TGHzzJ%#nsX82!gy+&%%(cg_p(!)hMQ%Mdo%'
    b'^@=en0T|^yf`tt4W0k6BBKW3U#6OTJ76(te6kU(9=K8g)3USUy;$2QT-x{qWO8-'
    b'LY;{aVlroBJivfwk^oGk+IKyX=R)&9j00R<U9SsCO%Mv-'
    b'z{63Td;twp1O#LNuZ1K3y&qrK&J$hN&J;}te`o=424MM*bHs3xN_P=+Fh2c(M}q7#9=kwKATal0*CTmVM7U?_aZS'
    b'r4dup~Q>2Gcm&zSOQv2O(zN_0W(K>lFxo!tjWRs||+_wSK=wN>juUkE$&&^?CxP-'
    b'K96QtpxaTPuEw8V}TleR2CmqYiXg;J`57?j2lo_+dg2neEWvm7s&R0SETV<PODR$LIxyE-'
    b'>tyN<$*W9w%ylmGi!5KY%yVa26&H)Lpus=aTWD9AA4Yk`OdgF=dcZ3n0(cm7aI7WQNV0d9(3$lzVe!S6`>I2D4jK'
    b')tT*6)%~^I##5L&R|jE57rDl1sWcW{#$)DtMgi4uxtUz@Z+SFM;`R`2dn&Wb94<l_kl9SJsBidj+AqO@0AHE?92)'
    b'ih_VWKBERJP0C9P!lNxIBLG$0P>PC6g++f012qJjx1Lstt(2vfbc5(IovD5IHfG~Y(Wl2oFois09_g|{oaAGmNBJ'
    b'DGEewx2%2vd-'
    b'V1qbtk7z#|d{c@JnC7vazJZK~brLtA!Co}LttSy1^lkKRT(pR#0R;nJZtQzw#qfqUUGfx8iw!SpD4jqsGfr^Y(QX'
    b'6cIT8OT3?e}Ul7lim7#Kou*>4%4F9740jyJ9Sl=G|sqebnT3nPC%?&4-'
    b'?+;z{NjA%bvNRv>7W)@`Cm}N(@MDn2}5%K|^%@OS^)ykh)f$V~*bPtv=L+1oY4!G`NmlH_!#w*)N7_N9vNBvAQB*'
    b'V*^_gz#3Q(TRhoCv*`7w9I`KQ+c7sZ&iN&=%}Jm!y<BWV;I1*-?Np4$Wu?a-'
    b'ID(ieC#LN}8fw=9_&Ib!c1_E?85h}LX9V00NrcJmzi8b3LYvu_h|e0#r=3CF<lR##nUdoGPL+x$Oz9*0RXJgkve>'
    b'zRw7i$d(Uz1N;3ST;=*PB0Y&VXPi$;~#zG|7X@yfWIp83mT5mAN;g9}h`-lG-'
    b'%!5O6y!$2`C_**2)M^<G<Y5?q+z|<uD(&YNf7Nnetf*P1h`fJ&W(h?bbkTD<1>Hi?R6y|-'
    b'&sSFLenYVui2*=^Xbizyb%+%PJnSnWb$}<R_^aR)*^SYU{3Y{0K!hFH<bFk_~T|`Y@!owNrv+x5pS9tfG9c~c0Rk'
    b'(}@UnpRv@%%yEHWeKF12n14efA%WHpjCg5+l-'
    b'lUZ&LwVHd3v7z7HsQWpht*}$^Vq`gDTbGVQrN^*DhPm&U1cAQv=q`oP-'
    b'<E~NMsB+sjY8UbsKm?Elm|N!y|M9I!<7L7<2x6cji|<0tL&wCNsB*gfH}OSyKeo?T*0g<*LGV%K`RC<uJzAY<8N~'
    b'a}@cFDn*X^P(b{D-~>0X(g&dcXjuTP@7!f3#YaJ^)Yw~_%yqS$}d=;J*d9H4n%GJ9#^Gb-+y@*`1-'
    b'uKUo#<4`iZ%&vPEt*RWdNM}8{^#bMYObB1j2DjDjx*bQeob=GV;iJ3BLBr28NmD4YpW6w=oWlyw#D-'
    b'@`a$AS<7%9EmH2V@e8}q7FBtL~V)qWAi2il~1We<Np2t&*%p}c;J7d=uj=o<JA>Fd;<(O)oG<4h3}?+HBFi#Tp@3'
    b'IlfQ3O1D`P@6UXTGY8P&FX4)hQFGAuLr#d^QKCL`Ju%JAVkpX>Cq>ScRsqneM0i2jmeZd%{!gjS>0PAXbv1@*mub'
    b'so8oVvo!&IFbB@q+Sw3ym)W;u0i;i>=30qfd3cTv+_3RJO_-'
    b'7q7#t*ShrrU_vS>S!txJ3#{sxID$;g+<y1UR&{Omy`EZxVXY3#uNUw$oFz_+@pS#95k}k3OWqH<}j=L$+L=Ri#Vr'
    b'Iy~W}30$WV!gVUj;+V~!&mvYSTG^St_d*-'
    b'Kgf}qMOD_sV3g9zyCg+Ho<{5cU7Ik}bOTg+54IeI=LcH6>+}y>t?A@Tu1RP0LWzST$+}R6<zm&8W%c9Uj@b!s3|J'
    b'ddZ&33A*4<lZoY`<keZal6h><H&}6Q28=F`Q;|VGqO@>wddB>05TClTHxuXXikCPOjsA`F>N$s1p$`$uKl@?4m=b'
    b'j<IMQ;$i4o;s(lAT6E3X(>$95nVcuwF7+nms0$Y*tM4m5`Oly-Q^+Rp170@n))FXe6A-?kia>1b$!GU-'
    b'+yttcZ0^2?F^%x#03MHN=h@gE?q#=3!#*(S_8~a*Q@tu)fn%OKRxSZg7N0j=VGxNaoxX=pduicQ_*vL(uMQy_3&C'
    b'}dCC;HaZgUy7qZ7{RS4H9U%Pkj)Dkg=@=va=jCdy1^@9-'
    b'p{4Z$I1l8g3f?cn3TLH#i&9$hoYrfo6Nc#?a}?wX>?IF<(%Hqbc0yZGHCn)T!-'
    b'F9Po9R`PsVA2m(;8Q{>=lnt1?7Rg7Ck{Bk9O&+yFPV@<Lye|iP!9!d5(0Id{z<n-'
    b'V6AjOW!Q4^#t$dB2*fu4>IFI(-maHE>(R>Iypave&A@=TsvujLF$3JF@QD~Fsz-LiWhX=_@7_rP2ps~v}0Z0vtM%'
    b'bW^`{}0ptA*~<)Cj4+GFyk!ze~~-_mLbcK^f2-'
    b'7?UqB1v&o=pbz$kD7sZ^k6r`BjK9Z|)E_cd<8Hh<rcju{@J&fZDATb*+1rER$%v4P>+r<Oph}|a#$1g+j=fJ}(^)'
    b'$D20+ggAP#6yJx8=w7pmLOBB0LK{EL;C`SY=4e(I+pMW)Z5OqMH)9R^2<0W#E26FfX}GH1`F--'
    b'(80qid(Ac)pQcOyn#I2FN6i7if1%PfT3U)JeQ3LZsqK?_|=MwE&>T2uwUoX(4zF^O`>G<@S2ftS$&#)|}DllREj3'
    b'2(+6KA|&O7{3+AW-Sz{vrCOO-'
    b'9X0nU`Lr6MfoA$v;DeZ#_u(}@zo0MM{X`($7L2sg3&+$xQ>wpLtdB0eTm<24FHwer?7%QGB$RQfMd_RPT#`MW@aD'
    b'1ivU|$l@TDJmQ5SVdt$vrk`1JdjU2|hiCC)y#<m$XOH!g~>K-1#mT=n%8?JY#GQ9jM6*JV6Kjrs5b?6B}WM5a~-'
    b'yqgxJmpO&@***5BhO+~g#fD;GocY#rM<)TsfsJ4860DG&pL-T6T`NvRJ5T8pO7VH@C>I)8DXxJlB-'
    b'6Lq37mt0*{zI%WL!Fx{XGKY65~Ok3!8#S>fabIW|)y9ny)ZBVd2+nXLQXIV_eN6Wud`};?TrMlEhWLNc-'
    b'^aDGeulht_{ji%ri3TL5tdxjw)=;2obA*X-'
    b'404`E^Hb^3=u*jecS3K+`5C2AnEKVrPD6Gd1N31{}{D!kB24=$@50}>p{B{{;^yl5ct477Kw#;Hwo3y-'
    b'B{(U5viZ&Q)7g7AG%fKv|%x8VVRhJ~Sk=7}y?bJ2Vh_#j~l>d6yb(+iKbwAJ~;sHDcouRNhj$#2m)W%qGAc$il|4'
    b'_OzuQL1j!gb0(xWZ+fC);=M4vb)XxsGr!qREG#y?=+@ovGS&H_cLD+kGg%jga#K;!$0z+_s9|5oB&ki=`aBd4vU>'
    b'9d$rQj!J6?qQv%AwH2Hy&nnnlxlYl#5!M?_epDGI+hP&_|{SWbRS02i5f?qFEz58=<=u7(ysrN9|gi?(<ei6Izzu'
    b'TLUD}~8!!0;X>U@Z1)W?blm3X2spzUPd*i)Eb7M+C`8o{PRQamoIX&&S#_R$iU2aTg2mGaiN_F!nWx#z3_jR%aTH'
    b'u~XB`bdTb2c^{O|2TppNZ3Jav%#y~<GoreEx<$T(cO6pWEX<-'
    b'&oHpa>OYerJ^L{=WvYkn<c0uEJ@ZmIfEx!g|!0yv%<xPzr+q~TxbRNK;IiTmV1ge%`C4hIQr(LV#yI~BJs0MIOB9'
    b'2J|Y?i`)X@*W~yqTikvNvq2loThT4ozq)Z-'
    b'n4w=D$VLnoBDXBES!M(`9!(4(576<)dDlzK0N3`&wjn6RhGpiBCU3s4Tb6p2LZ|_8v@GS|w>_nw6KD@_4Rt?X;EI'
    b'T@mj2<34+FHe=I@NE=J(z0}+JRpeagzo1{EsN@%K&a?ENnr&3Jo9U;C5<ea7wP3=xN3&Bk$$Fxh;$-7v_$l-'
    b'jyEsslKO>r$SxG-'
    b'?q?%{}o#`qC#DZ4r+~LtsxsMMsE^rg#>hrtI2__@RRLr6I^5SG(k3O3d_o5$eZJJz++azAwFOvxL1&?{{%yBGcX`'
    b'qT04wqMK>l+Dw-Mnr;4*7YWkA5zxW#teDEH}&uN#n!U<$UmWAyuUBy}gV%UHqR^S8Vsvr-'
    b'4>3WTb~c@$PK%JDQVrnidR}y(G9ab=&GJk-W|FB-'
    b'y}pk^Tb=zv>wv`SO?wV>+(^8d_o=`q1cF^M$Ls=$&S_>yHa8e#50+V6n3Znz=!(EACz$O2qV}{;G=2vrqZ_Ca3In'
    b'pzjBoW~w2k&sWJ|Kng?8fChaUa{)tSh*4J0&$`^-'
    b'j@a9n%h1eccIG7cqknx6X0oTYV2$;EdOcOk%BPeUp_nde07TV&PG_V#K4)dG6qY?95`7LeF};JJ$Qidp2Z(|;atC'
    b'vO2LMf?m;s-6nmFEIp%U|#AK_A$3r&-rN|aE;R@vQCbe)N#8P04H9s-lHQ<Za}W9-'
    b'v?IKp|Ms{eXB96F|{N^#ARiATt`vZbACz#JCfl{MV6rNG!C0jl`*goY~lS{s0uk)O~YgSXk|z|xVs7I$H%s{Uw%4'
    b'oglxy#x-N=F-6>^Rzr?SQZyLm8Clw8>KNmO=^7HgG@*)HB3x{-'
    b'$8joe%!7hY36P0%*Q%!)NRm!+y*AvMMmC*`uuR<PLhzJZYqYr6z<R(k#bpdSFp>#2-'
    b'?S@Ft3{{^Ly{`$^g9x?!_44cukoog-ys}$D`?|UqW&}F@+~VJL}Vw5o(wGgZh|e&tg!rAznv~%&<xRJi~M9a*@lG'
    b'_m*J?gFdFD`*%(AQrm<Ym!r?%k4bZJ;Q@Dq-!ui#-'
    b'Aaf3fGxeY1vLjm4jh6ukLRzPup>MBx|}4oBYPXY>j>wa?K(7oYAb+$IYCKD`W=;huVUf(;e^3Qou=%TXxe9OFsBS'
    b'6&w2%J<EtbFJK9B3;2GX|kj|k1k3pBeMQXDio_0gQA76vw=W1t4m*>JEYX>>dJ%=fIF)0Tr06=D3FQ^mR&slA!O9'
    b's5M($L*9Wv;sVIw!XJl379BGwlm?e<g)>MDrRP<m4)}XE~6mF5<ghwD;!{9NFFQbA}-'
    b'#^?+t){b5fZH{mE%tos>N>d&dp=8oHX`=hJ|ez%<rWgo83W!{oGoRE}~b!pr3I~`T4ZiI)CyR_n)20mCYR<^>P%t'
    b'XhmrogaSAHRM2RkTrp2O@%A-W1Otl`e)ILCITxsKB3-'
    b'=yo|OD6aue_~#;@OK^l&*VEyuD7|98sKO8eZ|tXT<fLL$t-)l#p%})@>ZW$jt{lSCKR>^nvMbPlH;|yu1h-'
    b'6g5YTmDOamQGx&Pq7uwR5bQ6}|v`jd9?r!Wwd=*INQRfvy*p-'
    b'~{r(q8g66_z9WcfpN*4ccYZ8MlKVZ#wWQs&q}2pR}yE%E$J&DX376?r)HAt2+D^-'
    b'Y$263iW{<g>q|o=_;}YYCLhy9iQjz_;`-'
    b'&R%~{=Iaaih$Dl!OOE^&q5+b~QKw5`d*|`v$6w%AhT>tcGP9?Omy9s|S?!lndjXyS54eZ~xnwhws<DRa>BtL{ffJ'
    b'kw3MY2Hl3_VD1hBrfV8fR&ztWf&c3rBWkuD!&<s<-'
    b'3cXC)%G25=ty*4r5;{w!Xnsj<GdV&(F>7&5^_=Qn?TP+YAuFM1uaJ>gaJ=j0YHR3|DMN%Lm}C8&QS&_RGezA#5Nq'
    b'~s<`-y{~+s%lhw-'
    b'$Ued97wI(BI{d==Gqkyv}uK5evj=++`tLWoS+ci3e6ds@1zD$Slomn*0uR9{z_C7*!RTzzcj4fM&PC$yBV8C!{x@'
    b'fjYbwUEsW-5a-!*fsJVyK8G|ES;h7)%e(=vocjP&1aV>)D&iHgOG4xnI{+b$1st!-'
    b'Pp0ss@6@dfet#7jOe6S;&^6hd6OC^6z<7qZ2d%ZkazKXr2Jjh4WRHv_UaNxY=96sXoOeMb(Hs7>1GbwJ7Yr|zrle'
    b'#$i^m;#;YBa1zV8Bbp#uHwL{v@k;33F()EhBtv^pWL#Mae*B^{%XwIc9$UA<SoTo+r93|3OIfxp#@VkQ#!$T#Azy'
    b'>GS0n&AOPtZckp`AR}^ysKJ#JyYM0{7tj8Eg0Vk{7}F_sy_q6P;7>-'
    b'tu4&XX8%%hboJ{6dblPK5Q#%CvwPp68FGA5QSE>NUlIxYh00ICUxXAT+=W!KkwZWncFkWE$F4AkzkOobdONY}DXZ'
    b'w~XpO!`=|D$6Uu&LlRiDa<g%qp;0gGBek4Qd<N!ddLnuIeU*?bbpW@z>X+F7_;rx|LFarl#P&fO)atPxHg!WgyZ)'
    b'zuL*xxzv4TJPZ6h;i31E6XXb|wr2~NU3&nikhsqp5p_zJO&=T{;j(KcW0t1EdYH;;ZYrFPrU3rcE9=rJyC(B!1Rv'
    b'9ez+Ey7A!YH|^V19qr{DDk>F`9;B8VA)ofz^%y404l*3g(xMEd{*^$pt}H0um7I!dp)qJ5LpeA_!$cE;pDMvK%5E'
    b'QnZg3Df;yQA>sPg&^TFUb|Ru3{IqL0#mB5D77Ri<DHoh=9_w=t9C`-'
    b'F>sT?KiDY^lY^(?zfy#4^isEtM#eG*{BTCR&`&?xv>9q!89K!1n*5opR-3rn6GJ6w>oP|+n)o0jwVyyiax&*x(-'
    b'eltO=+1~?iXPJabYO5=faTj^sF<%P(PYW8x%~YM^vJm!3TOKD@jR1iYr_CnzY=7SFT{d>>CnZF`L$0Ej2+EW;XTu'
    b'rb#;cX6|wWq)}Ya_o8MR94WK4S#!KePgeb+(J?q7V42DyGXP~f<_L;tdX+P`((N<^XZ0+Zg$p-ng-'
    b'o=9uyvXNY03v_{CT>4Y>jr-bAI-tp&%iV3fu6YEou&54-'
    b'AiE5Fuj)VSZbxm+s|C5+&lYl5VA3q$w{9e6^V2iSMH!p#UmpewJ|WYg8^?8mw|q{r6W<C$L7ggPN|wL}BKZRsdCM'
    b'2ccDX<X0H`AdXF_(&yA*3L55l+v+-_+Z001;t^EJeU9{IG_@<cr!!E0rbfwsksa`a%W97}cf)Q6`8f!-'
    b'*cDO+uOSl6)Wal7Mcf|(1ZFrw9AW>y2OUH482B{g!f%q@od@U1_DjEmPEl10H>D?mpSPa7JXs9n3`ZEuy~GYqC5{'
    b'p?oy>etf=mJ86C>Pc3xZRm<ocN-+u-'
    b'<bnx72PW(^nRYZDzXjV*6oaIC|V&1>esgUO;K3&P|XKL)3Q4210^>d84@`Y;Ldd!F+L$A~%@bv17@dW}1-'
    b'W3E~8ToiKXvTa#I$tSp=GIi9PQha6G7}1HKiSP&795)VC?9>Htvzj|ZOJY|XvhN9#>&-'
    b'Ob3zpBE({s+^h?Cx+WThj92KEZ6h!uw`D=E{}Q5>4(3?ED=8imsGEA2$Is;uw@Dc*qboamG=540dJ=(kQUp(_nCZ'
    b'v1gj&1KAjHqbD&$67@pKtz~mM}<y|CcHhJJhq)pUFF2=g7z>z71xQ=Yn~@l07b1#U6GO-zQ+DC;1r-'
    b'RB3dqeS#M425cZG|H2+ZPnI3n_$WffJL}(VUQ|$v9mg2_|bdTw`aNSJB-'
    b'x>)nXuKoF+%sp;wC=~nJiIi#9w~mPWr$3kDg!5JdYw9x7(rq+0iB5Oi6h8qg751a=)~w>QvkR>Y*g}P_d4(^IALH'
    b'GtA-MjETi3%N=t;|^(BsTKDQ%`j=xF6uGV=2DGJuXhTNasD12AOBv5@ubUxe6M1x%clny64(U;k%lrsRGB=;XXO$'
    b'vd@@Qk1Xbz|!C^)FA41~Xd(qfn-'
    b';<aw6boSVl~MDQ$yDYVRgmJ??yfrN*9&~$GnT=#f3wh+!{bKU6ukp5Wg+s;Bn{R!2;1K}i4>A!CI9tLl!o1u6VBH'
    b'tLnnU>Ct5l;-HZ$lbna~6NACVFWhFcDQSg%~dRe#wl>4#XbTJ-'
    b'g<gYha%!Ly4SFd)uq|{_3`EK>3L@nYY=@6Ht`p9uZTD&?u9k!B<3G@4+E|9aX!d;yM#eivM6uK2;02t%NbXZxD1p'
    b'r^L5*KRIjf9XNMG8nOu^9?%SZy54{6hUs}`9YbDY`fR)D$2imVRV?ODP#F+J$M>t;_E{sdFehfwa46;#0HelBgVG'
    b';UCtw0>C4*lJ{6zO_9*^Hwk=#zE830<sOxwEd_$qasyP>Z_uX4o2mQ7q?@7IHW>@)pwxlJEv_H=xU4vo}|r0E_^e'
    b'6Rbd&dAsR3!F$#;2WFgqF)u5y`5%e(ZOIFxLfyq;RmNBgG<ZtuSl9!xxkEb3`f=Uw3h}P_+)^-'
    b'lI+ey0?3T8nrexSNTWTI5?v9QYNF850tB*)Z{f7vbDWkcmu7k$d3oFn<5o}w&X+{lMS4b^u#|^jznzil;Jz=?Gp7'
    b'g90z<Spp*R&cVUZ*ZaP@?{iQ*(=X1=fvGYlsY`Wf;ANnjG@?P!1vh2B!de3obOhe!{~TltpI2wbEWzYC2{Aa<3J2'
    b'<0L@*<eT=sXbOX>XvRRkvC0~E`Mo`4#UXGRe0ub!3f~FQf7%`ulm6S1}PvdlXpypf5vQrD(3P5m|B>d4wi4w^0Bi'
    b'bkff0ShAy7LlaAo_Ng09C2`pi%0}Ou=ZWE~hG&^*35NgPk-6q*g9dDggimH%eAx`IvS-XOI=6mn#1x>o9E5+vmjh'
    b'8FD(5wgBhAUcplj+F5uXi?g9<ugDr<&_v6(TcSH5qqI;X1Ju%!Dd`^o*X8ixJP14mE40FmoW{D-'
    b'3TKb(b3J&Lx2X4C?dl=H^&{;>i;Ki+v0)gF&gZFjSsP66GN&)R`AaCTW>f$haO<BsYnXXrAmlgC?k23F`9E;5_)J'
    b'IlZ(;!7agT1boX0$IcPoo_w?j`0WtFVpGM{Nd9tW7j@umcOK1VKyznqQWI{MhJw~b;j6}mnO=lIf#Q;#3g82dXrI'
    b'$E5;bOexwE|uz-'
    b'n&4hP6|%V>K(sQhYR;?K88T;mBmh4H@4Yrl&|Oq+VH4^{r3hZtADzpqcfv?HTpMB~+OWp;DJU$dyE4%{qh<@9<GR'
    b'5FWOh^z092#2#4<nk7=bK6<i>LDZs94SGO0Z9ssK)3wvBaq|`(zq9~!^>sBpJT%<<l4;E(Veg;=wR3OE;UX*NqJY'
    b'G#GnG!N#+SXYpt-WmuM0V{drU;vAZ4f=$!T6>^BP!3bryeJG(b~td&06dFis^9j97kiH^)tQmH;7iNw~UEj8YfjI'
    b'j)MS^8tuA8N7Crou`euoKlyh;ak1EpA2<}o7L7#hZ^9|tMDYFg5y1F+A9;_{r6jtDaf&5w*wCapu6~6H>UJiH1K6'
    b'-n<Nud0!hfkycqYvo1`?7U9C~gH6;H$(Zw$d`q?gYqYz9@PpuxBNuYxWGK`2n@1hdpdCY(hh!@-'
    b'JvpA%c>Ch~d$muj|PP|vv&e=Yy{GM3k9?9u%#c$EPGI}J`2SHds+cE)iE<(>R4M2+Rd6%pquSvsOn93fCFTJ!UFm'
    b'+9Qq>&(|u-8%Lu`7<*t&dsre845Muf>;~mzoUm1M4aS97|1}>_=lAG)B&Y!-'
    b'X+oy&GNsy6fqOGyC6!pQ$hG>uP2>!I?Ssm_1fCG`^dX(o_2D=sBGmcz!1LK!45j@mPO&vpSUn5{_Y>+;FAK8W~BQ'
    b'0C-zT8rZ8(qGEj%43Y+8#h!8kT2a3wvv8vjp{MB9E}V%3l|E<4wtINOd2DFmH$df-'
    b'Wmv#Wr$cB8vL_P7CReu1&^m#mqXCr(n$Z{CEwK>mDQ7~G`Lcvn!#T%-R+>zxZP2GxNWSkqgKes6UII-'
    b'vfKEK&?WHHE>D5inb}$6%B0bZTKxrc|dJKd-oFdeKeI1O8X;sn}^Wx#7KepsSStDI!i%ah8$!^0p+n6Tf@uTTBp7'
    b'37q7jn{*-Dl$HKmrY70X+FK!gX?=d9jovda}ESoFOlCWy@l&{-'
    b'%L&L<w&C<yam|XiHU4XB!NVCqbZj^K|zxpFWV4<peC%<_t(ZMRyZqvYmob&pw}^hZo_wz4nL7ga&5h^x`k#4eU?q'
    b'Lr;3FDRF_jK)(`mbJ8B@M6;WDyk-lDD%X@mcLMAw+HQk857D^j%)M`Ct|DP20Rf5BTrRRSd$Wl!vEZvu<DaX$6OJ'
    b'%8Va~#()7nlze3(}k(sYo!MqH3!BS|GSsDd_4Gnrm4v+K2#tMF!D$f{A(eNyhy@=vKN6=tRtkWn$L(LE%wLG^$&n'
    b'eqSZRj`%9|3|(;3Ba55WP>><8<V;!qKcUCUADY~Cz^*DEJB;Vt+mUkK7`YbI!y(EYzfSxW^~X+c)>lZKneDj4O~F'
    b'+g!69yv!GXV;Td?Kx#M&9u)c~>n#y`<#c_~?LQ6zX^@!yny<FOpwayb>x)y*K(>?5q(fiQWPJ;y_prHxrm&-'
    b'?5AGjlo7c?R|(r=OHKswJ2N%Vg~HMvthx`xDjWfmpqB@7qgnR#M7B88(4JA1o5cxD-zSegWj52^UVIjjU&1+%3}K'
    b'FvpM+=N%792{(RoSE@cdwMt8yu~Q0q3{lxwT%;|G{K-'
    b'9eteXlvisac0dJ_VF<wF*@LB~Vvdq|dCsTNi+<I=N?yo%63d7GVLsiE$FxR%rOl5=d_~ihhh8VGuE4<JCnGNuy^E'
    b'z`-'
    b'(8Kf8cuNqPuJEEtbbMgAtWDjUw`jkK%y50<0pA@Ecu<3XT2J}CR%g?YC!AOEaA;~TI8ihGWqlJqzPXHKV@h8Z<<!'
    b'uQXxUE2x3}!d&RB=PNYKY*e5`R1RjDB}&7ld^5Hx1)6x~T*%4vy@27A6>m)@H#hKfo#2pYwvMEw{y;XadVFbE3oN'
    b')3G(ZBq2`u-d0u4&o}b!7#{!s6(gWOM_pS)M+5Y#Q)p@hg_sznsbk}wTL``fL;`xe7<ls^QUb5ud;2C8+x3k-'
    b'?IB`+6k|Zdfb{CWBn(yef~+-S0T`+?$rcLT_bd%C=$kz!CiR-PZkxY>I)51b}q4i<QL7^=&T+Z4$5bwrPqkiR5e~'
    b'Eg3vM58N&7lEQaG;G^hYyPdwT^XQ(QmJw`tyUwWyRN^dvC0+bi}^Cmsnp-&vKFFgy*M3b5>6RB0b7Lbt|W-'
    b'yuA5%RB~;H$~+B0XG+3txEBPWq|~cWN+A4Se_FPZHC1fm|{S9PV9td9p4<nuYf@g6F$y-'
    b'w}Q1Hd6&>JVpaI)t1RVr1PY4cUic#&t$&nyn51)*|f*tGEaD2L2~Jjn$VEGil)E6ANBbm90=K$n@7Uy6>5bYhMxK'
    b'=eD6*jvWwB4zAdo<+i%cRx~+{0RcFlAGu@~bUEAtPuWH6g;4w7;?Jdx0_lYUUFKNx87hUN!)8*@cdcvj*bec~dMY'
    b'S`T)tZW+%t*-'
    b'}hq#J;;$5Wu^2ebQxRc7gg+4Gc`qE{E@QhZX_5+N8EQKe$S4<4S5MkPrgg~AoTBJ;w<7ofXU!RL%W>LiAv@ww>^@'
    b'aUeIKFI)|5bK%xgAY>jw~-'
    b'XT^+&_bHh9MEdROaagjw(PB8@yeZ7TXX{mAiF7m=Nj`^R|ICUiA<d)xW2a_<}5E_!LIq0tR^6_bvXpq-'
    b's+C)mYOApy8SaKN0F(b^+y-pfg!93Z2YiK#eMc}QK13*CYIYStl-XIWIJ-oArM_Nln@FDD-n|!%;yvru5jf!-'
    b'Fbm5@UeYmpQZKrdCVGs|=M;gd}zF=m$NK^u3Vl^KK&LH+EBC4e2(Y&QWAuCU9zrm$oEQ7cQA2N8JXy0?uj&K0ktg'
    b';EC02IK~DQr8|D3TTnp&)#)9cJvM=nTPG+0A@8&*0<Fa*fFbH&>K2?XxO7<Qpjlpm2TRXVpm)K^aI&3(E`AnUsEK'
    b'(kwl4k05vppC;|i06HjM+eLOv?~_FPtS*BPPqL?pMn>pT)p}n(AWF|?r|*slssa`W7(ABA@ers~2m)}#Ii>Q0xlE'
    b'va=>UT9p{PPJu$zx+I8e-}b7X$$CK>?f@w;7aUv@=)Y0$dXup<CR<`FuCuk|IiM{Pl-'
    b'J*c8Q@l%X)UeGME?jw~wd(HNI&<|!ip26HmJdzcm%`vixC&Qxpyv+*7yc17$1GgOEQ96jJt|4#>_&HDhX>vpZOal'
    b'jyq7+`Rw)e3Q*^OIFQUQ1wfRqYtH`-'
    b'=4F2E%QDt+COBQN2J?j)r<;<&>LNRcOqj{VV$D;Hs<??;PHrgtam$la8HC%Zw2zHlQ?R?uR3;t4M2Vy!u8cw?fCy'
    b'S;d~>u%6HZ(mg9fm<45FS&K$4>mZi`7?&4<Ukbmpb43?&E$Vra#6nwT=y@S&cPD^+>W9q1|qFClNEG1WWzwaNrwg'
    b'6b|AlgaWN;HK;S=hhQQe$)NkM284jw=m7qyK9R}Zp2G)_Q=pDQAN%KNyn{cNWlbH_>O#&~F+M!l(WQj*+Un*1M!6'
    b'`JD%4QN_0v3h30Y@w+C*K#H#g+nWE&>2ds~^+RFK_vgIRi{~eg54JsC|>h_zhA8iAE+a)k0mLj0sij1&qH2dLxwV'
    b'{(!Ddv?I~UESXkQyVA~gyHD=)3TqTN+#k<Q_Blg@<|kx|C)5o9ALYpPKi15i!JrE#z;&R~UIm7ne@enxUV2h0<kC'
    b'zJ4grWUvI}qu@UjI>LDvLsoO?){&1Qk-'
    b'u=9^^wUoHURFH<jhD_xh%bL|&4c`HG)vnRLtoGv;wh_l>;UO=wdCk_L8;7$@6^+E8E4)f>Uo%oWcvmzv2z#)iaWh'
    b'uaBUo{EE0Hy@6tSHLsTZbD@20H@IHg^Xc_tbya+A&dlF>P2Ul+qsTMWZ9r3KRq=&Ds*?QU4>N-'
    b'vF1L$b=Q2?V^U89B?)QRCy0@<?g7ZJAp`x{>B~8W*|-'
    b'eZZPxPba+s?)=TXkYZ3S1sA$MY5J*P$sgt<0&F4UKg(mxkEO*rs>>?5q8Cl%iGn$wa~<q)>QV%Tpv(arp^<nETSB'
    b'kz<_2T%MkV>p{EdC)zh%uWx{TztL)W0ipbujCBK!V3H5f;F&x$9gg-EU~!i#s`=>A~F2Atj-Kz7@WU$Sr$Tr|LZL'
    b'net1T<Cd<TKdnzZNb70QW(w<lg7;Mg=co~EJJw?D0nvm3rZtE`~kZ;&+>l3+7&IuXKT15A`Gz<!v-'
    b'8@R!KCnfhl*hxiPOA6TEP?K1REnf7qom)CCNQ0ey@VzF)+`$x4k4?~*qQ46|5_^|h_%!(*kTFKO%_H3*LBRgDwEH'
    b'+tdWR|K<_KW$3RC)W%mdvO5Zh4j*EF8`A-'
    b'%eZWIejuZOOB>F)q5h|7hbu^iV0TtDoeBV9c%uYo(M1|F2%Qk8E<XjGpY56zSN2sKu4@E972X0!s?x~sK060btPd'
    b'JU|1e6Ue>zZ{dOff_vX)TK1a)1$M#4GLU{oHB^MR9R1!|XxrK$(2?~X3YpBV>l8K>~BVKD@U>I%*Pi7r*V%($2v#'
    b'HKLE=B?;y9w7h<3sgCllEuO|CN0}`G%-<3EK(2+BMsa%mQ$d1gcnrCDY1G_-j}wh2G-'
    b'}Cz#1n2<{{(2Bwo`VG*R!oxLq{n4T`=BYLVhgj~BF);mT3r6JB9@e6u<rc<-'
    b'dSbT4ZTUMK*qkg57LUv}#Q`=EBj&6A-~hQZT>j4-'
    b'j8QC2i5lRS12DU<4Kl=@VZ6=nt|g5FfERXuc$vuR|~$x<@Dxi(L9-'
    b'6{>&Wa`CeqFQ$)S8(#g)kcQ*+uf(;zB}T+g(n0?L_A=R0CRpI6h2m^G6ERuXlCX4VcWiShAUmJiVhu0L#A-'
    b'mP4#Ikq2C(hN?*rb0g%YBl#m&vIX%CbaR(?Wh>iKGonba~2!e!Zf52u?h%_D(QvACcLI{H+bQ4bl?_X7M_Vv-Unu'
    b'RbDhL$R*%C3BWCn;7i8o|*;yTpw7y>)A?jLo3>$H??NK0eZ^aF<hOTY>FLKU3Xj8N?9==$|jxlWDv&r5`5x>H1Bj'
    b'p&pe^k3%Qr=82M%PJg)@o#qXdI6oKVxYqB+@e`Ga>v=*c$E6E}_v?%bEVJu@6y)%YD~%ElU}8cxzRc_Ie|tSj?t-'
    b'U&$S2reSD`HyEa@8`jfrI}J0VsP)%`nP@f#5V#_$0ph~5%U5BTV^>gwO82=AD9aWLf;7Q*$hoA>CRz{CaSmYEaNl'
    b'?-AuQ}i7qdzQL-ap}yl!%e#0lkJy?4LH&C6aO;uY%a#95EJE<8uw>2;}Dn=mC?e2Wqv}G<D<C3%X>J#;Pf77Kc)C'
    b'H5kCFpxA(RVdMLp6vr)0%F5vQbhP|F`M_1=`-'
    b'XpM_GV*kJI*C@(F&xo)y(p*bT^k8)3Ty=01FrF2viJGqqcNZbG<FN0-qoxzw9rQpW7k=-Y-'
    b'0{wqnR`P$nUtuhgCqa5@Vdnpk2{BTnATrnQTWB$U>;zPkWvy3~uL$ve%%j-'
    b'oz1>bG+lIp!Kptkzpr>2sUqcviI?(eSi!RN-'
    b'^n|aASXdRo4*lMHf<K=XvjnoE8TFmnwYU#sF&}BpQKw1<><vYSTArzh&2EIHP(+c~_~V+BvZOM-'
    b'B8#WxtT`0onl<UsK<ndDypm0uLOSA=T;<<Eq{fO%}bu=JvqD@GPU<L59YMd70%|K!6-'
    b'C>1I2j0PaLUD0+eGZT);g6nd5kTs!9s)pdoZlMULC%9Dn&hZ!c(S~4^uuEw9Lt0zt6Vt(W^*%ehTY_hp+;xhMMz('
    b'n^j{Dtg_#<?js4RLCxZXzz}H%oAipquMZHbDe)=KH>Fg5INPpP=cUerM&<c9PD^ZEDe!U{U9NGVV-'
    b'Y*!d_dnk$tuQ)aS)86Qzh4zh}zDr?Bqvr^78T>I9}>Pi`~?U0r26tVHr<}Ex88;YMvapWHcEn4wDo_Ri+UU9Aq#3'
    b'RpZU=L*H-'
    b'01>yGg!3T=25y_EWIM=Pv!~e{J)VPnJ`!`!7QaX+0tKW&>iJRh1ScdQ*LFJ)GQ`G?M0&=ID?t_rcE3YV!()emU&m'
    b's!Rxkh(D+cHfog@SYuR89S|n^0fkIu^xf4QIbBr@HMf$5a4(#y<yGs3dIz3DFJa%iFDY-'
    b'o9qoM!1@J;j2kKJJQfsm2r`Mqz%p|Co@>y#(l0hEz>ek84EwEuw>J34Px{+$MqLT3hv)}4#g@YBJZK5+~NTtL=eM'
    b'e;=MrB4`>U%>Q))AojsbwK(92#$`Nmdkv>zFM;FQq5_sa`oZNfQcN;1S!5vlL<R~h*0V=S|a(P?8M~XB!Gm~J&N?'
    b'Xy<3shBRQ#Gwu$f{&2~ns9iyQ9Uz%wOANlxsGPTr)-}$dz-AX8$X<Gp)AS(HPixk=k&9T!pYw{RKkf;3x3q+c{DK'
    b'{syX<gr@x35kw(T<tIpv;KpIyt5;=)}3tFuH+u8exOK7SAUtl`+-I=-'
    b'{v@s#=8ZV*&$L!=RV2#GeBk3NLD!;o8!PUityP4vr8<W(K;uJ^Ylmw;+>5ejhTGC(SZSaCgtle29?L0d<8AP*C1k'
    b'kM|2B6o}#=4d3IBq--L!i4J6>A=EDfK47CO)kbn*lUDUYECxELYup-f+oa>sl3Swz6YWgEN(l_=?E-'
    b'N^qd`@7YWqj$%nJ%s>O~u{E6dTonv<S%GMMyaUkROA-;3o8>cCcr)J<^iunLVO-amN7`wC*lt<!Oxc<k%4A?39Dj'
    b'Su~@9h{H~T>z+Rr~$)g^StWWh4h>CgLGMBYi%*fh0CE<y}tn$&wxWd8SUd0&Fs<s$p9eYiTFeDJIBuKq-'
    b'H*p02|GQ5=Q^Q^hq<5os>dXBXz$82#PzzbV&7X6=}<*Nd`yEbQ~lllyu|zCO);SZ5(F~7(s=qp^K$B{Aby60i$qB'
    b'Gh?|-F(E&Fsp8M}bcD-}XAWT+u;>M6JbX>FM|2nZzQ<aCAq#MnM>Hl^5Crs;RrcO)id+ss&radnG?1+_9-'
    b'&A(Q^Q^kz>AegYCaZ2mq@E_z5{R}nB#~Tps#s77$+EoAH@9027A|7NJ9VHX_PJ{t*&`p?C5)&99JJ6*ay%GrAd71'
    b'w<FnoI|}}NOj0_WlCrCq&ZEVBV;YeU1XOLZBb0mSO3wayhWO+@ux)^#Viys<Ao{{vak;*&oQeuF7RBk=jC6zNdD1'
    b'J1d{#1*{~Oc}Geil}Mc2Ldq_-pEWTxisVU+EiRrRU2KuHDF2-7jHk1AEQ%}eEnx_Ut-'
    b'q0NlYx+s1cQVK4L`M&RFpowy^c;ivPhmr_05h<E*_^G+Z@p-'
    b'v^zB`WbkUCLWrrtwn`bKMng#fEi*>*wdDkm{E7cv98UtNJuzRWrkKOZ>Sprx%g1RqDInywuq&KFG|^^@k|pa=1YK'
    b'_nF3HiZ9QW9PCg%WfRmf4So`NW205icA9;TWzL+$O$Js(7!8|2as8(64-'
    b'rAqVZl3RXYm_1mfZ0PMQaZLsV|R{@7dh`&>%x`y*RG8jq~wt-'
    b'{}Uz~*YpqMrpR#N_9jlyifNl`^_+h!a@Kf<&6r$$TLP{!}jBx5>C9!U(24fycdWQv7$+KP$TMCBn-'
    b'~RZOWS9c~CX(W9UlWwg8O3XvNibi|(SO5?7Q`ks8M(fT%$w&lRzS*sj>NVB4?D0PLhy2jgnId-'
    b'#GI=jGaYn#67M_%`O^bBXP6PB-+@=il$4^d!z164Z%-JDNdLuzJ$tSC?ksBPWbo2+w2X^@sb0RJIQP*FP-'
    b'Q7qhs6t<AtkKyT^czv^+BM~A20TgEY?31f{0f+7oSbVW)IsGO9C+AW?<PZ;&vnMK`fq<kGOs#Fc`2+C_68zd@@=@'
    b'1qB+rBKyX=RPPbg3m9hCv^_T)ygqATgOQXq6)vQYSi@DI%<oI=9#l8S8_ci&@E4YEPlBBIba*<P{*ulBml%(pw))'
    b'F9)$pbFv;jn!?KqPh<u?<na`DQs!Cq7xdRuLZs{-37$A%G0c-'
    b'qQOd~!M(a!1pc$xD;|8$_S!2RYlls(JpTT+myweO1$sp8uH9yITc$PJivp0XiT!tYSOs1u*843wK|fI4YgQ1q&Az'
    b'+2;ZVA>XCSH&TM-'
    b'Z6?^?&%e`s*;iem+W)BAq?Y8hYd7py=4CuI1iW!$KAtpYIJVA<0OX|czAdmE8M3X8V%62Qfja|Cuf1-'
    b'PRlC`&!B!Hs9)&rD_u@gjQWR;%Xm2Yya&H|f=vx1np00<g<<hwM28wb;E+6=0MGb1#Y%iqXpl00Pcv2)!T;4k6Cs'
    b'<i$+}f~jPWNcVgw5*y>5qtyTzRN<n1E^kzgMsy4oJv7Y-P<_E{3u(-'
    b'+azq%*DY#I)C74jVVK_m1b#;@$NSI;ASEcsD)r|v)Ly$jQ{!=X#^$R49lv&Jor!A&4b++yGlo~tE2lThIlyj&{-'
    b'q%_sqYGQQQyj|dV^1%2CBjCZKAeI=h=2om=civ)BENi^%%n)_Jt36#o~1(9E~*Upy>oi(C*gunmIwt%T~*f!%*C)'
    b'C(guH26jdJ_RO~?v_C4Ho`IX_ZJ1Enih`eD%7WbAnI5#r`msiuWcYn^v=X>@n5fu^QRqCualKkj4<0Lhy|GGHEWU'
    b'nxXrVTN{AgytKGtD{3UnVi3_~gAqN2eeV5aICeANVQ(tX@2cZ9(oL;;pppW4`<L;4tRTX>%Sfzun|=C|b<+1@H;n'
    b'zc{VBDN8@xI$U@nZ|G>$hr44uC=5-'
    b'q!O+(A&##8@Sl#iz>M8ra66%#VKtrYz<Ckqq=S<+DD<clZOgbUV<fh9msOet`(5Gf#F8WY?=1CR49M;|BG%u4^!h'
    b'W`wXP9jw$pR(H_wm<EftbO<p$Ws!$wa%od<<og&1<H8$bQkJ0gltsQgn#4J;v&egXla6Wl5Ij9DYEWdD6|CIkM$-'
    b'^p7m-'
    b'&UA6iDoIvq=UBZ53H;*Skng}rCogY?E<L0oJMI?JM~$brKscrcf4jRMUXyVi#y%r^xx&Iw;?I>p+9{eLgG3`NZHf'
    b'}?Z8t^E>zg-oS8j8YQdi=ej<^ExOnySUoe2esMo`Cf9rC!h(R(-FNnv4i3Gg02*lrj)*9j3}`R^-'
    b'rd!fHlhKfIT&F+=`^Q@vo;ZcF_PGXV5k4bXamndL3cZ=Mp&35)TLcfzhTlGol?LolG>~nKe$0FA~GxA(x;GSp|B='
    b'tz{9p-'
    b'iX#2ZYv@PjwlC$Y`<O{5kf6xa98`0snwaDodOBPzI0B%jt{Q`Pp&X5jyGhz>1rlJUeX+Y6!(9S_{^Yum3qsPU2R{'
    b'7GGLc2kwfKz(>t_xhGZZ5b_jm#|bWPK?)!oB2fghq$1^#E^#_FTnE*ofx}*^p(Da3GR$3O$h`Vw<6Lert~BboSM3'
    b'QdsbF6jXi0EyT9h%z$Hg!#u=A29Z!fO0`g02V$-'
    b'7qksQeej)|_6vkb7?g1rVf5{b0SZD*ia07_`p>3_1FRCw%3sK(fyjZZ%6;L}Dyt22V9cZEf60E!mqwpMTc^3)EEr'
    b'M1Q>+;Z^OWxh*R!VkUU+tGR5W%AdN*hAMT4rOXQN%@Wuo%w(qFl0mC)i#|GklpCsiJ^cVMtR_TuPDUEhpV+=Ih`&'
    b'z60K@<_#rgAGi{{1b8!My@2z`nq2<E`(Nbk~;ha38hi;%jt{A;3*d-;97%*do`50aLD-'
    b'&H~*8%F&uI;h{#Mfq<$z8jUP~+^vOHVJ3R#yNmcvbSdKiwyb?*r`0s>1gZJ&)gz3EnOD!c#tnwYQUlEHE^BH{S21'
    b'^T`TW<V@~PhA54P;N@uQGrsc$bY_ePG4^s8xKK&{P+s;l)MDT}U#R4}?0=Z)UFSbQF;$idd&YTs&s~5ZrF((0Wm)'
    b'p7vNPHVRl*Y2Co|leA4C^5H=eojge2vj3VKD<Gl+e|WXDq2V?|MiB1LjNnrjhokDx`BqFBG4AkhpLWw?>TYWSxeG'
    b'eb1p5Zt<4B*jitMah|vFo_dmCh%TL+>nQ1Dujy3^^-'
    b'ann5CT$!nUN|rOnitkOQ_m5Jv?GSfpK+vBd?7J+YqkTQIvq>Sys5ay=0So&8*=6_aK%4Yi0+2~E74Dt|1ad|`(Hu'
    b'&adi-c!*ma~=_;9%7f|-'
    b'Bs##@)9u_;H*jD3!HZ4!{mucPdH^+xK=D2a>wwJ&`q63NFVTZ+r8)unZ3#4dEU)k9CD~pk)fathT?NtPXR{?*@1N'
    b'37TJ!R)H-'
    b'C~QtZ2#Q;J74g?31xuPrpV?&m73&T3fh6j6ZF?B}Kx!kN_oonuxQ&9s!C=j~7f5Tv9<?oD6`%OH8)E9SnNIvH^3`'
    b'6vC4q9@tBYd3dEzE??$+F9<D5aF!R3Pae6C_4$1bt^Q9oYC0YVUiDZJ9V{pM5$z02o}tUAP}>ktO%s*dD%ITBHO='
    b'wOor65sHtf0!Akdes6C77f#l$B-Z)ePw0Q)W-'
    b'OW4*7i{L1*>svkGz3yH5f=3A_f9Z@^w^;*6>ld_0u7s#0f>HJd6@D7+7Hn!IU;{jn9K5uUD;tc`HM3&K_~;b29hL'
    b'1>9<oSJJR5iqs(U>0k{2pTq&VILLWX@u-'
    b'+Nj?Oe~W9M<9Y$&;!I#Po&!VWCkDM}9Lmp8#_2xrBmK3&EZuxWE%Vq;q{KoKW~^dG4~jy*<~mq1j84d$RN&ITgR>'
    b'<^vJedSZxEDP8==-G@>(SBCvhz1>^w_sO@<mJ$4tJRyPmwVgaB{hLH7$V-'
    b'z5lbF3Pg(R_~LYg#PV*4o9iX!6RWvBJ)pq9HlwwnxC5RpNua;ZsiH?_=60z9brBh=y8`b(7EZdo{c91uEIsXE~!+'
    b'HoW8qRz4mP!iQpIElx7dv9o2!26mz9Jwc_f2lX|K5sV5y!TPW7=nIGcy{~m+*f$FYHt`rN(_%W9myDy3*<oo3HVg'
    b'AV=50gT7{@?L#PE8809MqY{4c~&vIWseyQMaiJ-'
    b'k)CkX~A*vq!^?<7XOL~%f)`eb;5p*c!zoV#S6$$;U41lH=L<9%&MR#!qzq;!I)W^QuL*E8=Xrz8K5z-'
    b'**lV$av4>f6^o^u3iMA!=x8DxAo5cXNMy1~U}otCEU&%RMu*gUEdzabjBizOs-UPq*Ean!1kh>?!l1uSZ0+ULJ8g'
    b'gdi}<l{2ZI(k`T)a214Sb$-'
    b'@!j^=yvk|{d4JUAve2bfA|(&BknKqu0OZoPq|Ejsh>)mYz5ysL80L)Q1hH$(Vj4u5>`oEOCuTxpJV?aPM{QxV{k;'
    b'Duv1f9GYkz{E^N8tGxE+<f&~I<6R!EY1dzPasBd>yeg147aD50D7;*^AzX^JDz2pryn0VQWAnFXfDQ^Hya%rf+oq'
    b'QQcnzz9B+l^4(~^j>S|$T;l;%awws*A?JvG95t6@D&WbV=9u+v>+n>xGhr>4jvvO-'
    b'(%BQMQ(v}p=H%V<mc#4*oNaIFvjS^Ra>uT&ukT@cG#`lto0W#DuZ`ik06#HHWzPC&CRa)fXgNgf{Q_}ZRrbQZYss'
    b'lcRp<my;W~*Lz6_I$%6}E^ka9;`B0;}ghb&>@myH(1pbju-!9~jX?G+-'
    b'PF7+7!#_K>UoWI}uEZK=MA<oiImb9~Sjzu$(Qp^K-'
    b'eb!6q*DP85yP>6HQMMTNrX{kLu1dw?c=Oj^rgYe@w15sF|_T$wgAe;CNE3}AdDjGQ$(V|Xr<23UpT?+QkLRe8Sro'
    b'ungUQ_pnMD*m==!@|sX#do`)&;}x%=RuB01EzsVy3%9QCigY-`upBq)ZgAwHaJ>r{<|I^(I<YnGYO1InPG-'
    b'j3BW4YGxwe0C-i2VbzKJb&xrNHP^y+^y|7GI)I3z#iJv+XI6xy5S|u-^pF8-'
    b'9k5d{Q`)wi07u8X(OY+QHDSYZ!jn-BpyRvJ?w#TXjWl)uS|5w(=s#PbB9#biTGo|tH+7&0k?b%u=>+1r@*J6lXjS'
    b'A%65Zv-*OljAOpV?CVUgbEbU4sWMB*bV@2*_+G;C^<6R%7mYQ26zdq(mFO=sRYNUY`Cn7Qj@GJ8-'
    b'Svu`JtTRf92v&AEYNaZwlPo%e-dn;{zdt;D`A&J%0TG`baamyXNh@|-'
    b'>)oPd?DdyQ3&GR&oYmKC8q19cU0$rnBM4g~#rp<&ImmD@}4`l3jQ|I%N$rV9dfrqx%y#3nQE=CeCN1;Zer$yg$mt'
    b'Mv@X^+k;S-wmNkX1Hc7&@YzOyivGs!A3a5FK=-'
    b'5SO9IBIYqtG(WKABeRJz#uO&WZYvHyFe@=v0_>|KT|87OyfxU&q<9L2G;#x(4oT7jLk*khz$CGmx@6K`7xZRsKGA'
    b'u0Wz8%!w#~ZOSmRO>eSNR$WS3~2D2U$@u-j?}4Wq*P&{N;e;AX!V8=PawEKIK-'
    b'!Y}VDcQ?BoZiIP}@=kD^1jtU)%nL1MuT?#+Ni{w$u`D6F253w&os-2yd>o@GWyke$KL_>=X#F*-hw`rM$Rpg-Ks|'
    b'P#LA%*2CwRCZ6Fs(R72{|U$v=Qxs-'
    b'v37qTg6yUEXH@C|TlUbK%JSWemU2$*|mOGK+w6%SDzLoa}aPTUl3nP{naUnYa6`N3sB#(FA|mgA}%P!&U8c>yn^f'
    b'DMVUS=-'
    b'&Aa*#CX|XZ0*yI)K@^w5L7Z+#s9DO9c9lCNEwH0Cj;}jhP9m8=4GskL3l?_H+{OuO@VFu@+#p)1C3$5E2n-'
    b'69g5NjI#)u6m4b^I&cqENvhO&Pj^Bqj`hN>swWWPvj8ruPv$3o9ntk{dz^0RzH!LID=q^iLOf|-)6tpdWH(YVeK-'
    b'w?R|ILof~J-'
    b'q9=IOwFCJnfXwNeMoP++$3*IuCZoQ*=Y>SgT+(n5$noY5~ZXLa8>y;0KC6j%;Z2kKhfeHXzd`ME<yCzy?94`jDu3'
    b'$mnjr0#*czT>cqT5!0_29|J+bi*u<kIkbX9qV^*J2#51#kC-V|o0LR&eu8PrgXW>IWZR6LThcs|ca-hnWRm7M*vS'
    b')ReywyJQh+hX}(WkL$6sEhp98iWn*PvX#6a%m(U|X4^%hTMs{PS+_#k+@gj40rEMTWHRO8nzI+7Ra_I}kU3=Rj#z'
    b'b20r^z$b4A7W_QPV#eJ^3{Q3d{3eLdw8&L6?w)T9D34=UX)_?6EYA&HX3ZzhhCp6|D3zqN>VFx*9&cZ}sXwXk=YN'
    b'YQ>>3M*^!nymYmAl**R6+dzRG|EHCM;kK7=i}#b)6;;Tj@TjOmxwbh-fgf><tO{MF)esow)6u-CJyp-'
    b'`F?8<kfCU*p}~J3CXdN3(TAc?GN~wNl2YV%RYimdpNq@NsZR;ID0JEsi{I;R>IbXpru;L=6rfW+JQkaBxbMk)bKx'
    b'bLmF_r^x6AwXK`O;?6prmHAy!tBJH}HH0V!YB6^teYhhO>pxW7+LM;4Ly+?-Bx?MMV%@Lr^4KOL3*F569Rr}`R-'
    b'^vEqVFcbvpQV~z5oQ)otPz88Y*7L3c&}*_k1{t~nvPSzipRO>V35jw%@*E-_--'
    b'~RrDFZc4t{Xz;`a?=ng%<){?!K({TN*tNr6SP&fHV?$8>gE)P1V<S5)qvK*q(g!d&%^*q{<|2dI$YN?=>2GKpnMf'
    b'x}&g4!iG<&_AZjYx9?_ZjHjMnGp;}(D0;(0|EYnyfp769E(lmK@a2=J{fEiaxV==;ehMh;QNW*MTH=He*Q&j$Rc<'
    b'1hl*7%eg-|}E!oKsmKDkTh9eU56jzJAY2iDK7T7r}=G<mA~7Y7e3g>QH(`qH_{+XTKB18KD&DHR-'
    b'7f2g7AYe^q>fUV(C8+gYjp4bVrj|bAr?BB9SO=wHv7{Qkuy(Q@cAJt8dV*}O<3*LU6Q1UYu?^uTbffm1PLQUTu(y'
    b'T|?^?fO-B9&U#<qdjp(5X{ey>|{ZNAANm?gp_#GCnnPCkpY`<qUT-Ui|*%kDo`3mBNP}$2&DiT^8_IWBWN9L@E2Z'
    b'qE)rnjd%liN%-N!CD69yZIq=|W!7)Q7ifDkHO@V`%S;YQW{<!=RdK5xGHh&!k!jUXKZ~Sr;xRnh&fT-'
    b'S+8b`_p|ssd{iojLix6>cNX5|a*C~<%?n4Bc{;%XRF_V4gec<fZ(FR2=7q8G+KjNXQdpo(zeB3(`4sS7CSwVtf>T'
    b'@io(8LdOg=dBsR07<yt9uj26w#8iLbxcdI~|WVGm<|5&C$$&Vf=?04b^~5=@zcLOSH#FyXKFa=<<aO>{G;V=lPKO'
    b'kwUq-e`;o1oiDG+y2DAy;HF!op4&}PwL2kr666~QBtCeg-e2q9ILJEM(Jt?<@YMb0Ysqf&oU~aXK6qE|-'
    b'wUi}ev;v|kpReEH}i2*q(qu6B==@c#j3duzy^zZ!b|0RXW$`~rF)^*`au#-'
    b'LJN^vkTQvz3rKGvnFoglw)^8^es8ty><MOht=evKo)ihljwq))h&#y@GaJ>cixNM2SWhUmJ0Dy%^whzl)B3Etco!'
    b'LjWepkuGY-pKPz0mu#!eP*g`d2w8Ol(;5VXa4FU9odQ^(;Jm83jsE28h6G@qV>u1KWQ6r>i2P8P#1unUMgFu|5@p'
    b'}1~qMwd|qoG*yrX6ouZf2FoXW~k~ctXo~nFa!69CcXWx%+(Et*W=v{{I4jN25`|HJGJVPkmi}uYITZ#@9ie&;DV='
    b'Of8(OechkEZJ+=ZfT=sNaJ;g}N#{@TcVS&oJ@@yFGz##T73jA&}?KVJzAfspVkturRmE2}Zc8wc&az0Liv)A4PVv'
    b'w-0NxE`Q`F-&4Y>#q0R9;bCSQa+d-'
    b'Fe#0UDeS*9u^5oD5&Tb+|HeE@3k|wlV#op3EeJyZpqcJ4|uj9&!(BSKcuTiSRcWXxDFm{*e2u2$>eaFZvn>4lY()'
    b'd=G#u5K%>{zTz8G~%HWJYBBgJ@;C`}}?FD^X_Bc3w!D!(Jdo?c`6#iflQB>s)3yci7lsqsV%Q9DVvv-'
    b'&{^3%QYUJ7%?P@!!o`dttuHl==!1)V64k4B|ZlIE+h{r+BaZ7#YQ02oiIH0KNW4wODD1$A?AZ_eHG>R6@=WY|rBE'
    b'7^d}jMe1^OAq9OU8zbqmp60k3H1xaK{-a-'
    b'tc&qHZ@Ip(+SIJ*47jHI^K0@N63_+6Lv3e=>6(YGdnE9!uHohpV37p2y;Br%g5QkfPX%XA{<u?{Y8P4hZ-'
    b'aLehvIJOc-bjsC5l?Hr9N7(2ig6`gZhr7L8XGTQ>VMP1&|OeBr43J(6+ssyY$<(_xPaln#o^Wp3{;+qYIxDgk2vf'
    b'7jQP&y@dc!c){odE`Hp0*Lc6MCt~T34z=)eyuHO6H2l~cl7Dv~ih5Y&kBa3v!Es@(0MS8(xnjESr~o8*U?swAujr'
    b'DxQlbeXfw8XIXUa}{jT2oBtT-'
    b'B1(eX`H#P^_NV2FbEOx?^f!Guo~_XE01RUO!{ZS){wA5?|J@b894<c4N0rT;~r25rF=E^SOLIt@XT4bk)2T^s{f6'
    b'RPku*>78$7HM9F`GK|*>H`-&`~^y%s$VIO-'
    b'`kVMB@Q1jIzb?V!)&K*<$zJkBaph%cJlqyfi5KWFCqX$KAKH>zlsW#l;i!?0fi+q$J7pKGTTn(tA}@^(A$9koY;X'
    b'`zU^$^`?M0UoiB+c+QF_Me>=_foItZrcKo6*Uls17pu-Cm+NKUd3bsLzg2uSl4zLZFV+hL;Mm<dR_8AypB8`{IZs'
    b'*<P^}H}}ckdc2sL!3|dgmGhyPXDiXhF8mn^y~1S26-'
    b'YN*I;vc5Ycg<~PZaCey)2@KE6H(#b07Pa>F&aMe<^G^1t4O^T?4R|M^uzdP+A>@dKiie{WSLi^cyJ~NCw0WuW?ow'
    b'iePVdLCEh*Kc^3f)`Y&yF)nP<lvJo~WXB4G`#J$%+oG*HD}&&Ym`k!e>C{Z@X<j*>48XdP2;OyaAZ2&173<=WuFf'
    b'jv$JmxsOJv!`wcVv9MZnX(CjOFoE#$C@EkL)T}TyYvA&uQD#JhfBJFq7C3O2>_|0xu8T?)&6@xRc9Yj(dS{vrv+K'
    b'4>M5hi`9}emusK#vpiX<eYtO`CZ_rqjAP@s=#*`$#Wg1z0`*-S&jcL2{vkj@*~&F$+_MW`nXu_l{2-'
    b'hOeO%uo#g9eoTmOPWJ<n5(V)-8Qh9Imws@O_}zr*znE+bc`-'
    b'8Tg2u5Ja{OD&_so(CU+PL(SYT+T85NYf^LyXYWM9%vl&&|A7FRrfYbWA8bK5IiN~}5i`%(%KE*dd$Zl?*M=8Q|Zj'
    b'XovQC1kepX@IK@$sQFa4+>R)nl4O+c826q`>lSD(kECC%!0@rGd*4rpivI3zv;uLck}fOT?x0Wh(%_^Qx+-'
    b'vD>M(k|C$g2gUR4E_~NHJDBjqISc?OJ4|nVUU%<acqn+}8AXVQY0-'
    b'LC_?0c)O`f6*k;{NzLvuJW8`WNWHB*ImV4Ln8B;{ii<KP|u=)Rvl{U@H<d>}wWi5fi3aDW1!!nI4KWj~<7S(^Z1P'
    b'{#%MQ%`dppWYGth~)UwrAHtHf+h#PD-'
    b'?B~M}WzuQRWeP>ld6}kq8Wu?TW+TPL?jQ4C;@EEx=vse)6O;d68uvChIf<IxZzU5cu>IWnN;hdv`Y*q53_oETC|>'
    b'1fp0gz%;e{7w$yT@bx){G)oscqqH-ekb;tr6jo52?^<Z|mH@;7Y>ePkra$`@#7mHy!(asFn+lU84Sn_Ak8SU}djk'
    b'wDi(vd^iPBaw7+G{Yc7<`Y^#z^mx)qUtd4bTHWQ+7-pS2dmB;ga%dwWe00$};}P6MH98uwQE<H>!iM8NHb4X-'
    b'fVCbt^lAd9!1JeLk?F~C*CRuCJIU`G%aMasmo+Il{h+2NrF7$&jY$rO}>imR<-'
    b'2d!2}(1NjHp{L8IYdyikVYe_1^xMg4KE{hXZ8y2Q5v2{QKypEj0^s##F4p<5babpXf##70kN(AZ3#M#<Rm^bUIkU'
    b'|3N-KK~^zH0<!r!UkOZ@;ib-YI4J@;+-N0W0oop9+<(bL79f?`Vw=jQ;!7>Gtu(4tUwwR>}H)`RX$$`-I`5V-'
    b'3K+JAEpqbLtjasDAI(@NJrolK<RHafC>t5S!gMRlpbYi{4ct!yiz!?JHhgE|4afm{Fp*fG4?eXYF7$n?$TbOSV@6'
    b'w~wz_umYq5OrR(7~z}XCj0R6Up<)err^r7$8KU$(QiE3=|p)idMC{_H%QqtN%?d08X@l?KN;>HNe8m%OEU6c_mBL'
    b'VJYVBs`DjS(L!^mi+#c(uXOlk7E}@S>)@dZ&7xf@jq09;Q1;83fUfk=qTaiNH4pSixPJMS+ZPMS~C{&ebPGT#o0L'
    b'1p(b>@~|>&Hb0%~@2t5F$^(b+NbLP4=U?^9A0w3sHjU7hiiLxtTouwl|N8FSjyF(5YQBadX&G?zk1z5K)~g?#<_V'
    b'X8fx~Py)NPlivFbqc_|@R5IyUwtJEkQl95VIS}(e72>s=rTc2XGV(0KEh6dTMEIUTf`QAPLKK58Si7C;^-'
    b'ptwE9MTi-yrM0oh)x!Np;~k&@Ht)_B7jRMC=`ig9qg{khQzntNgHoP|`<_z_(KijBqD!3j3GfE8`=jx|@6dLbfrG'
    b')GXDZ6i<_NFWMHhcVIiUDs6e1TqaRy@pe8SqWFp1*%S7OzeOR=TS%|NRHud(s}+4-3Fdx(CpKL=@fRwlUKx`!b^-'
    b'iAM?PjD98Z(GQ*?4+H{ziL0r!6D-'
    b'4Yojt9Es&q=(6SOTC{vGZ3K*=M+VGVMpLJd*27Vn>^iV>0wiUr8$=Zg9!f!rTLF2TtBww1y@VY5)o_g#%^cNRu08'
    b'M!ikV`D)&1<aW0^8ktX<D0A?`?5RRZB1QCnN2!{YUF%orCie2d&k-S5jOG{Ynhq-'
    b'l1u|p^#F4I8p;hHh<ZPBGdb>!L0!o5Lh#P1W~#BOr98*HHX3+Sq0ck_G<v|PFO*{qL&u~%UhfXyFhyX@P^)0uwPu'
    b'{V>;jMv}Ap@HG(k^vkp33xw-'
    b'1(*tT>E@Czv6(ufAxU7fX)^p*9f%@HrApDA%3_#a_W=@O7X)Hd@L5>cI%6U4+68_F{z}xt^!UB!u1fl=LmXHux?2'
    b'coHFz;<yQ7;osFH3*bo!{<A)KZ><YFKE5@{goYIiFlCiIndze@J?{N3D>Z~&X$PMpmfh?OnZF7G?*&5riwEwG7-'
    b'@VHY3Z_&beoGSGh+=u)ykHW7-f}EUlkRCSDnOHFH+Da?#$0fC)(4<HMZ-'
    b'6+jJGr_%!`>GK8;A{idt9^>g>!m#Jvc}EqvVn46Y=L5UV5izHqab3?&J67R)w&O>JaM;u6x{C0A^+p3})-'
    b'w1XmZteHoB3B@_m)cBiQ#i5d0}r?@J1gGh&?$hqv%kBH6_oxnI#<Z;NLZs$%+A1x7ZgW=SOHEsw*JXBkwX_*A4+a'
    b'YA9lv#i@Gfno|jF_0`?n~Ah7l;4RvRPoJ0*)CyU69lQO{)>2vPs*%_zl&#`9Q;&1?bM%YS+CzbKroC4_wjvr0R{3'
    b'F%<o0)M>jbGrKq9Kw8wZZ7<IRszR|&S+BvVp2#}y=H`BDUw%C^RB}qzj6rdi4Sin@FZc$H?NueSOmUV_=);D;;E;'
    b'n18W3N;hNd2EBYzM=BU>s6*y^-'
    b'goGR#haspHv{k^2^Q&UTZz8lAlLpyh<JGZ<%D#OU64YBZ>0Tm=4HSeZ~@pgr&UUEM`b;XUmHb{mt{DOMDx7*u)+X'
    b'83Yj5H{6QH{`^z++2>d?m_`7mD|IEYBsszp3o6p{p7wcX4g6c!_viQs;rCEss>W8QqJbew<<-'
    b'Zgf#fvE{|hz2t0k*EOTVn?pYB-GP8tmmnB8D9kCq>(IunuOS@~8j|ScMM{3!^R(Mf0r8d&*p}4t@N~qOa(yrV)=m'
    b'x$7K3+bd&*8zy345>Y!tJ(pT*w|UQBJb`2atK1R-'
    b'Q)Xi)Phcl~GEikU!MBj(IK<fnZ6`@jGC>%af`kAME_pa1x;zyH_2{@-'
    b'7J`?r51jU>1n%)`Zg?QHHFq(UQ?LoL4#!KbaYO3;Zy>kD~qX#I1V04sI;Hk5>%-'
    b'||cds*c5{;hNt$($^R*g`TLSDTGD{nxM^lo2NL6juR{vO)$@pIeirA-L&AN(gq3L5-'
    b'p!?Qq%(`pjcZ(oPG~cwWN&dH8w~m$thmWr&Jcb{iSA$Ntm*R2s$MW=IQ?i!GJJqh$r@RPpq{Hs8-'
    b'6y5LOH7ViBYu<4c7BH(-+Ss6i9X*64jEJ|+z-'
    b'yPnY_m>#PDkpmcyZhCd#kwHwz2MGpukHMvjE7hmuyRDOLCP^WH44E9huyzbczwHd%Lm)NS$qwrU9+M^Kn}N72rc&'
    b'JG25?y_4nC+L-'
    b'L4pKs^0fTz}hSJ={}rx@EL;=h{Uu%@=N~oQCq*NsDSj@d#nk6(6ljV#37X=ApxKRh%*;D{_KZB%+SP7Mqt{cv0R4'
    b'q+_rhOB`*Vq2z74uRB-WPdYExmAdM{wy@7*OEI?7>^Opeh_ERXAUvzVZdnkzO2d8wa(=K%#VRon};SD@P{1G}y_B'
    b'Vu#zG!HxAd>~e*5{yI*(AF5^!bx_7(am>bRjBo^BmLfPb+Va2ZA!!z^2+((6~pK;TaPPv|XZ`YMYv7Z1n)1>421S'
    b'kAWI18E3&`Z(B7qAIu?4qa0L)HHOoLJ-'
    b'@)C9Z0$<PAIoI)Ekt>$C$L9kkU92d}Ad+=*ZL4Dods65+@+YhoMKNI#Pi5ON=+vzE!ij$Ix`i?2EEhFxn~W++#tP'
    b'5jfC2xD+P^2N{A@I)W{zy2mP_pC~K-AR*0B$V4~NEBP2Ri*Yr#RBw9fn|+_AYSF_aA48_T(!e97a<!Xx{bAxRT=-'
    b'9hNjl&txP5X%!ok@0LJ*4+4aszyBRh4E!2(rCAqO2k&NlT&^;Xxs<K=mV_z{5Oe`5csbYa={5M#+bWFa=fC5KO{k'
    b'DL1pn*y@)9zw<fv*5^qO?NO|xo}sb?u+=-'
    b'#}EvY5Pt62Jnkk^YJjdBu*L$Ek8~lpX?v5wzMK6RDt0(PRog20?gz8V%3g#a?9;nd5uHRNOX%;sP~8EGiH<muM%q'
    b'ZET`BjXDN;a5&`~DNO@iBr(SF9HN|pE3<4rrtGh~*kkF*yE=EW0FOBch;#MRai1%pcowY0~fO35O!I((9r|0t4is'
    b'?=r<>~PsG-'
    b'V+><CgUC(*b6m`JwpU5bN{iOFP!SZa)_wdQONdXFy|x%HJ55|w6!3w(ZY#71Nr&RS&`NI7_vocI5pb~(sq|%p^Y3'
    b'2Nx87bh)*uHw$1wjb@l+f;TmGr3Oi`%8Zw*JJj<sfKR%2(2wd`Z0QA{6nsW__vBO-'
    b'(q05y}vy&~z?2iyr*a0xtPzO4Ith}~E#v$P=MX%^x`kIKCcyL9FXNZG9TcZ0RAe{r~cySyO>TNJg8Y{S=)cKN~b7'
    b'wOqkc}jLGEIg;9+47o+XJ&px`!hBi}bEbF-2NhxEo+^n12-'
    b'cIi$X`+IiPl(*8+;gQ>PurEfsemPF|K1BvW;f>t@)LxQoHkKmUw-'
    b'd2+iCj{b`V~J2A;6HL#l*sfkZapH>AXgleC)6CMK2(8I-'
    b'uR|DgnN`kg5cc+klDaWDavQ%7s+9QQRmO7k>eTTBuW`iUX%Tzl%?0jDTM^>{MiQat6k|tX)>b#f9+lpd30TnB}kF'
    b'zXaJ65kL+X6%W$v5kmJ}W#IoVZP*bDopCG9?6zEte1@(*-WN?DrquyT&W(?4f*-'
    b'rcCx&>_AV`c~wVT@ath;@Z6ohuN<fgOVD9?M;JJj)EDopzDFQs1;0d|t<;f~s(pgobMfh*{#(!&f;(DXPJ!XUDVN'
    b'f1%4CA+SjIn2?&p4mv!f7lIgAQlRPO5|)jt5x!LfUf7NI82ea~48F=RMk}{&-ijIl&z}W`M|F~tpx!Q|K-'
    b'44&JgOI1v!KMf4`rmDF}Zrc%N_hv!1j{@GQS;s+78Tik0p1@##o6m)O%nmEI|~v=g-'
    b'1Puc$G0FB_4xX;><phkEY}+q*=)XbqKTjOr}#F&P@}SQLDc8hGrQTe}bRDRPLkCqH9wn>5Iq_K4CQylss^7Duf=j'
    b'IqtjA3n=f2W12m5?l4Qi5`acV*rF#3eIlk9qvk@VUlWEB~x?&w`nYaYPJ(yN%FW-Mc_8{QcX{8F_7xTGI0S1N6^n'
    b'P^a4ei+a@8P{UV7h0vOz*)9x{T>{!-j8<4)RYCfo@hz9Bi{f46~-'
    b'{@kJ!r{S+rG*`#Ee362%;dJrBHUXfw&k?yB3VOCI?T2W50W!_w^@D8=s{6ln_~!>AfCdx+N$jFCKOfC1}M3cHO8%'
    b'Ljytb@Pp*wO0KCc!Qv?-'
    b'1Z)&aqs7TDYnU~P%iE)4xDRj3~O>9GU>)FB~!L3CWdz9p#q0hb?T!a2GSU9k8&BH8>*+Hg2QT*3#;DSx+a=Me9oo'
    b'J0Y{zmC_Rrs1(yj(0GEa!rhznx|ED9v-LF*=QcGWLgG>plW`GBqitaQg@p)KIS(ZO=3gX0g$FhgF5;x6Cn%b&-'
    b'NW4B8WCFMOXvZZ4>V@yv?O?Ho(MtH^qWJw!1ef@oWi|E|i%OGAJxZNwKBHO{tJxIx{iEm_q4a8fDs-'
    b'@yh0^<}!RVCSTRjC=uO4T{vRuAtaXM*tS&OFxvDo0b$j#>{dzG@M)X%X%lgNyI=(099;upT?@Ffd>f)b2Z8dm4nV'
    b'V;W@gwG??(niA^a;QVh3+dwmwQb5zmPUtpUMTY+0b>up8Sro-<xg;Q-'
    b'g%zMe8+xDM)gUAl;)=1x>Zp1B+vs76Iegu>Tgfe;P;C*4z$&zPSeglaRn#;=^L!?f0VACvaAXkWfVT<AS$DO8>Mu'
    b'VK~RXWOPL*Pln{seHOFR8Jci-raFu}T+&MaEPxk7kDLP8NgRp6R#vMKY4kJvv6fL0;+5gDjYs{SHizEx*0SUqt<E'
    b'Z%hV@9Ni*sNL2J9l;>j)0ttA=GE5!=9ks)DByu9rRM^dz*xp3sQ6bHaw#mlj^bPhp5OWN)qaVPMm^V^NWXH^=!_h'
    b'x|IO+7#Vw6@JToJ1dRYNsDYDmUOFWqe_&bzCvXX$SW8=vtWsOv--'
    b';`WR+ahBK$$j62u!Jdai9i3`2f^=eDYJNq<yR9*@4`6F;Z#s1esGUp}8V(&N=Y3tPbC8gziqEciFay#-%-'
    b'fA0UJ+iyRp1pcU14>2#z;)Er~Q^MI2b@uA(<KODw9{Ty=7aC5QTb##&n$}T5H`6d*=wFR2In;kfMlu%*J%EM38|<'
    b'oy|T&00~+^*`dWQ`w09v(T6E~cs<xhGfGtBG5ErQupxb{lSvxQjn^Kq%jF>lC<`)jwK<j%e=|>o7$lqk%7ig0rNV'
    b'VNba>|&n!fhZi~rnG)tfg^+olG4yJA41X)lvov)($)O4QOw0&P2q__d_Ypwe}vfM0wKmjHft;!+J;gELP;1y!p0)'
    b'mSINR-ZaK=41~&LtYtHTk*v!P`$^{LlP@kI>N0fqS;mnWCdxPUt{oa10p>4|3Cvmn*(lwFuwO#f>9BgoQ+BMmX8E'
    b'U))iI%;`S29I8Z(8g&cr#Ko-'
    b'*`iuv`%=w)l@XuHUAD*d?g!ekumT8FfpjtQlB*4Xf@wdZ)=5{M9E;(l<ADHfn!v<88E(ud!#Q&GVd1)-'
    b'8bV`gaTCGtTtb7b~GnbyAlv`2Wria?)G1S`*&oyiN$q-!s9KBMq1SA=5s)t)gj$oA(wBEf#Bl?*cKP!-Jt-'
    b'9F99DFpzz$5d*^N0&!M#f;2}CxG)$A7#0zV4G*8Dhe{gD*G2I377jAm68QGb`E`5V={(K3I46m+JL}d#;5@{V94n'
    b'igCE_NIh4cY7wI{md<|u{ddMQ0=xk47NJ50zPM~{o-'
    b'k|V69byXCnCI=?hVMO;jWhBw=xLzj`Hxc@201)R%@(?#Yq7>SYrb3dZpPcA_!u0bD4IrYV>Q4RlSu$7M95aw7|ii'
    b'%@JwTGHI!o^ZHi4sA2-'
    b'kXe#E_lU4XrMa+pERs|cl#QFadWIDj5l?kdy_{~uS7f;Y5W+}aFg>Lxr8C6GPI5_oF6VH4?UQfP!F_n26dXdHBDZ'
    b'(9~g!P*1y*K|^ej5;ljvGq2>GX`+5QE52-Uda2Y!%>vMt-8mE)1d)sd)aon_UVwQH2f04K{mX`$j8YGZ9C)qw!`-'
    b'z^>5gE+1f%N06&1Mq^Lxa*S;6Tc=T&}f`OX2=;_Ex##3B^YFRJR?<k%me#QVXUU|kP2^<5kMPxCc-'
    b'S`EvjtmwZwbX@i*6*>%ehd&8>zTP*n@l&ydIu3^h#ruPdj{u|Ym?A44!=1eW=UH_?HWQKj0{}etN1XhveiLuSB`)'
    b'WnX$>@Wq0HFO*~L^zax+*TyYCw3&>P%3Wr1};U*c3E%H_$?o=XheSl)m>NHr4fp18AlJJ&xG9_nD3plykIYiw9Qp'
    b'4`KB@%s*PGL>6pZ3=W-{9LLl-AK%1P58y{2by$bC7)Nzwp!ifzl*g3HA%5>>3)Pa%FRiuIhrn9ynW8_o)MpxjTvN'
    b'fL5n_2w*5rIA&u*7H@pXl83$)O1N~&{%8@5HDn<dV)50p?sl9mRqG)8>;3#WQbS;;>dd{tG6#@Cy3^tfwFjdLVG('
    b'uglv=_)G)Tix$=cr<!gZp&l{jgXOYb3avSwV8m!x;Z39KaV35sss!7r{SjtIpz=O=QGII3B>pe_Y5+=50o6_=76m'
    b'U}2uO9YRzN8s7X;^za%HT#ARNPEWk2e;<iUBBDmAA><063`NzaF&r3CA)<_86d<pSU}fvUG;Y45<7m_?{zHc3^HG'
    b'!Y)4K9LL_(m*N`1>mZf;s;?F*5Ru@~V?#mVbD`^SLoDx^M9KkE|48PnZlG|sDYzsL7Kdc~2F1>F8R-'
    b'o*s&r;`6OI@DDqj&JK`zXzy_$A1x0bbD)gE|E<fp}-'
    b'W+TpWAKkzmo85N+3^H@NfTv^OmAj5Z1Zw+a;76fO;67>%7cF=<+CfDr;X+5WGr2Dox<c!vxj7&4NBbQBiA;vWZXU'
    b'2eiQUF?knv0lq5g)`&o&`2SVMRiO!{Heda4)ha)CmU`G76ud+Ul<iXpnli3c!TyAZ9Y@7TP!nTKX)34h%KQ@fFfe'
    b'A|@Ca%mCnfV6%v#k<bw3ELeRm@4YYrf7Cu!#IK^T{~j~jLE-'
    b'&MXGl^edDUET$&3vA>6q<6ZUn5&G%{b}W(#JIT?0B*SG2<zC_lR);*55_S-'
    b'^nd+1Jo!(vwif_mG(==)!&T7j~Ii8_9=6KXFviN&J|>gbD8+l0G-EW|hRr`)4WF<1dA{+p8J_Yf{wNs-'
    b'(Tbqy##ADEg!eif1Ds#v!qPAJif)9+f4z5QFn<jyZ9FXdw}#xvFk~`g05knT&%I%Jd;3z}!f}0xhCF$p4L8cLK1O'
    b'#Jh?*4BACpUKdUxJJC=18pHAD4!-'
    b'upZ^w_C6$%s@LGa5ik=UV>t2h*x+3vFmvco7?F8I&n=bXkGQYKw|Tz%h2z!2odQC{`s8Qfi00kHH=ahIOlq)<aDC'
    b'{=}sKrZXra~+c!3lJ=@=s_*T_Zanwu6n&(Elvlu7<dVBWPkW9gs(v;*Sgg_Jbo0Zmslmb=GU`*h3$lfDW-UHn>7('
    b'dgTZ4D&z=-A-?T%Bl2ENV#JRA+A$Auh-'
    b'%QD#`Hd>nK4WAfnrIjI<(|VwiI&>%Ku89rLdQd*1HEo=qqYNZJR8Xn79e<=)*Oq#+2c&*yxVPl_$<j6I;Hze#xx='
    b'iTQ@xWi0sk5EYTYk@L)d%NqGR{J%vZUt4L?E;YgL=V_D@J*o-'
    b'~R0AvMtWdPz)pM@?eE!fpF!9uJSZS=^c9jdMJ5Q4yoQ10m0%|THeNK7KGn(0L~A9S+0w8?!pIy3+QMYK(OZqFD91'
    b'q$cw==U8zOR9ydGwY$>Z7j1z2K<8qv=tD}K^)-'
    b'$Ijq0r_uldnt>6l&$)L|6l&r|Klzsch?6iqM4~cidh5L~7VO&STO$N0S3RsAI(Q8Ha8Ie_Qbak)IhwK+rpq1{my_'
    b'j&hR4WAmL`w<?)n{yw$0P+cwv9nTo{K#SEw1@HeJCSn+vdgf(pd0Lo(%lkUNmJ@kD@U%9W>2!_9Qz^ZV(WB=B~Wk'
    b'ixg^j8Nx4j5iEU{Azs{@bO%EOOCLj-MoMEDYDJfjNC#orOM(oUBCU&>+(Uy_<hsHv$ezfYm9BL=ezK`fDg(5za^J'
    b'xcF;&pctYDp}K==@eT#&Dq=c@KURP89Fh!9UzSGLB+AV<jx)ai-y$5IpKJbHI@6|g+Y$1-'
    b'<$4gnS6v<^>>za60CC(ZS<y+H?6-'
    b'diSr_u77r(;WAZFmd^G+Z{j1JD|tT0<3gs4}+bz3eS%SCn%jYX1fij#YE}Q`V_z=$_Kt&z8GhxtMw`<gE`YEollb'
    b'w=j=Je2Y^1XnwF)b{Hwblo|!Fk49G8rIRyTXEi(PC9X)XGl8~l|(By^tka(0R_?Ep~w{-'
    b'YO23Him^hcku4x>Fc^w?{F%qBB*UaDjIZlPXvKLMLNi?Klw!np!A`wR&;(+~CQ!v_IX1hO8ha<*9@B33|q+~-'
    b'jwFbpNp9t3${f#$gX`yYS*&wu^(H}G+GES%r{umAI(|M=&B|MfR8bmW%kLc%m$`G5Wwm-Z?h'
)
packed = json.loads(zlib.decompress(base64.b85decode(payload)))
submodularity = packed["submodularity"]
monotonicity = packed["monotonicity"]
facet = tuple(packed["facet"])
denom = packed["denom"]
certificate = {
    "n": 8, "k": 4, "d": 7, "denom": denom,
    "w_alpha": facet[0], "w_beta": facet[1], "rhs": facet[2],
    "submodularity": [
        dict(weight=weight, X=base, a=left, b=right)
        for weight, base, left, right in submodularity
    ],
    "monotonicity": [
        dict(weight=weight, X=base, Y=upper)
        for weight, base, upper in monotonicity
    ],
}
assert verifier.verify_cert(certificate)
facets.append(facet)
print("F1: 2681 submodularity and 238 monotonicity rows verified")

# F2
submodularity = [
    (882, 0x0000000000000000, 0, 16),
    (20, 0x8000000000000000, 0, 20),
    (58, 0x8000000000000000, 6, 7),
    (20, 0x4080000000000000, 5, 6),
    (342, 0x0000000000007f01, 1, 24),
    (430, 0x0000000000007f01, 16, 31),
    (360, 0x8000000000007f01, 20, 27),
    (270, 0x4080000000007f01, 19, 26),
    (180, 0x2040800000007f01, 18, 25),
    (90, 0x1020408000007f01, 17, 24),
    (58, 0x0200000000007f01, 1, 28),
    (20, 0x0204000000007f01, 1, 56),
    (52, 0x0300000000007f01, 1, 28),
    (6, 0x0300000000007f01, 6, 7),
    (52, 0x0302000000007f01, 5, 7),
    (20, 0x8204000000007f01, 6, 7),
    (52, 0x00000000003fff03, 2, 32),
    (232, 0x00000000003fff03, 24, 39),
    (174, 0x80000000003fff03, 27, 34),
    (116, 0x40800000003fff03, 26, 33),
    (58, 0x20408000003fff03, 25, 32),
    (52, 0x04000000003fff03, 2, 35),
    (18, 0x04000000003fff03, 7, 23),
    (78, 0x05000000003fff03, 2, 35),
    (20, 0x05000000003fff03, 7, 51),
    (26, 0x05020000003fff03, 2, 35),
    (26, 0x05020400003fff03, 2, 35),
    (26, 0x05020408003fff03, 3, 28),
    (20, 0x06000000003fff03, 2, 35),
    (15, 0x07000000003fff03, 2, 35),
    (5, 0x07000000003fff03, 6, 7),
    (10, 0x07020000003fff03, 2, 35),
    (5, 0x07020000003fff03, 5, 7),
    (5, 0x07020400003fff03, 2, 35),
    (5, 0x07020400003fff03, 4, 7),
    (5, 0x07020408003fff03, 3, 28),
    (5, 0x000000001fffff07, 29, 30),
    (39, 0x000000001fffff07, 32, 47),
    (26, 0x800000001fffff07, 34, 41),
    (13, 0x408000001fffff07, 33, 40),
    (26, 0x090000001fffff07, 35, 42),
]
monotonicity = [
    (90, 0x04080000003fff03, 0x0408000000bfff03),
    (90, 0x04081000003fff03, 0x0408100000bfff03),
    (90, 0x04081020003fff03, 0x0408102000bfff03),
    (90, 0x04081020403fff03, 0x0408102040bfff03),
    (17, 0x080000001fffff07, 0x080000009fffff07),
    (22, 0x081000001fffff07, 0x081000009fffff07),
    (27, 0x081020001fffff07, 0x081020009fffff07),
    (27, 0x081020401fffff07, 0x081020409fffff07),
]
facet = (28, 134, 15)
denom = 6
certificate = {
    "n": 8, "k": 4, "d": 7, "denom": denom,
    "w_alpha": facet[0], "w_beta": facet[1], "rhs": facet[2],
    "submodularity": [
        dict(weight=weight, X=base, a=left, b=right)
        for weight, base, left, right in submodularity
    ],
    "monotonicity": [
        dict(weight=weight, X=base, Y=upper)
        for weight, base, upper in monotonicity
    ],
}
assert verifier.verify_cert(certificate)
facets.append(facet)
print("F2: 41 submodularity and 8 monotonicity rows verified")

vertices = set()
for (a, b, c), (d, e, f) in combinations(facets, 2):
    determinant = a * e - b * d
    if determinant:
        storage = Fraction(c * e - b * f, determinant)
        bandwidth = Fraction(a * f - c * d, determinant)
        if all(x * storage + y * bandwidth >= z for x, y, z in facets):
            vertices.add((storage, bandwidth))

cascade = set()
for mode in range(1, 5):
    storage = sum(3 ** (mode - j) * comb(4, j) for j in range(mode + 1))
    bandwidth = sum(3 ** (mode - j) * comb(3, j - 1) for j in range(1, mode + 1))
    file_size = 4 * storage - comb(4, mode + 1)
    cascade.add((Fraction(storage, file_size), Fraction(bandwidth, file_size)))

assert vertices == cascade
print("All four vertices match Cascade codes")
```

To reproduce discovery with NumPy and SciPy, use the existing hybrid generator and certificate exporter. Their inputs use all original repair variables, with the selected entropy coordinates limited by non-forced edge and active target counts.

```sh
code=attempts/regenerating-codes-exact-repair/code/n56
scratch=$(mktemp -d)
clang++ -O3 -std=c++17 "$code/build_hybrid.cpp" -o "$scratch/build_hybrid"
"$scratch/build_hybrid" 8 4 7 6 6 -1 -1 "$scratch/small" 9
python3 "$code/export_n56_cert.py" "$scratch/small" 28 134 15 8_4_F2 "$scratch"
"$scratch/build_hybrid" 8 4 7 8 8 -1 -1 "$scratch/large" 10
PYTHONPATH="$code" python3 -c 'from solve_te import solve_facets; import sys; solve_facets(sys.argv[1], [("F1", 150, 313, 57)])' "$scratch/large"
```

## Dead ends

To emulate the conditional-copy step on original variables, I tested the direct sum of rank contractions. With $m$ nonempty sender tails $T_i$, the candidate update was
$$g(A)=\sum_{i=1}^m\bigl(h(A\cup T_i)-h(T_i)\bigr)-(m-1)h(A).$$
Subtracting $(m-1)h(A)$ accounts for the repeated unconditional contribution to the sum. This rank update fails even at a feasible $(8,7,7)$ Shannon point: put $h(A)=1$ for every nonempty $A$ and $h(\varnothing)=0$, the rank function for storing and sending the same bit. The function satisfies all storage, repair, and reconstruction dependencies with unit budgets. Each contraction vanishes, and $g(A)=1-m<0$ for every nonempty $A$ when $m\ge2$. The copy proof uses the joint entropy of the copies, which this expression effectively replaces by a sum of individual entropy contributions.

The more involved of the two Cascade targets was $150\bar\alpha+313\bar\beta\ge57$. With three active repair targets and a non-forced edge cap of $(7,6,6)$ for one, two, and three targets, the 3,434-orbit relaxation returned the numerical lower bound $56.98942286$. Raising the caps to $(7,7,7)$ and the budget on storage labels plus non-forced edges to 10 gave $56.99784668$ with 6,103 orbits. A feasible point of either projected LP can fail constraints that use omitted coordinates. Allowing eight non-forced edges for two and three targets, with 9,177 orbits, supplied the exact certificate. Whether a proof on original variables exists for other parameters, including $(8,7,7)$, remains open.

## References and novelty check

- Chao Tian, *Exact Storage–Repair-Bandwidth Tradeoff for $(n,k,d=k)$ Exact-Repair Regenerating Codes*. I read the Dec. 1, 2026 revision, including the conditional-copy construction and the distinction in the conclusion between exact codes and Shannon inequalities on the original variables. [arXiv:2611.40189v2](https://arxiv.org/html/2611.40189v2).
- Chao Tian, *Exact Storage–Repair-Bandwidth Tradeoffs for $(6,5,5)$ and $(7,6,6)$ Exact-Repair Regenerating Codes*. [arXiv:2610.28199](https://arxiv.org/html/2610.28199v1).
- Rui-Juan Jing, Laigang Guo, Yan-Feng Xie, and Chun-Ming Yuan, *Toward the Minimal Set of Information Inequalities in Regenerating Codes: An Algebraic Approach*. Its irredundancy theorem is about the cone of closed-set coordinates for $k=d=n-1$. [arXiv:2611.17765](https://arxiv.org/html/2611.17765v1).
- Mehran Elyasi and Soheil Mohajer, *Cascade Codes for Distributed Storage Systems*, IEEE Trans. Inf. Theory 66(12), 7490–7527, 2020. I used Theorem 1 and equation (3) in the journal author's revision for the achievable endpoints. [Journal DOI](https://doi.org/10.1109/TIT.2020.3033338), [author's revision](https://arxiv.org/html/1901.00911v2).
- Birenjith Sasidharan et al., *Outer Bounds on the Storage–Repair Bandwidth Trade-Off of Exact-Repair Regenerating Codes*. [Journal record](https://www.inderscience.com/info/e_inarticle.php?artid=79498), [author's preprint](https://arxiv.org/abs/1606.04467).
- Prior attempts read [Shannon and non-Shannon tradeoff](2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md), [seven-node completion](2026-12-01-gemini-4-neon-n56-completion.md), [eight-node converse](2026-12-01-codex-eight-node-converse.md), [conditioning bounds](2026-12-02-codex-open-network.md), and [conditional-copy converse](2026-12-03-codex-wave-regenerating.md).

Searches for the $(8,4,7)$ exact-repair tradeoff, its Cascade converse, and the storage-bandwidth facet coefficients found the general Cascade construction and the neighboring-parameter and general bounds above. The first Gemini attempt stated the all-$d$ four-node conjecture, including the formula for this candidate facet, and certified it for $d=5,6$. The results here are the first exact certificates I found for both converse inequalities at $d=7$ and the resulting complete characterization for every $n\ge8$.
