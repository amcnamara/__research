# Comparing the old word before and after XOR padding

Let \(U\) be the physical marginal on the old word for a connected gap source, and \(P\) its marginal after attaching the log-squared XOR expander. There are compatible legal single-ring layouts on every sufficiently large source for which an exact draw from \(U\) has **bounded relative second moment** against \(P\) on both promises. The maximum likelihood ratio \(P(x)/U(x)\) can nevertheless grow as \(2^{0.99n}/4\) on a connected gap-NO family, where \(n=\lceil\log_2(M+2)\rceil^2\) for \(M\) old clauses. A single rare, computable correction to the old draw gives **bounded maximum likelihood ratio** on both promises, in expected polynomial bit time. The result uses common original fixed strengths sufficient for both gaps. [Padded target](local-clean-xor-padding.md) · [Clamped physical sampler and scorer](completing-the-padded-physical-ring-from-its-old-sat-word.md)

More generally the correction transfers any generator of polynomial second moment for \(U\) to one of polynomial second moment for the full padded physical law. Its only sampling assumption is that supplied old-word generator. It uses the ordinary clauses and a relative score at each specified old word. It requires no knowledge of the SAT promise, no phase label on the supplied draw, and no value of either unrestricted partition function.

## Changing the phase weights

Use \(p\) old variables, \(e=4n-4\sqrt n+1\) new packets including the old-to-new crossing, \(v=n+5e\) new work selectors, and \(B=a(n+21e)\) new private letters. Write \(W_{i,b}(x)\) for the physical mass at old word \(x\) in canonical selector-majority phase \(b\), where \(i=U,P\). Its sum over \(x\) is \(Z_{i,b}\). In homogeneous closed references let \(A_1=2,\ A_0=1+\lambda,\ V_1=(1+\lambda)^5,\ V_0=(1+\lambda)^4(1+\lambda^2)\). For every word, including failing ones, the ratio of the padded reference to the original one is
\[
 k_b=c\,A_b^{\,n+\Delta N}V_b^e,\qquad
 \frac{k_1}{k_0}=\left(\frac2{1+\lambda}\right)^{n+\Delta N}
                    \left(\frac{1+\lambda}{1+\lambda^2}\right)^e .                 \tag{1}
\]
The phase-independent \(c\) restores all ordinary-edge and spacer scales, \(\Delta N=N_P-N_U\) counts extra selector rewards, and \(n\) counts the new parent variables. Summing the crossing output and its four gate bits gives the indicated \(V_b\) for either old attachment value. All old clause and raw-pin factors cancel within each phase.

For the paired construction take a common selector square \(N=q^2\). Keep every old row in order and append all new private letters in one segment at an ordinary spacer. The old exceptional demand stays at its original label. The gas obtained by integrating private right endpoints has a vertex for every selector and spacer. Its rates are \(\lambda,\theta=3/(1024^{K+1}-1)\). A free new parent joins the zones of its incident packets. For each clamped word the canonical phase mass equals its reference including scales, times its gas partition \(Z^g\), times a factor in \([1-2^{-N},1]\). On every induced host the insertion ratio \(g(G,u)=Z^g(G)/Z^g(G-u)\) lies in \([1,1+2r_u]\) for site rate \(r_u\). These uniform bounds hold even at the least probable old word. [Physical gas and rates](completing-the-padded-physical-ring-from-its-old-sat-word.md#dependence-after-opening-spacers) · [Insertion bounds](physical-xor-tables-with-the-parents-supplied.md#deterministic-relative-evaluation)

In both gases delete the \(v\) new work selectors and the spacer following the last old letter. In the padded gas also delete all \(B\) new spacers. The surviving induced gases agree exactly at every \(x,b\). Every new group and every new parent's support has lost all its vertices. The two spacers at which the old seam and last new letter meet the old labels are disabled. On surviving supports each old group has exactly its former selector effects and endpoint factors. The homogeneous new work, including the crossing, divides out. This argument keeps all equality and reward rows of the common selector square.

The total deleted rate across both gases is
\[
 H=2v\lambda+(B+2)\theta <n/6000 .
\]
Indeed \(e\le4n,\ a\theta<1/(600\cdot1024),\ \lambda\le2^{-96}\). Telescoping the insertions and applying the canonical corrections gives, for \(R_b(x)=W_{P,b}(x)/W_{U,b}(x)\),
\[
                       |\log(R_b(x)/k_b)|\le n/1500.                              \tag{2}
\]
Averaging separately in each unpadded phase gives \(Z_{P,b}/Z_{U,b}=\mathbb E_{U_b}R_b\), where \(U_b\) is the normalized old-word law in that phase. Thus the **actual physical phase odds** increase by a factor between \(2^{0.99n}\) and \(2^{1.01n}\). This already holds for every common-square allocation with the single inserted segment.

The reward exponent in (1) matters for different selector squares too. Without any matching of their layouts, \(1\le Z_i^g\le\exp(N_i\lambda+P_i\theta)\) for \(P_i\) private letters, by summing all rate products. The original spacer bound gives \(P_i\theta\le0.01N_i/1024\). For arbitrary paired squares the log physical odds gain therefore differs from \(\log(k_1/k_0)\) by at most \(0.00002(N_U+N_P)+2[-\log(1-2^{-N_{\min}})]\). For example choose \(q_U=\lceil\sqrt{p+M}\rceil\) and \(q_P=\lceil\sqrt{2(p+M)}\rceil\). Both pool sizes are legal for all sufficiently large sources. Here the actual phase odds grow by at least \(2^{0.99(\Delta N+n)}\). For neighboring minimal squares, (1) gives the exact reference shift, which includes \(2q_U+1\) extra rewards when the side increases by one. The bounded-moment transfer below uses the common pool.

## A buffer for the normalized phase laws

Reserve \(v\) selector sites for the new groups. Give each selector its distance from that set in the common nonloop Margulis graph. Assign old pins and old gate selectors to the \(p+M\) farthest sites. Assign each common letter its selector level, using the minimum of the two levels on an equality. A gate's tail takes its gate selector's level. In increasing level order list all common letters except one from each level, then list the retained letters in decreasing level order. Every layer has ample labels from its reward repetitions. This makes consecutive levels differ by at most one around the cycle. Append the new segment at the level-zero seam, and give each spacer the level of the letter it follows. Every host edge changes level by at most two. In particular, every group reading the clamped word at an old work site of level \(d\) has all its spacers at level at least \(d-1\). The only new occurrence of an old variable is the input of the crossing packet.

Choose the least \(\ell\) with \(n(7/8)^\ell\le1\). The needed minimum old work level is \(2\ell+3\). The number of sites at distance below that level is at most \(v8^{2\ell+3}\), a fixed polynomial in \(\log M\). The common side \(q=\lceil\sqrt{p+M+v}\rceil+2\) leaves at least \(4\sqrt{p+M}\) spare slots and satisfies \(N\le16M\) for sufficiently large \(M\). Hence every sufficiently large source admits the construction, computably. The same proof applies with the prescribed smallest square whenever the measured buffer fits. For finitely many smaller sizes direct enumeration is available. [Layout constructor and computable clearance](../experiments/padded_old_marginals.py)

Temporarily give the crossing its own fixed external value \(z\). For fixed \(z\), compare any two old words \(x,y\). After the core deletions above, the residual partition agrees between padded and unpadded for each word. It cancels from their double ratio. At any deleted root, in either system, the depth-\(\ell\) insertion approximants for \(x,y\) agree. In the insertion recursion a connected set of size \(s\) reaches distance at most \(s-1\), its boundary reaches distance \(s\), and the recursive budget falls by \(s\). Thus only host radius \(\ell\) is read, also on the intermediate induced hosts. Every activity used there has the same touched groups, local denominators and fixed crossing value under both old words. The same rounding grid and tie orders can be used. This step concerns changes at fixed layout and fixed \(z\).

The insertion error is \(16r_u(7/8)^\ell\). Since the true ratios are at least one, their logarithms differ by at most \(32r_u(7/8)^\ell\) at each root. The sum over both deletion sequences, including the four majority factors, gives
\[
    \left|\log R_b^z(x)-\log R_b^z(y)\right|
       \le 32H(7/8)^\ell+4[-\log(1-2^{-N})]<0.01 .
\]
At the same old reference word, changing the external \(z\) affects at most \(4a\) positive private edge factors, each in \(\{341,342\}\) before its common unary. Thus the two physical masses in any one canonical phase differ by a factor at most \((342/341)^{4a}\), term by term even at fixed colors. Restoring the actual attachment \(z=x_1\) yields
\[
 \frac{\max_x R_b(x)}{\min_x R_b(x)}\le L_0,\qquad
 L_0=2(342/341)^{4a},\qquad
 P_b(x)=\frac{U_b(x)R_b(x)}{\mathbb E_{U_b} R_b}\le L_0 U_b(x).                    \tag{3}
\]
For fixed attachment value the gain is within \(e^{0.01}\) of its gain at one representative old word. Each representative gain can itself be scored to constant relative accuracy by the two clamped canonical counters.

## Importance cost on the two promises

Write \(w,w'\) for the respective unpadded and padded active probabilities. By (2) we have \(w'\ge w\), and \(w'_b/w_b\le 2^{1.01n}\) in either phase. On YES the passive probability in each ring is at most \(0.52^N\) by the homogeneous passive upper bound compared with a perfect active word. On NO the active probability is at most \([1.01(1+\zeta)4\lambda^{g/16}]^N<2^{-3.9N}\) for the common valid gap \(g\). Here \(N\le16M_i\), \(\lambda^{g/16}\le1/64\), and \(\zeta\le2^{-95}\) is the minority-selector bound. [Original majority comparison](interior-selector-marginal.md) · [YES passive estimate](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

For the exact unpadded draw, first compare the joint word and phase and then forget the phase. Its relative second moment against the padded law is bounded by
\[
 C(P,U)\le \sum_b\frac{(w'_b)^2}{w_b}
       \frac{\mathbb E_{U_b}[R_b^2]}{(\mathbb E_{U_b}R_b)^2}
 \le L_0\sum_b\frac{(w'_b)^2}{w_b} \le L_0(1+o(1)).
\]
The minority term is at most its padded phase probability times \(2^{1.01n}\), and \(n=o(N)\). On YES (3), \(w\ge1/2\) and \(1-w'\le1-w\) also give \(P(x)\le2L_0U(x)\) pointwise.

For a pointwise bound on both promises, let \(s=2^{-p}\). With probability \(1-s\) use the supplied old-word generator. On the remaining branch enumerate all \(2^p\) old words and return one in proportion to its padded **canonical active** score. This normalized branch \(A\) satisfies \(A\ge P_1/2\). Indeed take the lower gas insertion bounds at width \(1/(8h)\) on \(h\) host vertices, the exact clamped reference and physical scale, and the correction \(1-2^{-N}\). Their product lies between half and all of the integer canonical mass. Rounding it upward gives a positive integer with the same bounds. A weighted reservoir chooses from these integer weights in one traversal with polynomial working space. Its running sum has polynomial bit length. The rare coin pays the entire \(2^p\operatorname{poly}(M)\) cost on every input. [Executable phase score and correction](../experiments/padded_old_marginals.py)

For the exact unpadded input the resulting \(Q=(1-s)U+sA\) satisfies \(P\le4L_0 Q\). On YES use the pointwise bound for \(U\). On NO, \(p\le3N/4\), so \(w'\le s\). The padded passive contribution is at most \(L_0(1-w)U_0\), while the active contribution is at most \(2sA\). With a general supplied law \(D\), the same correction gives
\[
 C(P,(1-s)D+sA)\le 8L_0^2 C(U,D)+2s .
\]
On YES use \(P\le2L_0U\). On NO apply \((a+b)^2/(u+v)\le a^2/u+b^2/v\) to the passive and active contributions, using \(C(P_1,A)\le2\) on the rare branch. Completing the returned old word with the exact padded conditional preserves the old-word importance cost. The enumeration branch has exponential cost on its own occurrence. The sampler as a whole has expected polynomial cost given an expected-polynomial old generator.

## A uniform fallback with a fixed bit budget

On the same buffered common-square layouts, a scored enumeration is optional. Given any sampler of the unpadded old-word law or proposal \(D\), let \(F\) be uniform on all \(2^p\) old words. Use
\[
     Q=(1-s)D+sF,\qquad s=2^{-p}.
\]
Take \(p\) fair bits. If they are all zero, return \(p\) fresh fair bits as the old word. Otherwise use the supplied generator once. The wrapper consumes at most \(2p\) fair bits in every execution. It uses only the identifiers of the old variables. The full-law implementation subsequently calls the exact padded conditional, which still has its own expected-polynomial running time. [Implementation](../experiments/padded_old_marginals.py)

Write \(D_\infty^*(U,D)=\sup_x U(x)/D(x)\) for the maximum likelihood ratio. On YES the earlier pointwise comparison gives
\[
    \sup_x P(x)/Q(x)\le \frac{2 L_0}{1-s}D_\infty^*(U,D),\qquad
    C(P,Q)\le\frac{4L_0^2}{1-s} C(U,D).
\]
On NO the passive subprobability is at most \(L_0 U\) by (3) and \(w'\ge w\). The active subprobability is \(w'P_1\), with \(w'<2^{-3.9N}\) and \(p\le3N/4\). Every atom of the uniform branch has mass \(s2^{-p}\). Splitting numerator and denominator by these two contributions gives
\[
 \begin{split}
 \sup_x P(x)/Q(x)&\le
   \max\big\{L_0D_\infty^*(U,D)/(1-s),\ w'2^p/s\big\},\\
 C(P,Q)&\le \frac{L_0^2}{1-s} C(U,D)+\frac{(w')^2 2^p}{s}\sum_x P_1(x)^2.
 \end{split}
\]
The second inequality uses \((a+b)^2/(u+v)\le a^2/u+b^2/v\). For \(s=2^{-p}\) the NO maximum-ratio contribution from the uniform branch is at most \(2^{-2.4N}\); its additive second-moment contribution is at most \(2^{-6.3N}\). Thus an exact unpadded generator gives a bounded maximum likelihood ratio on both promises, and any supplied generator of polynomial second moment for the unpadded marginal gives polynomial second moment for the padded target. Exact conditional completion cancels from either comparison. The same inequalities allow any branch probability \(s\in[2^{-4p},1/2]\), since even \(2^{-5p}\) dominates \(w'\) on NO. The within-phase bound (3) still uses the compatible buffered layout and the common fixed compiler strengths. [Fair-bit trace and moment checks](../experiments/check_uniform_old_word_fallback.py)

## A word missed by the uncorrected generator

On \(k\) variables print the two unit clauses \(x_i,\neg x_i\) at every site. Connect the cycle by the ordered tautologies \((x_i,x_{i+1},\neg x_{i+1})\). This bounded-occurrence source fails exactly \(k\) of its \(M=3k\) old rows at every word. Every pair of units can be padded by repetitions as in the compiler. Dropping the common factor \((1+\lambda)^{2k}\), its two homogeneous references at \(x\) are exactly
\[
 2^N(2\lambda)^k,\qquad (1+\lambda)^N\lambda^{|x|}(1+\lambda^2)^k
\]
in active and passive order. For \(N=4k+O(\sqrt k+\log^2 k)\), at the all-one word the true old active posterior exceeds \(1/2\), and at zero it is exponentially small in \(k\). These statements follow already from the original \(1.01^N(1+\zeta)^N\) phase comparison at a clamped word. The global old active weight is exponentially small on this gap-NO. At the all-one word its padded gain relative to the global mean is therefore at least \(2^{0.99n}/4\) for large \(k\), by (1) and (2). At zero it stays bounded on the buffered layout, by (3) and the exponentially small active posterior. For example take \(k=t^2+1\). The smallest unpadded square of side \(2t+1\) then already has \(4t-3\) unused slots, enough for the entire buffer for large \(t\). Both rings can use their canonical smallest square on this growing family. The lower bound concerns maximum likelihood ratio. The bounded second moment above holds on this same family.

On a one-selector physical control with one old unit clause, one crossing XOR and one free new input, the normalized padded-to-old marginal ratios at old zero and one are respectively \(0.99999998090739\) and \(1.00000001909261\) (one repetition, one spacer step). Direct integer transfer sums 1,040 Boolean masses. The phase gains change in opposite directions upon flipping the attachment. The tests also check 31,603 host levels, twelve exact coefficients after deleting the seam, 8,192 finite gas supports, eight extremal old-word comparisons twenty complete rare-correction traces, and 24 draws using the computed physical active scores. These small parameters check the identities. The original-strength inequalities establish the asymptotic bounds. [Reproducer](../experiments/check_padded_old_marginals.py)

    python3 -B experiments/check_padded_old_marginals.py
