# Conditioning the XOR expander near a cut

Let \(y\) specify every output of the single-copy Margulis XOR body on \(n\) parents. Write \(k\) for its Hamming distance to the nearest consistent output word. Given just the printed body and \(y\), the full conditioned microscopic law has an exact expected-polynomial-bit-time sampler whenever \(k=O(\log n)\). The unnormalized mass, observation probability, and probability of any full parent word or completed atom have deterministic relative approximation schemes polynomial in the printed length and inverse precision. The result holds at every original fixed strength and private-edge order. The sampler locates its own reference cut. The algorithms have polynomial cost in \(L,1/\epsilon\) times \(\exp(O_{a,J,K}(k))\) for general \(k\). [Consistent-output theorem and physical tables](full-physical-sampling-at-a-consistent-xor-expander-cut.md)

For a partial observation whose known parities are consistent, the retained graph can instead certify expansion while leaving a linear number of outputs free. [Partial-cut physical sampler](physical-xor-sampling-with-an-extensive-set-of-free-outputs.md)

## Recovering a nearby cut from the observations

Decode each gate's signed XOR offset \(c_e\), and let \(s_e=(-1)^{y_e\oplus c_e}\). For each printed edge \(e=uv\), use the signed incidence row \(x\mapsto x_u-s_ex_v\) of \(B_s\). Distinct parallel rows keep their multiplicity. The squared row norm on a Boolean sign vector is four at a violated edge and zero elsewhere. Thus a best Boolean vector has squared norm \(n\) and energy \(4k\) in \(L_s=B_s^\top B_s\).

Find the least integer \(j\) for which \(nL_s-4jI\) has a nonpositive quadratic direction. It lies in \([0,k]\). Binary search on \([0,m]\), where \(m\) is the number of edges, uses symmetric fraction-free elimination. The first nonpositive pivot follows a positive definite leading block. Set that pivot variable to one, later variables to zero, and back-substitute to minimize the quadratic on the preceding variables. This gives a nonzero rational witness, including at a zero pivot. The integer elimination entries are minors of matrices of dimension at most \(n\) with polynomially bounded entries. The running time and bit lengths are polynomial. For the analysis normalize the witness \(v\) to squared norm \(n\). Its energy \(E=\|B_sv\|^2\) is at most \(4k\). The algorithm uses only the signs of the rational vector.

Set \(h_i=\operatorname{sign}(v_i)\), with sign \(+1\) at zero. Put \(f_i=|v_i|\), with mean \(\bar f\in[0,1]\). Along each edge \((f_u-f_v)^2\le(v_u-s_ev_v)^2\). The ordinary graph Laplacian has nonconstant gap greater than \(4/5\), including after deleting its loops. Hence
\[
 \sum_i(f_i-\bar f)^2\le 5E/4,\qquad
 \|h-v\|^2=2n(1-\bar f)
 \le 2n(1-\bar f^2)\le 5E/2 .
\]
Since the maximum degree is eight, \(\|B_s x\|^2\le16\|x\|^2\). If \(d\) edges violate \(h\), then
\[
 2\sqrt d=\|B_sh\|\le (1+2\sqrt{10})\sqrt E,\qquad
 d\le(1+2\sqrt{10})^2 k <54k\quad(k>0).
\]
For \(k=0\) the loss is zero. Compute the consistent output word \(y^0\) from \(h\), and record the \(d\) discrepancies \(F\). Rounding can return a nonminimal set. On the four-parent Margulis square in its printed forward generator order, offsets zero and observation \(00001111\) give minimum two and rounded loss four for the displayed elimination order. [Printed graph and rational gap check](full-physical-sampling-at-a-consistent-xor-expander-cut.md#recovering-the-two-active-assignments)

The implementation refines this rounded word to a nearest cut before physically sampling. Gauge the parents by the rounded word and enumerate the reversal bits at the endpoints of its \(d\) bad edges. One endpoint may be fixed by global reversal. For each assignment, its remaining cost on these \(d\) edges is known. Every other edge favors equality of the reversal bits. A unit-capacity minimum cut with the assigned bits pinned gives the best remaining cost, including every parallel occurrence. The best trial thus returns the exact distance \(k\), using at most \(4^d\operatorname{poly}(n)=\exp(O(k))\operatorname{poly}(n)\) time. The integer \(j\) above lower bounds the optimum and permits early termination. From here on take \(y^0\) to be this refined cut and \(F\) the set of discrepancies. Its size \(d\) is now exactly \(k\). The same physical estimates also hold if one skips refinement and uses the original rounded residual. [Endpoint fixing on a balanced exterior](reweighting-clauses-to-recover-consistent-pairs.md#positive-slack-and-the-number-of-violated-edges)

An exact parameterized alternative replaces each requested even parity by a private length-two path of inequality edges and each odd parity by a private length-three path. For fixed parent colors its minimum number of uncut edges is exactly the parity mismatch. Private interiors are disjoint, so the minimum number of edge deletions making the entire graph bipartite is \(k\). A deletion witness gives a parent coloring with at most \(k\) erroneous observations. The Edge Bipartization algorithm of Marcin Pilipczuk, Michał Pilipczuk and Marcin Wrochna takes \(O(1.977^k n' m')\) decision time on the subdivided graph. Standard edge-by-edge self-reduction also recovers a witness with a polynomial factor. This permits \(d=k\) in the physical estimates when using that external decoder. The initial rational rounding runs in polynomial time for every \(k\). [Edge Bipartization Faster Than 2ᵏ, IPEC 2016, published 2017](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.IPEC.2016.26)

The family includes genuinely frustrated words at logarithmic distance. On an increasing sequence of prime-side squares of side \(s\), choose \(\lfloor\log_2 n\rfloor\) different horizontal rows for large \(s\). In each row at least one of the two forward horizontal shifts is nonzero and generates a full cycle of length \(s\). Reverse one edge observation of each chosen cycle starting from the zero-offset, all-zero cut. Their disjoint odd syndromes give a matching lower bound on the number of errors of every parent word, and the original zero word attains it.

## Transporting a complete microscopic configuration

Let \(W_y(z)\) be the original integer mass of a configuration obeying \(y\). For a draw obeying \(y^0\), toggle just the outputs of \(F\). The map \(T\) fixes parents, selectors, private gate bits, rewards, every private endpoint and all spacer interiors, and is a bijection of the two clamped spaces. At a changed control \(b\) the private table entry is a field times \(341+\mathbf1\{u=bv\}\). The field cancels, so each changed entry contributes a ratio between \(341/342\) and \(342/341\).

At a changed output its pin can change one control type. For each of the four private gate bits, at most one of its row clauses was false before the flip and at most one is false afterwards. Thus at most eight guard control types can change. Its parent tail stays fixed. With \(a\) repetitions per type the exact pointwise envelope is
\[
 B^{-1}\le R(z)=W_y(Tz)/W_{y^0}(z)\le B,\qquad
 B=(342/341)^{9ad}.
 \tag{1}
\]
Both endpoints are attained. Set the relevant selectors to zero and all four gate helpers per changed packet to one. The pin and two guard types per helper change. On a changed letter set its right color to one, and its left color to the new control value to attain the upper ratio, or to the old value to attain the lower ratio. Every private pair has its own endpoints and all intervening spacer weights are positive. Hence these choices coexist on every ordering, also across distinct changed packets. Untouched controls and all spacers cancel.

Generate \(z\) with the exact full sampler at \(y^0\) and accept \(Tz\) with the rational probability \(R(z)/B\). The acceptance probability is \(Z_y/(BZ_{y^0})\ge B^{-2}\), where \(Z\) denotes the complete unnormalized mass. The accepted law is exactly \(\pi_y\). Each attempt has uniform expected polynomial bit cost at the original strengths. Before rejection the transported proposal already has maximum target likelihood ratio and relative second moment at most \(B^2\). The identity \(Z_y=Z_{y^0}\mathbb E R\) also gives a randomized relative count. [Full reference generator](full-physical-sampling-at-a-consistent-xor-expander-cut.md#full-normalization-and-exact-generation)

The optimal acceptance of this specific full output toggle is now bounded between $e^{-ad/32}$ and $e^{-ad/45}$ at all original strengths. Even supplying a nearest reference cut gives superpolynomial cost for a superlogarithmic number of errors. [Integrated mean and full second moment](acceptance-and-second-moment-of-microscopic-xor-flips.md)

## Deterministic relative evaluation with signed coefficients

Use homogeneous parent references \(0\) passively and \(h,\bar h\) actively. Compute all three empty prefactors \(E_i\) from the **actual** observations \(y\), including the wrong-output factors on \(F\). In all local selector ratios and open-spacer expectations use the actual narrowed work tables. In the auxiliary active gas continue to use the parent defect factor \(t^{|\partial D|}\) for a parent flip set \(D\), with \(t=2\lambda/(1+\lambda^2)\) and \(\lambda=(2559/2560)^a\). The exact parent factor relative to the actual active prefactor is
\[
 t^{|F\triangle\partial D|-|F|}
 =t^{|\partial D|}\, w(D),\qquad
 w(D)=t^{-2|F\cap\partial D|}\in[1,t^{-2d}].
\]
All selector bounds hold pointwise on the narrowed work words. The auxiliary gas therefore retains the consistent case's closed-neighborhood bound \(1/2048\), factorization and evaluable activities. The passive chart already has its correct parent factor. [Component bounds and local caps](full-physical-sampling-at-a-consistent-xor-expander-cut.md#local-contributions-of-changed-parents-selectors-and-spacers)

For \(q_v=\mathbf1\{v\notin D\}\), an active correction edge multiplies the weight by
\[
 1+(t^{-2}-1)(q_u+q_v-2q_uq_v).
\]
Multiply the \(d\) factors and reduce \(q_v^2=q_v\) after each multiplication. The resulting coefficients \(c_A\) are indexed by subsets of at most \(2d\) endpoints. There are at most \(4^d\) of them, and \(\sum_A|c_A|\le[1+4(t^{-2}-1)]^d=:H_d\). For the full auxiliary host \(H\), deleting a set \(A\) of its parent objects forces all those objects vacant and retains every component activity on the induced graph. Linearity gives the corrected gas mass before the canonical majority tests as
\[
      Z_{\mathrm{corr}}=\sum_A c_A Z_{\mathrm{aux}}(H-A).
\]
Each induced mass is at most \(Z_{\mathrm{aux}}(H)\) by positivity. Also \(Z_{\mathrm{corr}}\ge Z_{\mathrm{aux}}(H)\), since \(w\ge1\). Relative error \(\epsilon/(8H_d)\) in each induced mass therefore costs at most \(\epsilon Z_{\mathrm{corr}}/8\) in the signed sum. Interval arithmetic reverses the endpoint order on a negative coefficient. This argument applies to parallel correction factors and to any overlap of their endpoint sets.

The locally capped gas may contain a collection outside the canonical selector or parent majority. The consistent-case proof bounds its auxiliary weight by \(2^{-n}\) times the empty term. Multiplying by \(w\) gives a discarded fraction below \(\delta=t^{-2d}2^{-n}\) in each corrected chart. At \(\epsilon>4\delta\) apply the relative chart bounds, multiply the lower mass by \(1-\delta\), and include the three actual prefactors and the common physical scale. With insertion ratios evaluated to relative width \(\epsilon/(16|H|\sum_A|c_A|)\), the upper/lower ratio is at most \((1+\epsilon/8)/[(1-\epsilon/8)(1-\epsilon/4)]\le1+\epsilon\) for \(0<\epsilon\le1\). At finer precision \(2^n\le4t^{-2d}/\epsilon\), so direct enumeration of \(2^{O(n)}\) Boolean words with a three-color trace also meets the stated runtime. The unobserved normalizer, the fixed-parent observed mass, and the literal weight of a supplied complete atom give the claimed scores by division. [Free and fixed-parent scores](sampling-the-printed-xor-expander-at-original-strengths.md)

Both gauge events used against independent parents survive the observation errors. Equation (1) bounds the change of each normalized event probability under the bijection by a factor \(B^2\). Each parent gauge of the recovered reference thus has conditioned probability at least \(e^{-n/256}/(3B^2)\). Any single product law on the parents has full relative second moment at least \(2^{n+1} e^{-n/128}/(9B^4)\). Rejection from the free-output law still costs at least \(2^n e^{-n/256}/(3B)\) draws in expectation. Both costs are exponential when \(k=O(\log n)\). The arbitrary output word on an unrestricted frustrated source and the general SAT-center construction remain open. [Two-gauge event proof](full-physical-sampling-at-a-consistent-xor-expander-cut.md#rejection-and-independent-parent-proposals)

The checker compares the rational decoder with exact optima on 320 signings, including 83 where its rounded word has strictly larger loss. Endpoint refinement attains the exact optimum on all 320 signings and a distance-five prime square. It checks 40 frustrated physical coefficients by direct matrix subtraction, both extreme ratios at dispersed printed letters, 26 full microscopic bijections and 12 accepted full draws on incompatible parallel outputs. The small high-temperature reference in the last test uses directly enumerated parent weights. Tests of signed cancellation include odds \(2^{-95}\), repeated edges and prescribed relative widths. [Implementation](../experiments/logarithmic_errors_in_xor_cut.py) · [Reproducer](../experiments/check_logarithmic_errors_in_xor_cut.py)

    python3 -B experiments/check_logarithmic_errors_in_xor_cut.py
