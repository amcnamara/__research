# Completing the padded physical ring from its old SAT word

Let \(x\) specify every raw Boolean variable of the original connected gap formula, including any earlier component-connection outputs. Attach the Margulis XOR padding on \(n=\lceil\log_2(M+2)\rceil^2\) new vertices, where \(M\) is the old clause count. Include its packet between the old attachment vertex and a new vertex. For **every** \(x\), at every original fixed compiler strength and every order of the individual private edges, there is an exact expected-polynomial-bit-time sampler for the entire physical law conditional on \(x\). The unnormalized physical mass \(W(x)\) has a deterministic fully polynomial relative approximation scheme. Both statements also hold if the padding is omitted, on the complete original gap image with its Margulis selector square. [Padding construction](local-clean-xor-padding.md) · [Original physical compiler](interior-selector-marginal.md)

The algorithms accept the cyclic signed private controls, the names and values in \(x\), the spacer length and the position of the exceptional demand. Additional pins on any new input vertices are allowed. The returned assignment includes the new vertices and all edge outputs, the old and new clause gates, the selectors, the rewards, and the entire cyclic ternary spin word. In particular the cost bound is uniform in the number of old clauses violated by \(x\).

On compatible layouts the old-word generator can instead target the unpadded ring. A rare correction transfers polynomial second moment and gives pointwise domination when the unpadded draw is exact. [Comparing the two marginals](comparing-the-old-word-before-and-after-xor-padding.md)

## The two reference weights

Write \(N\) for the selector count, \(a\) for the body repetition and \(\lambda=(2559/2560)^a\). Close every spacer in the expansion and fix all selectors to \(b\). In one old clause let \(l\) be the truth of its first literal at \(x\) and \(v\) the disjunction of its two remaining literals. For a gate bit \(s\) there are exactly \({\bf1}[s\ne b(1-l)]+{\bf1}[s=1,\ v=0]\) failed rows. Summing its two possible values gives
\[
 G_b(l,v)=
 \begin{cases}
 1+\lambda&v=1,\\
 1+\lambda^2&v=0,\ b(1-l)=0,\\
 2\lambda&v=0,\ b(1-l)=1 .
 \end{cases}
\]
Thus even a failed old clause has a positive, exactly computed reference weight. All uses of an old raw variable read its given value.

For each new packet at fixed parents, three tails are true and each contributes \(1+\lambda\). The fourth gives \(1+\lambda^2\) at the correct active output and \(2\lambda\) at the incorrect output. In the passive sector this tail contributes \(1+\lambda^2\) for either output, whose pin has weights \(1,\lambda\). Summing both outputs gives \(U_1=(1+\lambda)^5\) and \(U_0=(1+\lambda)^4(1+\lambda^2)\). These identities hold for both values of the old input in the crossing packet. Write \(e\) for the total number of new packets, \(u\) for the additional new input pins and \(f\) for the number of free new vertices. Put \(A_1=2,\ A_0=1+\lambda\). After dividing out the common private-edge scales, the homogeneous reference is
\[
 E_b=A_b^{N+f}\lambda^{(1-b)(|x|+|u|)}
          U_b^e\prod_{C\ {\rm old}} G_b(l_C,v_C).
 \tag{1}
\]
Here vertical bars on words count ones. The new free vertices have independent reference bits, fair at \(b=1\) and of one-probability \(\lambda/(1+\lambda)\) at \(b=0\). Multiplying (1) by \((5\cdot1024)^{P-1}(3\cdot1024)\) restores the isolated private-edge weights for \(P\) letters, including the single neutral probe. The references and their ratio have polynomial bit length.

## Dependence after opening spacers

Integrate the right spin of each private pair with its following length-\(K\) spacer. Up to the scalar \((1024^{K+1}-1)/(3\cdot1024)\) per letter, its factor is \(H_c(z)[1+\theta f_j(c,z,z')]\), with \(\theta=3/(1024^{K+1}-1)<\kappa/1024\) and \(\kappa=3/(1024^K-1)\). Here \(H_c\) is the private matrix's left row sum. At a false control \(f_j=1/3\). At a true control it is the indicator of the printed shift between consecutive left spins. This is an entrywise identity at the exceptional spacer as well. [Transfer identity](obtaining-the-physical-parents-on-the-printed-xor-path.md)

Group each old clause's \(5a\) letters together, each new output with its four gates and pin, and each reward with its own repetitions. Use individual groups for raw-pin and selector-equality letters and for the probe. In the graph of selectors and spacers, join every pair of sites in a group's set of selectors and incident spacers. Also join the sites in all groups that read a common **free** new parent. A fixed old clause's group has one selector and at most \(10a\) spacers, including when its letters are scattered around the entire ring. Fixing the old attachment prevents it from joining the crossing packet to the groups of its old occurrences. Adjacent old and new letters continue to share their physical spacer.

Expand the open-spacer factors in a background \(b\). Hold every parent and work bit fixed. Changing \(s\le N/2\) selectors costs at least \(J|\partial S|-5s\ge s\) isolated violations, using the compiler's expansion condition. Summing the positive work weights preserves the ratio bound \(\lambda^s\), including when (1) contains a product of many factors \(2\lambda\). On averaging over the free parents at reference, disconnected components still use disjoint parent bits, private work and left spins. Consequently components of \(s\) changed selectors and \(t\) opened spacers have activities at most \(\lambda^s\theta^t\). Impose the cap \(s\le N/2\) on each component. The usual majority filter assigns ties to zero and gives every physical configuration its correct chart. In each chart the discarded gas weight relative to its empty support is at most \(2^N\lambda^{N/2}(1+\theta)^P<2^{-N}\). This bound applies separately after multiplication by the actual \(E_b\). [Chart comparison and sampler](sampling-the-printed-xor-expander-at-original-strengths.md)

The parent graph of the new vertices has maximum incidence \(d\le9\), counting parallel outputs and the crossing packet. One free vertex joins at most \(5d+1\) selectors and \((42d+2)a\) spacers. A spacer meets at most four free parents. Before adding their sets the closed neighborhood of any site has at most thirteen selectors and \(\max(84a,(32J+44)a+2)\) spacers. In detail, two adjacent output groups touch at most \(84a\) spacers. At a selector its work group touches at most \(42a\), its reward at most \(2a\), its incident equalities at most \(32Ja\), and the probe at most two. An old clause fits inside the same bounds. Thus the new closed-neighborhood rate is at most
\[
 [4(5d+1)+13]\lambda+
 [4(42d+2)a+\max(84a,(32J+44)a+2)]\theta
 \le 197\,2^{-96}+\frac{1604}{600\cdot1024}<\frac1{300}.
\]
Indeed the original selector square has side \(q\ge4\) and \(4q^2-4q\) nonloop edges. The original condition \((1+\kappa)^{D_0}\le1.01\) with \(D_0\ge P/N\) gives \(aJ\kappa\le1/[800(1-1/q)]\le1/600\). The reward letters also give \(a\kappa\le1/[100(1+6J)]\). Once the parents are fixed, the second-stage rate using the original endpoints is bounded by
\[
 13\,2^{-96}+\frac{\max(84,32J+44+2/96)}{100(1+6J)}<1/8 .
\]
Both estimates use only \(J\ge1,\ a>96\) and the original compiler bounds. The case without padding has an empty set of free parents and the same fixed-parent estimate. [Weighted-neighborhood calculation](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

## Sampling and counting

For a component of size \(r\), enumerate at most \(4r\) free bits and \(2r\) left spins. At each touched group sum its at most 32 work words. This evaluates an activity in \(144^r\operatorname{poly}(L)\) bit time for printed length \(L\). For a large proposed component, draw the free bits from their reference law, thin by the isolated ratio divided by \(\lambda^s\), sample its local work and left spins, and test its \(t\) marked factors. The coin so obtained has probability equal to its activity divided by \(\lambda^s\theta^t\). The weighted insertion recursion and exact two-chart sampler apply with the displayed bounds. The phase race uses the computed \(E_b\). A rare supplied \(x\) is built into both charts. Retain touched parent values from successful trials in occupied components and draw the remaining parents from the reference. The expected decoding work is polynomial by the occupied-component deletion bound. Given these parents, the second stage samples every private group and the spacer interiors with their true endpoint conditionals. [Counting and chart selection](physical-xor-tables-with-the-parents-supplied.md#deterministic-relative-evaluation) · [Parent decoding cost](obtaining-the-physical-parents-on-the-printed-xor-path.md#relative-scoring-and-exact-sampling)

Relative counting multiplies the two chart partition estimates by their respective prefactors, sums them and restores the common physical scale. At relative accuracy below \(4\,2^{-N}\), direct Boolean summation and cyclic three-state transfer cost \(2^{O(N)}\operatorname{poly}(L)\), polynomial in \(1/\epsilon\) in that regime. Ratios also score specified new input pins conditional on \(x\). In the implementation, \(\texttt{decode_clamped_body}\) returns the named full sampler and its stage's \(\texttt{count_interval}\). The four forbidden guard triples recover the sign of the old head, and their tail is evaluated literally. The remaining four-clause output packets recover the new input names, including the old attachment. All letters are restored to their supplied cyclic positions before any weights are computed. [Implementation](../experiments/padded_xor_physical_completion.py)

If a proposal first draws \(x\) from any law \(Q\) and uses this completion, summing the squared likelihood ratio over the conditional variables gives exactly \(C(\pi_{\rm old},Q)\), with infinite cost on missing target support. The same cancellation holds for the maximum likelihood ratio. This locates the entire remaining generation cost in the marginal on the old word. The padded target still has the superpolynomial lower bound against the previously specified decomposable proposals with sparse edits. The construction here draws correlated outputs together with their physical environment. Generating a suitable old word on an unrestricted gap source remains open. [Decomposable proposal bound](local-clean-xor-padding.md)

The checker reproduces 155,760 signed private control evaluations on relabeled padded and unpadded bodies, including repeated literals, and all twelve homogeneous references. It checks 13,574 closed neighborhoods, with degree nine attained. On a one-selector finite control with the exceptional spacer between an old clause tail and a crossing XOR tail, it sums all 1,024 literal Boolean masses for the two old words, verifies twelve marked coefficients and executes eight full draws. The two old words give distinct new-parent probabilities. Even in the homogeneous active sector of this control the two new-parent masses differ after closing the physical ring. The finite tests use short repetitions. The rate bounds above establish the asymptotic cost at the original strengths. [Reproducer](../experiments/check_padded_xor_physical_completion.py)

    python3 -B experiments/check_padded_xor_physical_completion.py
