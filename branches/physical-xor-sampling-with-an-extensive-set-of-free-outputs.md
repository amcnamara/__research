# Physical XOR sampling with an extensive set of free outputs

On the single-copy Margulis XOR graph \(G\), observe a consistent word on a subgraph \(H\), leaving \(f\) other output bits and all parents free. Suppose each missing edge has a path of at most three retained edges between its endpoints and the replacement paths are edge-disjoint. At every original fixed compiler strength and arbitrary private-edge order, the full conditioned physical law has an exact expected-polynomial-bit-time sampler and deterministic fully polynomial relative scores for its mass, observation probability, full parent words and complete atoms. The algorithm reads the printed observations alone. A supplied certificate of edge-disjoint retained paths also suffices at arbitrary path lengths.

A polynomial-time packing produces such a mask with \(f\ge n/32\) for every Margulis square of side at least six, where \(n\) is its number of parents. All \(2^f\) completions have positive physical mass. At fixed strength any polynomial-size list of full output words has exponentially small mass on this family. [Complete-cut reference](full-physical-sampling-at-a-consistent-xor-expander-cut.md) · [Microscopic output-flip bound](conditioning-the-xor-expander-near-a-cut.md#transporting-a-complete-microscopic-configuration)

## Recognizing the observed graph

Keep each parallel output as a separate edge occurrence. For any vertex set \(D\), a missing edge crossing \(D\) has at least one crossing retained edge on its replacement path. Distinct missing edges use separate retained occurrences, so
\[
 |\partial_H D|\ge |\partial_G D|/2 > |D|/5
 \qquad (0<|D|\le n/2).
 \tag{1}
\]
This proves connectivity and gives the bound for any supplied disjoint paths. Such a certificate can be verified by walking the named output occurrences and testing that none is reused.

For paths of length at most three, telescoping and Cauchy–Schwarz give \((x_u-x_v)^2\le3\sum_{ab\in P_{uv}}(x_a-x_b)^2\). Summing over disjoint paths proves \(L_G\preceq4L_H\). Since \(G\) has nonconstant Laplacian gap greater than \(4/5\), \(H\) has gap greater than \(1/5\). From the printed mask alone test positive definiteness of \(5L_H-I+\mathbf1\mathbf1^\top\) by integer fraction-free elimination. On constants its eigenvalue is \(n-1\). This recognizes every promised three-step mask and can accept additional masks. For example on the four-parent square, a retained spanning path of three edges passes the spectral test although the five missing edges cannot have disjoint nonempty paths. The certified gap gives \(|\partial_H D|\ge |D|(1-|D|/n)/5\ge |D|/10\) throughout the smaller half. Propagate the observed signed parities along a retained tree and check every other observed occurrence to obtain \(g,\bar g\). [Original graph, spectral gap and rational elimination](full-physical-sampling-at-a-consistent-xor-expander-cut.md#recovering-the-two-active-assignments)

Write the parent vertices as \((x,y)\) modulo \(s\), with \(n=s^2\). Two horizontal forward generators on row \(y\) translate \(x\) by \(a_y=2y\) and \(b_y=2y+1\). The four translates \(x,x+a_y,x+b_y,x+a_y+b_y\) are distinct when \(a_y,b_y,a_y+b_y\) are nonzero. On an odd side there are at most three exceptional rows. On an even side only the two solutions of \(2y=0\) are exceptional. There are at least \(s(s-3)\) eligible starting vertices. Pack vertex-disjoint four-cycles greedily, erase one edge in each, and retain the other three as its detour. The implementation enumerates neighbors of printed edge endpoints, so it also works after relabeling. A maximal packing meets every eligible translated square. Each vertex belongs to at most four such squares counted by starting vertex. Thus each selected four-cycle covers at most 16 starts, and the number of erased edges is at least \(s(s-3)/16\ge n/32\) for \(s\ge6\).

## Integrating each unobserved edge

Let \(\lambda=(2559/2560)^a\le2^{-96}\), \(t=2\lambda/(1+\lambda^2)\), and \(A=(1+\lambda)^3(1+\lambda^2)\). With active homogeneous selectors, an observed correct output contributes \(A\) and a wrong one \(At\). Summing both choices at a free edge gives \(A(1+t)\), independent of its parents. In the passive sector the two outputs have weights \(A,A\lambda\), so a free edge gives \(A(1+\lambda)\). For \(q\) observed one-bits, \(N\) selectors and \(f\) free outputs, the empty chart prefactors therefore obey
\[
 E_1=E_2=E,\qquad \frac{E_0}{E}
 =\left(\frac{1+\lambda}{2}\right)^N\lambda^q
   \left(\frac{1+\lambda}{1+t}\right)^f\le1 .
\]
Here the active reference parents are \(g,\bar g\), the passive parents are zero, and the common physical scale is omitted.

For parent flips \(D\), the active homogeneous ratio is \(t^{|\partial_H D|}\). Under (1) its per-parent envelope is \(2^{-19}\). In automatic spectral mode it is \(t^{1/10}\le2^{-9.5}<1/720\), using \(720^2<2^{19}\). The passive factor stays \(\lambda^{|D|}\). In the physical selector ratios and marked-spacer expectations the changed parents are supplied to each touched group. Sum the 32 allowed work words of every free packet and the 16 allowed words of every observed one. All parent-zone incidences of free packets are retained. A free homogeneous sum is parent independent, while a marked group with a free output can still read both parents. With conditioned parent values that packet draws its actual output, private helpers and endpoint colors jointly. [Physical marked coefficient and deterministic baselines](full-physical-sampling-at-a-consistent-xor-expander-cut.md#local-contributions-of-changed-parents-selectors-and-spacers)

The positive component expansion factors on the full physical host of the consistent-cut theorem. Only retained source edges contribute to the parent boundary, and all source edges are available as host adjacencies. The selector and spacer rates stay \(\lambda\) and \(\theta=3/(1024^{K+1}-1)\). Even using the implemented dyadic parent envelope \(2^{-9}\) at the weakest legal strengths, the closed-neighborhood rate is at most
\[
 9\,2^{-9}+41\,2^{-96}+(338+2/96)\,\frac7{4800\cdot1024}<1/32 .
\]
The original threshold is \(1/8\). Computing small-component coefficients changes only the constant number of local work words. Large-component births use the retained boundary in their parent thinning coin and sample complete free-packet words before testing opened spacers.

For \(M\) private pairs, the original estimates \(M\theta< .01N/1024\) and \(N\le256n\) give an upper bound on the sum of all envelopes in units of an empty chart,
\[
 \mathcal B=(1+\lambda)^N(1+\theta)^M(1+1/720)^n
 \le \exp\!\left[n(256\,2^{-96}+.01\cdot256/1024+1/720)\right]< e^{n/256}.
\]
Use the analytic \(1/720\) upper bound on the actual active components even when the birth proposal uses the coarser dyadic rate. The discarded selector and parent majorities cost at most \(\mathcal B(2^N\lambda^{N/2}+2^n(1/720)^{n/2})<2^{-n}\) relative to the empty chart. Consequently the insertion recursion, exact choice among three charts, canonical ties and microscopic completion apply at the original fixed strengths. The finer-than-\(4\,2^{-n}\) precision fallback can still enumerate every Boolean word and trace the three-state ring in time polynomial in inverse precision. The free-output normalizer gives the observed probability by division. Each further pin consistent with the recovered cut retains the same guarantee, since adding observed edges cannot reduce their Laplacian gap or cut boundaries. [Normalization, exact sampling and bit costs](full-physical-sampling-at-a-consistent-xor-expander-cut.md#full-normalization-and-exact-generation)

## What a free output can reveal

On a four-cycle with three successive outputs observed, the homogeneous active sector yields a direct control. The three conditioned edge differences relative to their specified parities have independent error bits of probability \(p=t/(1+t)\), with the first parent fair. At the remaining edge the output error relative to its actual parents is also an independent bit of probability \(p\). Relative to the parity predicted by the three observations, the free output is therefore wrong with probability \([1-(1-2p)^4]/2\). This exceeds the error \(p\) obtained by freezing the parents at either exactly recovered gauge.

In the complete physical law condition on everything except the erased output bits, including the actual gate helpers and all colors. Distinct outputs occur in separate private groups, so their remaining bits are independent at this conditioning. The one-output flip changes at most \(9a\) private controls and leaves all spacers fixed. The conditional odds for either bit are bounded above by \(R=(342/341)^{9a}\). Hence any fixed word on the \(f\) free outputs has mass at most \([R/(1+R)]^f\), also after averaging the other variables. A list of \(\ell\) words has mass at most \(\ell[R/(1+R)]^f\). A full proposal spending at most \(\eta\) outside that list has second moment at least \((1-\ell[R/(1+R)]^f)_+^2/\eta\). This bound uses a list fixed by the observed input.

Each recovered parent gauge still has probability at least \(e^{-n/256}/3\) from its active empty term. The two gauge events yield full relative second moment at least \(2^{n+1}e^{-n/128}/9\) for any single product parent law with arbitrary completion. The unobserved homogeneous active term summed over parents and all outputs is \(2^n(1+t)^{|E(H)|}\) times the active empty term for the partial word. Rejection from the unrestricted physical law therefore takes at least \(2^n e^{-n/256}(1+t)^{|E(H)|}/3\) draws in expectation.

The reproducer checks 18 shuffled masks, 287 erased edges, 132,512 cut inequalities, 152 packet restrictions, 10,705 literal controls and 90 mixed-support factorizations. Exact traces check 40 physical coefficients involving free and observed outputs. It also checks the four-cycle identity at 24 settings and scores eight original and eight strengthened-table complete draws. At the original short-repeat control it uses explicitly enumerated parent masses and observes both values of the free output. The strengthened finite control runs the whole three-chart sampler. [Sampler and certificate](../experiments/partial_observations_on_xor_expanders.py) · [Reproducer](../experiments/check_partial_observations_on_xor_expanders.py)

    python3 -B experiments/check_partial_observations_on_xor_expanders.py
