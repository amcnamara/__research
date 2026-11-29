# Conditional full sampling on decoded balanced vote layers

On the good balanced vote layers, arbitrary values on \(r=O(\log s)\) named **microscopic** bits admit an exact conditional full draw and a deterministic relative count of the absolute pinned partition. Both algorithms accept the shuffled, signed print on either original five-row encoding at \(t=2^{-256}\). They also cover extensive evidence when each remaining component has few relevant sites. The shared anchor may itself be free, even when private observations in different components favor different anchor values. [Unconditioned theorem and source promise](full-native-sampling-on-decoded-balanced-vote-layers.md) · [Named input and sampling API](../experiments/conditioning_decoded_vote_layers.py)

Use \(n\) for sites per shore, \(s=Dn\) for source clauses and \(N=3n\) for raw sites. The original sufficiently large \(D\) is fixed. Recover the four even translates \(G\) of a witness from the printed input. Write \(H(y)\) for the native weight at raw word \(y\) after summing all private variables with either fixed anchor. The raw interaction graph joins sites sharing a source clause.

Let \(P\) be the pinned raw sites and \(U\) the distinct **unpinned** raw sites in rows with a pinned private bit other than the closing pad. Anchor and pad pins are allowed in any number here. Define \(w\) as the largest component size after deleting \(P\), taking zero for an empty host. Start with \(p=|P|+|U|\). For each \(g\in G\), delete the set \(A_g\) of pinned raw sites whose values agree with \(g\). Write \(B_g=P\setminus A_g\). If every remaining component \(C\) satisfies
\[
  2|C\cap(g\oplus h)|\le |g\oplus h| \qquad (h\in G),
  \tag{1}
\]
also minimize \(p\) against \(\max_C |C\cap(B_g\cup U)|\). Here \(g\oplus h\) denotes the set of coordinates on which the centers differ. These quantities are computable by graph searches. The work bounds are
\[
 \begin{aligned}
   &2^{O_D(\min\{p,w\})}\operatorname{poly}_D(s)
       &&\text{in expectation for an exact conditional draw},\\
   &2^{O_D(\min\{p,w\})}\operatorname{poly}_D(s,1/\epsilon)
       &&\text{for a deterministic interval }0<L\le Z_{\rm pin}\le U'\le(1+\epsilon)L .
 \end{aligned}
\]
Polynomial input factors include the bit lengths of the received names and the rational tolerance \(0<\epsilon\le1\). The promise is the same good-scope nearest-center loss inequality as in the unpinned theorem. Fixed-temperature weights are positive, so all consistent pin dictionaries define conditional laws. The sampler has full reverse second moment one on their support.

## When one chart represents the entire pin event

A chart for \(g\) admits a connected defect \(S\) exactly when \(g\) is among the nearest centers to \(g\oplus S\). Equivalently \(2|S\cap(g\oplus h)|\le |g\oplus h|\) for every \(h\). These inequalities are hereditary under deleting sites. At pinned agreement sites a defect is forbidden. Removing \(A_g\) from the host therefore implements these pins exactly in the chart. If (1) holds, every connected defect in the remaining host is admitted. Its activity is its true ratio to \(H(g)\). Distinct nonadjacent defects touch disjoint rows, so the full law conditional on the agreements is exactly the product of the induced component gases. Holding additional pins in \(B_g\) only requires their sites to be in the defect support.

Conversely, if a component violates (1), flip the entire remaining host from \(g\). This word satisfies every pin in \(P\), including every prescribed mismatch. The violating component appears as a complete connected defect, so the chart omits that word. Thus (1) is necessary and sufficient for this single chart to cover the whole raw pin fiber. The condition concerns the same chart after restricting it to the prescribed values. With private observations every raw completion still has positive weight. [Raw component and chart routines](../experiments/conditional_vote_chart_counts.py)

For example, pin half of each shore to a decoded center. Any pair of shores has only \(n\) free sites altogether, and distinct centers differ precisely on two full shores. This satisfies (1) while leaving \(3n/2\) sites free. At the opposite extreme, arbitrary pins on two whole shores leave only isolated raw sites, so \(w\le1\). All private observations then permit an exact rational count and an exact full draw in polynomial time by conditioning on the one shared anchor.

## Pricing forced raw defects

Let \(h_j\) be the exact one-row weight for \(j\) true source literals, including its free pad at a fixed anchor, and \(R=\max_{0\le j<3}\max(h_j/h_{j+1},h_{j+1}/h_j)\le 8/t\). Changing one raw bit affects at most \(D\) rows. Even with the other sites specified arbitrarily, either value has conditional probability at least \(\beta=(1+R^D)^{-1}>0\). Averaging this pointwise bound and multiplying sequentially gives probability at least \(\beta^b\) for any further \(b\) raw observations. The implementation uses a dyadic floor \(0<\widehat\beta\le\beta\) computed from the adjacent row odds. Both are fixed at fixed \(D\). Conversely the probability of any prescribed \(m\) raw pins under unconditioned sampling is at most \((1-\beta)^m\). Plain rejection from the unconditioned law therefore costs exponentially many attempts on the extensive half-shore example at fixed \(D\).

To count a raw fiber in a covered component, first delete any newly pinned agreement sites. Write \(F\) for the forced defect sites in the resulting host \(K\). Using \(\Xi_g(K)\) for its gas partition, the mass in gas units is exactly
\[
      \sum_{T\subseteq F}(-1)^{|T|}\Xi_g(K\setminus T).
\]
Deletion preserves the physical factorization and the activity bounds. Every unsigned term is at most \(\Xi_g(K)\); the pinned mass is at least \(\beta^{|F|}\Xi_g(K)\). Price each unsigned term by the deterministic insertion-ratio bounds on the induced host. Relative accuracy \(\eta=O(\epsilon\beta^{|F|}/2^{|F|})\) suffices for the signed sum. The code tightens interval arithmetic until the requested ratio is certified, subtracting upper endpoints in negative terms for a lower bound. If deletion separates components, multiply their positive local enclosures. With \(m\) factors, width \(\epsilon/(2m)\) at each gives product ratio at most \(\exp(\epsilon/2)\le1+\epsilon\). An exact raw draw on a covered component may reject its gas until the local forced sites appear, independently in each component.

If no chart covers the raw fiber, apply the signed sum to each of the four charts with its own matching sites removed. The combined admitted mass may contain excess copies. The earlier tail argument bounds their total mass, for any pins, by \(\delta S_0\), where \(S_0=\sum_g H(g)\) and \(\delta=2^{-(7D-3)n}\). Each excess copy has at least \(n\) defect sites and costs at most \(2^{-7Dn}H(g)\); there are at most \(2^{3n}\) words per chart. The exact raw pinned mass is at least \(\beta^{|P|}S_0\), since the unrestricted partition is at least \(S_0\). Subtract the excess allowance from the lower endpoint and retain the upper endpoint. If the implementation takes its excess-mass fallback, then \(4\delta>\epsilon\widehat\beta^{|P|}\). In this regime \(N=O_D(|P|+\log(1/\epsilon))\), and direct enumeration is affordable. Otherwise the effect of the excess is at most a quarter of the requested relative width using the mass floor (or a stronger explicitly computed floor). The unsigned total before cancellation is at most \(2^{|P|}(1+\delta)\) times the unrestricted partition. Tightening the gas accuracy therefore costs \(2^{O_D(|P|)}\operatorname{poly}_D(s,1/\epsilon)\). The shared anchor contributes a factor of two to this raw-only count.

## Reducing named private evidence to local tables

The signed reprint supplies a bijection from canonical names to the received names, including sign changes. Each of the three-step row paths has nine nonpad private bits on the bare printer and twelve on the decorated one. At a fixed anchor, source triple and closing pad, enumerate these constant-size words at their literal \(t^{\rm loss}\) weights. Restrict the sum to the observed values and divide by the unrestricted sum to obtain \(L_{e,a}\), the conditional probability of the nonpad observations on row \(e\). The pad is independent and fair even with the other path bits fixed. These tables depend only on the three literal values of the row and the one common anchor \(a\). Sampling one of the compatible words at its original weight restores the exact local conditional. [Printed rows and literal weights](../experiments/check_sat_loss_at_five_row_junctions.py)

With \(d\) pad pins and allowed anchor set \(I\subseteq\{0,1\}\), the absolute pinned partition is
\[
   2^{-d}\sum_{a\in I}\ \sum_{y:\,y_P={\rm pins}}
             H(y)\prod_{e\ {\rm observed}}L_{e,a}(y).
   \tag{2}
\]
For the general small-evidence bound, enumerate the \(2^{|U|}\) assignments on \(U\). Their coefficients in (2) are positive and known. Use the raw interval for each extension of \(P\); divide its two-anchor partition by two before weighting. Summing the intervals preserves relative width. For drawing, let \(L(y)=\sum_{a\in I}\prod_e L_{e,a}(y)\) and find its maximum over the extensions on \(U\). Draw the unconditioned raw law, check \(P\), and accept with probability \(L(y)/\max L\). A maximizing extension together with the pins has mass at least \(\beta^{|P|+|U|}\), so tiny absolute private probabilities create no separate rejection cost. For an accepted word, choose the anchor at its posterior weights in (2), restore each observed row conditionally, and set the fair pads as specified. Since \(|P|+|U|\le3r\), logarithmically many arbitrary named pins are covered.

## Private observations distributed across many components

Suppose \(g\) passes (1). At a fixed anchor, group each nonconstant observation table with the component containing its unpinned raw inputs. A source clause cannot touch two such components. Tables involving only pinned source sites contribute a known scalar. In component \(C\), write \(B_C=B_g\cap C\), \(U_C=U\cap C\), and \(T_{C,a}\) for its product of local likelihoods on the bits \(\xi\) at \(U_C\), evaluated with all raw pins in place. The local normalizer is
\[
       Z_{C,a}=\sum_\xi T_{C,a}(\xi)\,
               \Xi_C(B_C\text{ forced},\,U_C=\xi).
\]
This is a positive sum of the previous signed gas counts with at most \(|B_C|+|U_C|\) charged sites. Multiplying local intervals with the center prefactor \(H(g)\), the fixed scalars and the pad factor, and **then** summing the allowed anchor values gives (2). Summing an independent anchor at every component can give the wrong partition.

To draw a component with a specified positive table \(T\) at its exposed bits, sample the original induced gas, require \(B_C\), and accept with probability \(T(\xi)/\max T\). Any maximizing extension with \(B_C\) has probability at least \(\beta^{|B_C|+|U_C|}\). This holds for every positive intermediate likelihood as well as the original endpoints. Small parts may instead enumerate their compatible raw words, including their exact normalizers.

For a free anchor the two weights involve products of unknown component normalizers. Normalize every local table by its maximum and carry the known scales separately. Join the two lists of normalized tables by the bidirectional clipped annealed bridge, changing one component at a time. For a step changing \(A\) to \(A'\) at \(C\), draw fresh bits from that component tilted by \(A\); the other components cancel in the step quotient \(A'(\xi)/A(\xi)\). The implementation uses binary likelihood clipping followed by linear interpolation. There are polynomially many steps in \(s\): positive row probabilities have \(O(1)\)-bit log range at the fixed printer strength, and each observation belongs to one component. Exact rational products have polynomial bit length. The previous path reversal and overlap bounds give detailed balance \(Z_0 a_{01}=Z_1 a_{10}\) and \(\max(a_{01},a_{10})\ge7/8\) for the two total anchor weights including their scales. Propose a target anchor uniformly and run its **incoming** acceptance test from the other anchor. Repeat until acceptance. The probability of returning one is \(a_{01}/(a_{01}+a_{10})=Z_1/(Z_0+Z_1)\), in at most \(16/7\) expected attempts. Draw fresh tilted component words at that one selected anchor and restore all private names. Known constant shape ratios can be handled exactly. [Annealed balance and overlap](common-target-coupling-for-winding-sectors.md#short-blocks-for-the-native-annealed-bridge) · [Component and anchor implementation](../experiments/vote_evidence_anchor_exchange.py)

Finally, for any pins, fixing the anchor and all raw observations leaves independent factors on the components of the raw graph with \(P\) removed. Enumerating each free component at size at most \(w\) gives its exact rational count and sampler even for incompatible center orientations. Sum the two products of component normalizers to obtain the free-anchor count; weight the anchor with those products for a draw. Choosing between this calculation and the best eligible chart (or the four-chart fallback) gives the stated minimum parameter. The decoder, signed reprint, and uniform good-layer gap are still the hypotheses for the chart algorithms. Late spectral repair and the conditional P/BQP objective remain open.

## Calling the sampler on received names

Pass positive variable names and their desired Boolean values from the printed input. The partition interval counts only assignments satisfying the pins, including their native thermal weights.

    law = ConditionalVoteLaw.from_printed(printed_rows)
    word = law.sample_exact(pins=observations)
    lower, upper = law.partition_interval(epsilon, pins=observations)

## Finite checks

Both printers were checked against direct microscopic row sums at fixed source and anchor. Across them the first suite checks 768 literal weights, 42 intervals and 18 full conditional draws. Of all 729 raw pin patterns on a six-site fixture, each printer has 120 with an eligible chart agreeing with all the pins and 609 without one. All 2,916 component-cost and tie comparisons agree with direct selection. The 18-site signed lift exercises a raw-pin draw beyond the small-host branch. On that 480-row fixture three forced flips in separate components cost one site locally; 18 local masses and all eight compatible raw words were checked. A second control computes the clipped acceptances for a 64-step two-component bridge by isolating its extremal tape among \(2^{64}\) possibilities. It checks 20 directed tape replays, two exact anchor races, 24 constant-shape draws and six full conditional draws on a signed physical fixture. Independent per-component anchor averaging differs from the literal count there. [Microscopic and pin-fiber checks](../experiments/check_conditioning_decoded_vote_layers.py) · [Anchor-exchange checks](../experiments/check_vote_evidence_anchor_exchange.py)

    python3 -Bu experiments/check_conditioning_decoded_vote_layers.py
    python3 -Bu experiments/check_vote_evidence_anchor_exchange.py
