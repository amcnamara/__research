# Exact full sampling on the rank-one Walsh junctions

The satisfiable signing of the six-regular Walsh expander admits an exact expected-polynomial sampler for every named bit of the cold five-row construction, in both the bare and NAE-decorated versions. Its partition also has deterministic relative counts in time polynomial in the input size and inverse tolerance. The algorithms recover the core groups and signs from the proper source triples under variable relabelings, spin gauges, and clause or literal permutations. They use the original activity \(t=2^{-256}\). The expanding base that defeats affordable cuts is included. The proofs use only its simple six-regular incidence structure. [Source family, finite-temperature identity and prior fair-core obstruction](which-source-cuts-fit-the-nine-bit-junction-budget.md)

## Recovering the factor from the source rows

There are 32 core bits at each of \(n\) vertices and two port bits at each of \(3n\) edges. A port occurs in 1,024 distinct rows, a core bit in 384. At a given port the other two variables form \(K_{32,32}\). Its two shores identify the core groups, and a second port has exactly the same two shores. For each literal \(v\) set \(\sigma_v=1\) if it is positive and \(-1\) otherwise. Put the product of the three literal signs in the port's \(32\)-by-\(32\) array. In the rank-one signing this array has form
\[
                 M_p(x,y)=b_p l_u(x)l_v(y),\qquad b_p,l_u,l_v\in\{-1,1\}.
\]
Fix each shore's first entry of \(l\) to \(+1\). Ratios to the reference row and column now recover the two \(l\)'s, and the reference entry gives \(b_p\). The normalized shore signs agree across incident ports. A spin gauge flips a whole row, column or port sign. Sorting names merely chooses a reference. The implementation checks each reconstructed array, the grouping and degrees, and cancellation of all signed one- and two-variable sums on each edge. In particular a change that preserves every three-sign product can still be detected. These checks suffice even when the original \(i,a\) labels are absent. [Recognition and sampler](../experiments/sampling_the_rank_one_walsh_source.py)

Write \(X_x=(-1)^{\mathrm{bit}_x}\) and \(S_u=\sum_{x\in u}l_u(x)X_x\). For edge \(uv\) with ports \(p,q\) the literal loss satisfies
\[
        8V_{uv}=2048+(b_pX_p+b_qX_q)S_u S_v .
\]
The constant and cubic follow by expanding the eightfold clause-failure indicator and applying the checked cancellations. The four counts of clauses with zero through three true literals are respectively \(V,\ 1536-3V,\ 3V,\ 512-V\) per edge. Let \(H_i\) be the exact native clause weight at \(i\) true literals and write
\[
              A=H_1^3H_3,\qquad R=H_0H_2^3/A,\qquad 0<R<2^{-248}.
\]
The native product on this edge is \(A^{512}R^{V_{uv}}\). If \(i=|S_u|/2,\ j=|S_v|/2\), the four losses are \(256-ij,256,256,256+ij\), with multiplicities retained when \(ij=0\). Summing both ports gives \(A^{512}K(i,j)\), where
\[
                   K(i,j)=R^{256-ij}(1+R^{ij})^2,\qquad 0\le i,j\le16 .
\]
Magnitude \(i\) has multiplicity \(m_i=(2-[i=0])\binom{32}{16-i}\). In particular \(m_{16}=2\). Thus the entire remaining system has a positive 17-state variable per vertex, single-site weights \(m_i\), and edge weights \(K\). The kernel increases in either argument since \(K(i,j)=R^{256}(2+R^{ij}+R^{-ij})\).

## Drawing all magnitudes exactly

Update both endpoints of a uniformly sampled base edge by their joint heat bath. For any exterior magnitudes the weight of a candidate pair \((i,j)\ne(16,16)\) relative to \((16,16)\) is at most
\[
         (2^{31})^2\,4R^{256-ij}\le 2^{64}R^{16}<2^{-3904}.
\]
The two multiplicities contribute at most \(2^{62}\), every exterior edge ratio is at most one, and \(ij\le240\). This bounds even an exterior with all magnitudes zero, for which single-site refreshes see the unbiased binomial law.

Use an independent rejection proposal for this pair conditional. Give the saturated pair weight 1 and each of the other 288 pairs weight \(2^{-32}\). A saturated proposal is accepted with certainty. Accept any other proposal with probability \(2^{32}\) times its exact weight relative to saturation. Retrying yields the target pair conditional, with mean number of proposals at most \(1+288\,2^{-32}\). Each acceptance probability is rational. The implementation can reject using the first random digits when the upper bound settles the comparison.

Read an independent sequence of such edge updates backwards from the desired output, starting with every vertex demanded. If a selected edge misses the demand, skip it. Otherwise record the edge and its first proposal and remove both endpoints from the demand. On a saturated first proposal their value is determined. On a different first proposal add every exterior neighbor of its endpoints, at most ten vertices. Write \(\delta=288/(2^{32}+288)\). Conditional on a relevant edge, expected demand decreases by at least \(1-10\delta>0\). The expected number of recorded updates is at most \(n/(1-10\delta)\) by stopping the drift at the empty demand. Counting all scanned edges, a demand of size \(k\) loses \(2k/n\) endpoints on average before additions. A relevant edge occurs with probability at most \(2k/n\). Hence the expected remaining demand contracts by a factor at most \(1-(2-20\delta)/n\). A geometric tail after \(O(n\log(n+1))\) scans proves the same bound in expectation for the total number of edge choices.

Once no site is demanded, replay the records forwards. On a nonsaturated first proposal all needed neighbors have been determined. Use the specified rejection rule and fresh independent digits for the rest of that local update. These digits are independent of the backward demand record, which used only the first proposals and addresses. To see exactness, start the heat bath in stationarity a deterministic number of updates in the past and use the same random maps. Whenever the backward demand has emptied within those updates, the output agrees for every possible starting configuration. The error probability tends to zero by the contraction, and the stationary-start output has precisely the normalized magnitude law. All local tables have fixed size and rational coefficients of bounded bit length at the given activity.

Given magnitude \(i>0\), choose the sign of \(S_u\) fairly and choose its \(16-i\) minority coordinates uniformly. At \(i=0\) choose the balanced subset once. Apply the recovered \(l_u\) signs. Conditional on these cores, the two original edge bits are independent. Their favorable values have \(b_pX_p=-\operatorname{sign}(S_u S_v)\), with independent error odds \(R^{ij}\); both are fair when \(ij=0\). Finally use the exact conditional path and helper draw given the signed source, including the common retained anchor and every closing pad. This produces the full printed Gibbs law, with reverse second moment one. [Native path completion](../experiments/winding_at_signed_five_row_junctions.py)

## Relative counts from unsaturated vertices

Normalize at magnitudes 16 everywhere. The exact support of smaller magnitudes decomposes into connected components that cannot share a base edge. For a connected support \(C\), sum over its \(16^{|C|}\) smaller magnitudes, multiplying the single-site and all incident edge factors relative to saturation. All neighbors outside \(C\) have magnitude 16 in this ratio. Component weights multiply across nonadjacent supports.

An edge with one smaller endpoint loses at least 16 units of \(ij\), and an edge with two loses at least 31. Thus it loses at least \(31/2\) per smaller endpoint. Summing over six incidences per vertex costs \(93|C|\) powers of \(R\). The remaining factor on each incident edge costs at most 4 and there are at most \(6|C|\) such edges. Summing all single-site multiplicities relative to \(m_{16}\) costs at most \(2^{31|C|}\). The activity therefore satisfies
\[
                  0\le w(C)\le(2^{43}R^{93})^{|C|}<2^{-23021|C|}.
\]
The full partition is
\[
       2^{s+1+n} A^{s/4} K(16,16)^{3n}\,\Xi,\qquad s=6144n ,
\]
where \(\Xi\) sums products of activities over pairwise nonadjacent connected sets. The first \(s+1\) binary exponents account for the closing pads and anchor in the native contraction. This counts all named bits including the orientations of saturated cores and the two edge ports.

The project's deterministic recursion for insertion ratios on a host of degree at most 64 needs only \(w(C)\le2^{-28|C|}\). Its absolute error at budget \(b\) is at most \(2^{-26-14b}\) for each ratio, all true ratios being at least one. Choose \(4n2^{-26-14b}\le\epsilon\) for \(0<\epsilon\le1\). The ratio of the product bounds is at most \(\exp(\epsilon/2)\le1+\epsilon\). Exact evaluation of a \(k\)-site weight takes \(16^k\operatorname{poly}(k)\) bit operations up to fixed constants. The number of recursive calls and the work at \(b=O(\log(n/\epsilon))\) are polynomial in \(n,1/\epsilon\). For \(n2^{-20000}\le\epsilon/2\), one can use \(1\le\Xi\le(1+2^{-20000})^n\le1+\epsilon\) directly by summing over supports. The routine returns exact rational prefactors in factored form and a rational bracket for the remaining multiplier. [Insertion recursion and its error bound](exact-chart-choice-from-small-insertion-ratios.md)

## Checks

The checker scores all 1,156 choices of two ports and the 17-by-17 endpoint magnitudes against the actual 2,048 source rows on an edge. It compares 867 kernel sums and 867 conditional probabilities, exercises both outcomes of a nonsaturated rejection proposal, checks all 4,913 magnitude words on a short path, and compares three gas partition brackets against their exact sum. On a shuffled, independently gauged eight-vertex source it recovers all 49,152 clauses, rejects the Walsh-NO frame and two malformed sign frames, and forces a nonsaturated backward proposal. The sampled full bare and decorated words have 491,825 and 639,281 named bits. Both scored zero on the literal path loss in the recorded draws. The perfect sampling proof also covers the positive probabilities of nonperfect words. The Walsh-NO full law and the unrestricted junction counting objective remain open. [Reproducible checker](../experiments/check_sampling_the_rank_one_walsh_source.py)

## Recovering the source from the microscopic clause list

The sampler also accepts only the final signed \(19s\)- or \(25s\)-row formula. It can handle arbitrary permutations and independent Boolean complements of **all** named variables, permutations of literal positions in each row, and arbitrary row order. The source names, the common anchor, the clause paths, and the choice of decoration can all be recovered on this promised family. The second round of recovery then applies the signed-rectangle and cancellation checks above.

In each packet the fresh helper \(z\) occurs once. Its row contains the path right bit \(r\) of occurrence three and the source variable of occurrence greater than three. This identifies the signed source literal and the two private signs. The other two rows containing \(r\) identify the unordered pair of neighboring path vertices. The two canonical path literals have sign product minus one in both rows. Their observed product specifies the relative gauges of the two vertices. Recording one such pair per \(r\) leaves a subdivided star. The unique path vertex of degree greater than two is the anchor. Each arm now has a unique traversal from the anchor through its three occurrences. The ends are joined back to the anchor by a degree-four closing pad. An optional degree-two variable in the signed NAE pair identifies its decoration on that path edge. Its gauge relative to a path endpoint comes from the fact that their canonical signs agree in each NAE row.

Choose the anchor gauge arbitrarily and propagate the relative path signs down each arm. The closing pad can use either gauge because its two polarities are both printed. Choose any order of arms and build a signed bijection to the input names. Before accepting the recovered roles, reprint each source clause, map every microscopic row by this bijection, and compare the **entire** multiset with the input. Thus each Boolean word and its image have exactly the same printed energy, including nonminimal helper settings. The checks and translation take polynomial time and space in the literal input. The source sampler followed by this bijection returns words on the original microscopic names. [Native reconstruction](../experiments/recovering_signed_five_row_paths.py)

On eight small shuffled formulas the checker recovered 1,232 microscopic rows, verified 512 random full-word energy equalities and rejected 16 malformed closures or duplicate rows. On the eight-vertex Walsh base it recovered the source and drew a full sample directly from 933,888 shuffled and gauged bare rows and from 1,228,800 decorated rows. The draws returned 491,825 and 639,281 original bits respectively and scored zero against each received row list. [Complete printed-input replay](../experiments/check_recovering_signed_five_row_paths.py)
