# Independent-set sampling at the original planar SAT ground energy

**Theorem.** On a fixed family of zero-field even cubic prism prints, feasible unary or binary parity observations of *individual logical spins* can impose the uniform independent-set distribution of an arbitrary input graph on the original ground words. Both the original and measured floors are \(-5M-h/2\), where \(M,h\) are the numbers of old prism edges and sites. Each displayed equation uses at most 60 original Boolean names, and each name occurs in at most two equations. A uniform polynomial quantum sampler at TV \(1/4\) for the resulting registered ordinary named law exists exactly when \(\mathrm{NP}\subseteq\mathrm{BQP}\). Consequently its existence under the external premise \(\mathrm P=\mathrm{BQP}\) is equivalent to \(\mathrm P=\mathrm{NP}\). Efficient sampling on the whole class remains open. The exact conditional count, the cost of observation by rejection and small cases where rejection already works are given below. [Compiler and received samplers](../experiments/paired_spin_observations_at_the_original_sat_prism_floor.py) · [Earlier binary twin/root model with a positive floor shift](independent-sets-in-two-binary-features-of-one-planar-sat-edge.md)

## Three equally likely original fillings

The cubic bipartite zero-field template has exactly two old shores at its unmeasured minimum. On either shore every edge has a pair of opposite old endpoints. The original twelve-site words at local energy \(-5\) are listed here as integers with low positions first. The selected coordinate pair has one occurrence each of \(00,10,01\), in the order shown.

| Old endpoints | All minimizing twelve-site words | Selected coordinate pair | First middle spin |
| --- | --- | --- | --- |
| \(01\) | 793, 1177, 2201 | \(10,11\) | 1 |
| \(10\) | 794, 806, 838 | \(5,6\) | 0 |

The list follows by enumerating the four choices for the middle link and the two independent thirty-two-word rooted ornaments. Lean checks the two exact lists and their three observed digits. A separate direct search checks all 4,096 interior words at each orientation. At fixed shore the choices on distinct edges are independent and uniform. The unmeasured logical ground count is \(g_0=2\cdot3^M\). [Lean 4.19 finite tables, trust zero](../lean/MeasuredPlanarOrnamentCodes.lean) · [Independent enumeration and numbered replay](../experiments/check_independent_sets_at_the_unmeasured_sat_prism_floor.py)

Choose a named middle spin on a spare edge and set it to its value on the prescribed old shore. The opposite shore has the other value throughout all three minima. This single observation retains three original ground fillings of that edge. For each input edge \(uv\) use a distinct prism edge and assign its two indicated spin coordinates to \(x_u,x_v\). Join all occurrences of each input bit along a path of signed binary equality checks. Under the selected shore, a graph edge then has precisely one minimizing fill at each legal endpoint choice and none when both \(x_u,x_v\) equal one. An isolated vertex gets one separate edge where the first selected coordinate is fixed to zero and the second represents the vertex. Each of its two values has one fill.

Optionally allocate \(L\) extra edges per vertex and make the first indicated coordinate on each equal \(1-x_v\). That coordinate is zero in two of the three minima and one in the third. Each selected vertex thereby acquires a factor \(2^L\). All observations refer to one or two existing logical spins. The original signed thirty-name representation and its parity offsets translate them into physically numbered equations. One input bit can be used many times, while each physical occurrence enters at most its two neighboring path equations. The entire original print and pin word may be fixed from a polynomial upper bound on the required number of slots. The external input graph is used by the reduction to choose the measurements and record the output coordinates. The sampling routine receives the signed print, pins and displayed measurements.

Write \(m,n,i\) for the input graph's edge, vertex and isolate counts. There are \(U=M-(1+m+i+Ln)\) spare edges. The exact measured logical ground count and projected weights are
\[
 g=3^{U+1}I_G(2^L),\qquad
 I_G(\lambda)=\sum_{S\ {\rm independent}}\lambda^{|S|}.
\]
Each logical assignment has the same \(2^{29N}\) exterior lifts, \(N=h+12M\). The empty independent set gives an explicit compatible original ground. These counts apply independently of higher-energy words. At \(q=w^{2N+31}\) the latter have conditional mass at most \(2^Nq\). To recover a maximum independent set at constant accuracy use \(L=n+5\), or retain \(L=0\) and replace each graph vertex by \(n+6\) independent copies with complete cross connections for each original edge. Occupied groups then have activity \(2^{n+6}-1\). A verified maximum set is returned with probability at least \(1-1/32-2^Nq-1/4>2/3\). The reverse implication uses the previous NP-oracle approximate counting procedure on positive integer extensions of each displayed word. The reduction concerns the measured exterior. Preparation of an unknown hot program is an additional resource. [Sampling equivalence and independent-copy argument](independent-sets-in-two-binary-features-of-one-planar-sat-edge.md)

## Exact price of observing the source

At zero temperature, the probability that an ordinary ground satisfies all the displayed measurements is
\[
 p_0=\frac{I_G(2^L)}{2\cdot3^{m+i+Ln}}.
\]
The finite-temperature probability is \(p_0(1+t/g)/(1+t_0/g_0)\) with \(0\le t,t_0\le2^Nq\). This gives a multiplicative control even on exponentially rare observations. The previous two-feature reduction instead shifted the minimum by \(m+1\).

At \(L=0\), remove the \(i\) isolates and put \(d=2m-(n-i)\), the number of incidences in excess of one per nonisolated vertex. Then
\[
 \tfrac12(2/3)^i3^{-d}\ \le\ p_0\ \le\ \tfrac12(2/3)^{i+d}.
\]
For a connected nontrivial component on \(v\) vertices and \(e\) edges the desired lower bound amounts to \(\#\mathrm{IS}\ge3^{v-e}\). A tree has at least three independent sets, and \(v-e\le0\) on other connected components. For the upper bound, a connected graph has at most \(2^{v-1}+1\) independent sets. Take a spanning tree, remove a leaf, and count sets containing that leaf by at most \(2^{v-2}\) and sets omitting it inductively by \(2^{v-2}+1\), with the single edge as the base. Because \(e\ge v-1\) and \(v\ge2\),
\[
 2^{v-1}+1\le (4/3)^e(3/2)^v
              =3^e(2/3)^{2e-v}.
\]
Multiplying over components and restoring the isolates gives the bounds. On this unboosted construction inverse-polynomial acceptance along a family is equivalent to \(i+d=O(\log\text{ input length})\). Disjoint input edges can be numerous at acceptance \(1/2\). A large number of repeated incidences imposes an entropy cost even though the minimum energy is retained. Direct ordinary-source rejection returns the exact measured law in expected polynomial time throughout the inverse-polynomial regime. The code tests logical parity before filling the named directions. The compiler uses no lane observations, so the rejection probability is exactly that of the original named source.

## Finite source and complete words

On the same 389,310-pivot old prism and pins as the former positive-shift experiment, the star and path both retain floor \(-96\) and start from 774,840,978 original logical grounds. With \(L=2\) the respective measured counts are 282,123 and 142,155, giving probabilities \(129/(2\cdot3^{11})\) and \(65/(2\cdot3^{11})\) at the original floor. The displayed sparse systems have rank eleven. The signed sampler test also used a dense invertible presentation and one duplicate equation. A width-four exact calculation found 524 measured and 547 original energy levels. The probabilities of satisfying the evidence at the diagnostic \(q=1/2\) were 0.0003922278472 and 0.0003244798106. These latter numbers use all energies.

Twelve independent registered words were drawn per case and every original pin and sparse and mixed observation was verified on their exteriors. The largest decoded set was retained for the complete native comparison. The deterministic native repair used the same received information. The individual cutoff was 1,094,934.375.

| Layout | Graph | Selected set | Thermal native loss | Native repair decoded set | Repair loss |
| --- | --- | --- | ---: | --- | ---: |
| Ordinary | Star | \(\{1,2,3\}\) | 1,106,006 | \(\{1,2\}\) | 1,977 |
| Ordinary | Path | \(\{0,2\}\) | 1,101,136 | \(\{0,1\}\) | 1,977 |
| Decorated | Star | \(\{1,2,3\}\) | 1,117,660 | \(\{1\}\) | 1,943 |
| Decorated | Path | \(\{0,2\}\) | 1,110,355 | \(\{0,1\}\) | 1,943 |

Both earlier and new solvers agreed on the unboosted measured minima and counts on the same files. In that case the original-ground evidence probabilities are \(1/6\) and \(4/27\). Direct positive-temperature rejection sampled the star/path using 1/13 proposals on the ordinary inputs and 14/7 on the decorated inputs, with one independently scored accepted word per case. All eight registered selected and repair words were scored on 221,906,700 ordinary or 291,982,500 decorated original clauses per word. The finite general sampler enumerated signed component phases at the two old shores. A class-wide efficient sampler remains the external hypothesis. Family 947. [End-to-end evidence and verifier checks](../experiments/check_independent_sets_at_the_unmeasured_sat_prism_floor.py)
