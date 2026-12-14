# Where the classical solvers stop on coupled edge colorings

December 13 UTC · Family 947 · [Recovered tables](../experiments/coupled_flows_from_the_numbered_prism_marker.py) · [Two solvers](../experiments/classical_selector_comparisons_on_coupled_flows.py) · [Centroid lemma in Lean](../lean/CoupledFlowCentroid.lean)

**Decision.** On the two-flow guard of a connected simple three-edge-connected cubic graph with $v$ vertices and $m=3v/2$ edges, the cographic representation test fails. The quadratic decomposition has exactly one input block of dimension $v+2$ and output rank $m$. Its computed interface width is zero. These are statements about two specific algorithms after reading the original labels. Other polynomial procedures succeed on some of these inputs.

For $`v\ge10`$ and cyclic edge connectivity at least five, the cographic failure persists on every nonempty affine restriction of the flow space of codimension less than $(v-2)/98$, before any further propagation. This includes arbitrary mixed linear pins. The test concerns the original clauses restricted to that space.

## What the numbered input provides

Use the [two successive splits and signed gate inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md), including the rail-first variant on both signs. From the input clauses, frame, measured names and outcomes and the prescribed tap, [ReceivedJoin](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) supplies service triples with label identities, marker and polarity. The compiler has one default. When the guard is off, every primary is zero by its input row, and the deterministic gates, rails and slacks fix the rest. Each satisfying primary word lifts uniquely on the other branch. The reader returns the selected service labels, checks each of the three partitions and checks the marker XOR inversion. This last parity is the actual queried XOR on the floor. Inversion changes both the labelled marker and the local calibration.

Cut the signed primary clauses at the names appearing in binary clauses. Use the [common support intersection](intersecting-signed-attachments-on-the-same-three-guard-selectors.md), retaining the number of interior completions at *each* boundary word. Check that the four helper names are forced by their own binary clauses and satisfy all clauses touching them. Each remaining private component has nine interior bits on three boundary names. Enumerate those nine bits once and filter by each boundary triple. Equal supports multiply their numbers. Interior names are disjoint, so this multiplication and mixed-radix indexing count every primary assignment once. Require that each positive support is exactly the affine relation found by elimination. Retain all surviving binary clauses between selectors.

For the coupled graph test require each group to permit just the four even words at weight $`55{,}902`$ each. This is the product $`11^3\cdot42`$ from distances $1,1,1,3$ to the four omitted corners. Find the two connected components of the co-occurrence graph of these triples. Check that every name belongs to two different triples and that the positive binary clauses pair the layers bijectively, carrying the triples onto one another. The triples of one layer are vertices and their shared names are edges. Reject parallel edges. The two bits on an edge give its color in $`\mathbb F_2^2`$, nonzero by its binary clause. The two vertex equations assert a zero sum of three nonzero colors, exactly a proper coloring. Conversely every coloring lifts, with $`A=55{,}902^{2v}`$ independent private completions.

## Exact small comparisons

[SelectorSystem](../experiments/classical_selector_comparisons_on_coupled_flows.py) solves the affine rows, writing the selectors as a shift plus a basis applied to a free word. Each surviving binary clause contributes the product of its two false-literal bits. Use the [quadratic reduction, polar decomposition and local counting](linear-coupling-between-recovered-quadratic-sat-factors.md) and invert the saved radical steps when indexing a solution.

On the earlier 99-name, 312-clause [mixed refusal](../experiments/check_affine_intersections_at_the_prism_selector_order.py), the two parity supports have an additional private piece each. The remaining binary constraint uses two independent forms in dimension three. Take them, their sum and a complementary direction. Their evaluations are even on a three-edge bond plus one free loop. Transport the forbidden word by the affine shift. [The cographic solver](cographic-local-normals.md) handles every pin on the first two edges and the loop. The 15 prefix calls including the root have six feasible leaves. The quadratic calculation has one rank-one block with one free radical bit. Its six leaves agree. The two lists have equal weighted totals regardless of order.

| Private completions | Number of selector words |
| ---: | ---: |
| 378,129,066,084 | 3 |
| 1,443,765,525,048 | 2 |
| 5,512,559,277,456 | 1 |

This gives $`W=9{,}534{,}477{,}525{,}804`$ marked words. The checker restores both endpoints of each private interval. The nonuniform arm pays to list every feasible selector word. A feasibility or uniform selector routine alone does not compute this weighted sum.

On the two 904-name, 2,940-clause controls the density test gives 54 directions in rank 14, against cap 39. Each polar decomposition returns ranks $(18)$ and width zero. The actual local routine enumerates $`2^{14}`$ inputs. Counts are 36 and zero. All groups now have constant multiplicity on their supports, so the uniform arm scales the count by $A$ and indexes a coloring and then its private word. Both 12-vertex graphs already have certified torus embeddings, with a [classical decision and explicit rotations](../metrics/reuse-trial.md#public-results-that-change-the-first-comparison). Grant that comparison.

## Why the polar block cannot split

Let $X$ be the product of two binary cycle spaces of the recovered graph, of total dimension $d=2(m-v+1)=v+2$. Write $`p_e(x)`$ for the two bits at edge $e$. Polarizing the product of false literals at $e$ gives
```math
 T_e(x,y)=\det(p_e(x),p_e(y)).
```
Every edge lies on a cycle, so its evaluation is onto. The common radical is zero by testing a nonzero edge against a different nonzero value. The $m$ polar outputs are independent. After deleting $e$, its endpoints still have two edge-disjoint paths by the cut bound. Close each with $e$, use one cycle in the first layer of $x$ and the other in the second layer of $y$. The output is the single coordinate $e$. Thus the quadratic reduction removes no affine equation or radical.

In fact the polar centroid consists only of zero and identity. If the input and output maps $U,B$ satisfy
```math
 T(Ux,y)=BT(x,y)=T(x,Uy),
```
then $`f_e(x)=p_e(Ux)`$ has $`\det(f_e(x),p_e(x))=0`$. Take preimages of the two coordinate colors. Their images are each either zero or the same coordinate color. Moving $U$ between the two arguments forces both choices to agree. Testing against those preimages then forces $`f_e`$ on *all* inputs to be either identically zero or identically $`p_e`$. If one edge at a vertex differs from the other two in this choice, conservation of both flows forces its value to vanish for every input, contradicting surjectivity. Connectedness propagates one choice across the graph. All edge evaluations together determine the flow, and the isolated coordinate tests determine $B$.

[CoupledFlowCentroid.zeroOrIdentity](../lean/CoupledFlowCentroid.lean) verifies the local argument and propagation from the two determinant identities, surjectivity, conservation and adjacency closure. The graph-to-flow premises above are mathematical arguments outside Lean. The only axiom dependencies with Lean 4.19.0 at trust zero are propext, Classical.choice and Quot.sound.

The conclusion is invariant under invertible input and output changes and affine shifts of the free bits. In particular a projector associated with a nontrivial direct sum would contradict it. The [implemented local count](../experiments/centroid_factors_of_refactored_sat_joins.py) lists $2^d$ words since $`d\le m+2`$. There is no small local output rank to exploit even when all interblock tables are trivial.

## Cographic failure under linear pins

A simple cographic binary matroid of rank $r$ has size at most $`\max(r,3r-3)`$. In a graph whose cycle space represents its evaluation code, bridges give zero directions and two-edge cuts give repeated directions. Discard graph loops first, counting one per rank lost. Every remaining component containing edges has minimum degree three, since a degree-two vertex would give a repeated direction. Thus its edge count is at most three times its cycle rank minus three. Sum over components and restore graph loops.

On $X$, the three directions per site are its two evaluation coordinates and their sum. All $3m$ are distinct and nonzero. Edge coordinates in a single layer are distinct and nonzero because there are no cuts of size one or two, and the layers are independent. All three directions have nonzero Fourier coefficient for a single forbidden pair, so the energy variant also keeps them. Their rank is $d$ and $`3m>3d-3`$.

Now assume $`v\ge10`$ and cyclic edge connectivity at least five. For every cut of size at most four, at least one side induces a forest. A nonempty forest on $s$ vertices with $c$ components in a cubic graph has boundary $s+2c$, so some shore has size at most two.

Restrict the input to a nonempty affine slice, killing a space $K$ of $k$ independent linear forms. A direction can vanish or collide only through membership in $K$ of that direction or of a pairwise difference. Choose a basis *among these witnesses* for their span and let $D$ be the union of their edge supports. Then $`|D|\le2k`$. On pairs of cycles of $H=G-D$, all witnesses vanish, even if other members of $K$ do not. For any edge outside $D$ taking part in a collision or vanishing, either its single-edge coordinate on cycles of $H$ vanishes, or it equals a second edge coordinate there. Indeed, test one layer where the first direction is nonzero in the original formula. Orthogonality to cycles now puts that edge in a cut of size at most two in $H$.

Here is a bound on the union of all these cuts. The case $`D=\varnothing`$ is immediate. Otherwise take a [Gomory–Hu tree](https://cse.iitkgp.ac.in/~palash/Courses/2025SelectedTopicsInAlgorithms/Files/lec6-Gomory-Hu.pdf) of $H$ with unit capacities, joining disconnected component trees by zero edges if necessary. Contract tree edges of weight greater than two. Mark every resulting node containing an endpoint of $D$, so the number $w$ of marked nodes is at most $`2|D|`$. Every cut of $H$ of size at most two is a symmetric difference of fundamental cuts at surviving tree edges. Indeed a tree edge crossing its partition has endpoint minimum cut at most two. Taking the symmetric difference reproduces the partition up to complement, by parity along tree paths.

For any union of tree nodes its boundary in $H$ is bounded by the sum of the weights of the tree edges leaving it. For an unmarked union this bound holds in $G$ as well. Every leaf is marked, since an unmarked leaf would give a cut of size at most two in $G$. There cannot be three consecutive unmarked degree-two nodes. The complement of each individual node would contain the other two nodes and at least two distinct endpoints of $D$. Each node thus contains at most two vertices by the four-edge cut observation. Their union contains three to six vertices and still has boundary at most four, with at least four vertices outside, impossible. Two adjacent vertices can have boundary four, which is why this argument uses **three** nodes.

Suppress unmarked degree-two nodes. If there is more than one tree node, the suppressed tree has at most $w-2$ unmarked branch nodes and at most $2w-3$ edges. Each edge expands to at most three. Each corresponding fundamental cut in $H$ uses at most two graph edges. Including $D$ itself the number of potentially damaged edges is therefore less than
```math
 |D|+12w\le25|D|\le50k.
```
A single tree node has no such fundamental cuts. Thus at least $3(m-50k)$ distinct nonzero directions survive, of rank at most $d-k$. On an undamaged site the three directions are nonzero and unshared, so no affine shift, tautology elimination or summing of Fourier coefficients can erase them. For $`98k\lt v-2`$ the lower bound exceeds $3(d-k)-3$, ruling out cographicity. If additional unit consequences are used, charge their independent rank too. This test gives no lower bound on arbitrary equivalent encodings, inference using nonlinear relations or alternative branching algorithms.

## A growing reduced control with a cheap classical solution

Use the generalized Petersen graph $G(n,h)$ with even $`h\ge8`$, $n=h^2-1$. There are two odd rings of steps one and $h$, with corresponding positions joined by spokes. Grant [Castagna and Prins, 1972](https://msp.org/pjm/1972/40-1/pjm-v40-n1-p07-s.pdf) on the known colorable family. The point here is to obtain a coloring and price it from the same received data where the two representation tests fail.

* A cut splitting only one ring has at least two ring edges and at least as many spokes as the portion separated from the other ring. At size at most four that portion has at most two vertices. If both rings split, such a cut must have no crossed spoke. Its smaller side in each ring is a common interval. An interval of size $`2\le s\le n/2`$ at step one has only $`\max(0,s-h)`$ internal step-$`h`$ edges, fewer than $s-1$. Thus this is a cyclically five-edge-connected cubic graph with no one- or two-edge cut. Contracting spokes exhibits an $(h-1)$-by-$`h`$ grid subgraph.
* The girth is eight. A circuit of length at most eight with two spokes would need $`a\equiv\pm bh\bmod n`$ for positive $a,b$ of sum at most six, impossible. Four spokes require four single ring steps, giving exactly the rectangles with corners $i,i+1,i+h,i+h+1$. The signs in each ring cancel since no nonzero combination $`\pm2,\pm2h,\pm2\pm2h`$ is zero modulo $n$. Euler's bound excludes both torus and projective plane embeddings, since face walks have length at least eight and $m=3v/2$. This is outside those embedding guarantees, without assuming a particular solver must abstain.
* Count eight-cycles on each edge. Every spoke occurs in four, each ring edge in two. This reads the matching without supplied indices. Flip that matching along one rectangle. In the outer ring the two remaining paths have lengths $h-1,n-h-1$. In the other ring the same lengths join the same endpoint pairs, because $`h^2\equiv1\bmod n`$. Joining by the four freed spokes gives two even cycles. Alternate the other colors on each. This takes polynomial time with fixed cycle length and is checked by the original parity and private constraints.

The [growing checker](../experiments/pinned_flow_directions_on_reduced_coupled_guards.py) recovered and lifted words after shuffling the signed primary rows and permuting all names. At $h=8,10,12$ it checked 30,813, 48,417 and 69,933 clauses on 126, 198 and 286 graph vertices. It stops before the measured expansion on those sizes. The density triples (size, rank, cap) are (567,128,381), (891,200,597), (1287,288,861). On the original Petersen graph every one of the 4,095 nonzero single linear pins was tested for collisions, as were 200 mixed batches. The single-pin histogram at $0,2,3,4,5$ damaged edges was $3405,495,60,90,45$. The signs of the affine pins do not affect this histogram.

## Original measurements, two names and thermal price

[Numbered run code](../experiments/numbered_comparison_runs_at_the_coupled_coloring_guard.py) · [Full checker](../experiments/check_the_classical_solvers_at_the_coupled_prism_marker.py) · [Independent service census](the-two-numbered-cubic-guards-by-complement-cycles.md)

The general acquisition uses the existing signed printer inverse. For these large finite replays we use the canonical predecoded frame and **implicit repeated clauses**. A run $(u,w,p)$ represents the thirty numbered pairs
```math
 (N+1+30u+i,\ N+1+30w+i,\ p[i=0]),\qquad 0\le i<30.
```
Here $N$ counts free bundles. The fourteen internal measurements and both unmeasured names are explicit. This records every lane exactly on the stated frame. No shuffle of the raw repeated native clauses or arbitrary hidden frame is simulated at these sizes.

Each source has two consecutive prism edges. Sort each measured pair of bundle indices, then use the lower edge and its physical slot to identify a chain test or one of the three uses of that source. In the final service the sources congruent to zero modulo three give the inverse successor from their destination edge ordinals. The remaining two slots are the prescribed rotations. Check every recovered comparison, including calibration and tap phase. Duplicates leave a missing slot or give the wrong count. The compact path uses 32-bit bundle indices, 64-bit address arithmetic and space linear in the number of links. Unbounded sizes use ordinary polynomial-bit indexing.

The checker matched ten fully expanded small measurement lists and four double splits against the earlier code and rejected four damaged inputs. Each large replay received shuffled runs with reversed endpoints, retained the true service-label digest on the 36/0 pair and rescored the default and, when present, the first marked word on every link. It used the actual minimizing 12-bit edge words and the two named output lanes. It also rescored the final private index on the labelled services.

| Primary names | Inversion | Measured pairs | Unobserved names | Marked selector count |
| ---: | ---: | ---: | --- | ---: |
| 99 | 0 | 53,741,954 | 43,892,989 and 43,892,990 | 6 |
| 99 | 1 | 53,741,954 | 43,890,979 and 43,890,980 | 6 |
| 904 | 0 | 508,667,114 | 415,415,301 and 415,415,302 | 36 or 0 |
| 904 | 1 | 508,667,114 | 415,413,291 and 415,413,292 | 36 or 0 |

Let $s$ count service variables, $T=4s+2$ count links, and $a$ count spare prism edges. By the [physical lift and calibration](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#physical-weights-and-the-conditional-consequence), the ground selection multiplier is $`D=2^s3^{3+a}`$ before the common free-lane multiplicity $`2^{29(N-T)-14}`$. Thus in observed XOR order the actual floor counts are
```math
 2^{442027993}3^3(1,W)\quad\text{or}\quad
 2^{4183788536}3^6(1,A C(G)),
```
respectively. Neither polarity swaps the *observed* bins. At the registered $`q=(524643/2^{27})^{2N+31}`$ the off-floor fraction is at most $`2^{N-T}q/D`$, below $`2^{-223477364}`$ and $`2^{-2115208315}`$ respectively. With marked count $M$, choose a fair first bit and put XOR one with probability $M/(1+M)$ for the floor. For strict quarter accuracy on these cases and the growing positive family, use only the decision $`M>0`$, paying at most the thermal bound plus $1/(1+M)$ on positive cases and just the thermal bound on zero cases.

For exact expected time, [exact_pair](../experiments/reading_the_guarded_split_twice_at_the_numbered_prism_marker.py) competes the floor with a $`2^{N-T}q`$ branch. On that branch require an independent floor default, sample uniform feasible logical spins, require positive integer gap $g$ and accept with probability $`q^{g-1}`$. Restart on failure. After scaling by $1+M$ the accepted weights are exactly the desired ones, and expected attempts are less than two. The code supplies the weighted floor coin to that routine on a full received record. The finite runs check the floor, representative words and analytical tail, without drawing the astronomical thermal branch.

On any certified graph decision class, use the [earlier exact shortcut](the-two-numbered-cubic-guards-by-complement-cycles.md) as well. If positive, count by exhaustive color trials only with probability $1/(1+A)$, then return the default with conditional probability $(1+A)/(1+A C(G))$. Otherwise report a mark on the positive case. This pays for at most $3^m$ trials against $A$ and needs no uniform coloring sampler. A negative decision returns the default. No such all-input decision is obtained here.

## Replay and scope

Run the Python checker above with the experiments directory on the module path and Lean 4.19.0 with the trust level set to zero on the linked file. The signed archive checks passed. Credits include the [initial comparison and surface sources](../metrics/reuse-trial.md#two-binary-flows-at-the-three-cycle-marker), the independently recovered color counts and the [original signed inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md). The two-flow test leaves open a uniform polynomial-time quantum sampler on the full coupled image. Neither the implication under $`P=\mathrm{BQP}`$ nor the unconditional P versus NP goal is resolved.
