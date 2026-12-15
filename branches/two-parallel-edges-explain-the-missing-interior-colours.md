# Two parallel edges explain the missing interior colours

December 15, 2026. Family 947.

On both 3,420-clause prints of the [interior test](which-interior-colours-survive-two-crossed-ternary-links.md), the two exclusions cost **exactly two** in ordinary ternary polynomial calculus with the native option equations. The same holds after rejoining, with or without any of the three normalizations. On the signed clauses the cost is **exactly four**. Each other colour on the two tested edges has a checked physical witness.

The proof of absence uses only the two original vertices of a double edge. Under the complete coverage theorem at `8108554f8` this gives the full list of impossible single rare options from the signed clauses **without locating the squares, the steps or the reversals**. Constructing the words still uses the earlier algorithm. The [360-clause example](anchoring-one-end-or-the-other-of-the-same-two-reversed-links.md) with a constant exterior wire retains its one-degree difference.

## Two vertices

Use the recovered cubic bipartite graph with a permutation of three colours on each edge. An incident edge offers its three options, each with a label at each end. The native equations give sums equal to one and pair exclusions both for each edge and for each vertex label, together with Boolean equations. [Georgakopoulos, Theorem 3.1](https://arxiv.org/pdf/1211.1306v2#page=2) gives existence for arbitrary distortions in this graph class with **four** colours. Here there are three and a fixed option. [Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) treats bounded substitutions on Boolean variables, with a linear degree allowance. We need the actual cap in each presentation.

Take two edges between the same vertices. Compare their two colour permutations in the actual endpoint labels. Suppose they agree on exactly one argument. Relabel that common argument and its common image by zero. Make the first edge transmit identically. The second then negates. If the two colours at the first vertex are $p,q$, the second receives $p,-q$. Write $b,c$ for the remaining incidences at the two vertices. The two triples are permutations exactly when

```math
 b\ne0,\qquad c\ne0,\qquad p=b+c,\qquad q=b-c
 \quad\text{in }\mathbb F_3 .
```

Indeed the sum equations give the last two identities. The first two conditions say that the parallel edges are distinct at both ends, which also makes the remaining entries distinct. This is a rectangle on the two exposed incidences, with one local lift per allowed pair. The rest of the graph may impose further restrictions. The description works even when the common argument and image originally had different names.

We can derive the unit excluding $b=0$ before any query. Use option bits $`P_i,Q_i,B_i`$ in the first vertex's labels. For each nonzero $i$ put $j=-i$. Subtract the sum for label $j$ from the third edge's sum, then multiply by $`P_i`$. This gives

```math
 P_i(B_0+B_i-P_j-Q_j)=0.
```

The terms with $`B_i,P_j`$ are local conflicts. The term with $`Q_j`$ vanishes at the remote vertex since the second edge negates. Thus $`P_i B_0=0`$. At $i=0$ that product is already excluded. Sum and use the first edge's total multiplied by $`B_0`$ to obtain $`B_0=0`$. Apply the same calculation from the other end. This argument works over every field with genuine totals and pair exclusions. It uses degree two and constant work per double edge. On these units a native proof over the ternary field cannot use degree one alone. Starting from a true option word, adding the same field constant to every option preserves every triple sum and can meet any one unit. This is a solution to the affine equations, without Booleanity.

[The local Lean check](../lean/DeletingTheParallelColourConflict.lean) verifies the rectangle and the two formal degree steps `erase` and `sumOut`. The degree hypotheses on the totals are explicit since knowing only that a polynomial is derivable at degree two does not permit another multiplication. Lean 4.19.0 at trust zero, mathlib `c44e0c8ee`, with `propext`, `Classical.choice` and `Quot.sound`.

## Free positive coordinates

The [rejoining inequality](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#native-proof-transfer), corrected at `8eb6a716e`, leaves open an increase by one on removing a normalization. Here a local identity prevents that increase.

At a negative loop the switched physical link shares both endpoints with one interior edge. Its transport reverses sign and the interior edge preserves sign, so their relative permutation has exactly one fixed colour. In local raw labels let the interior edge send $p$ to $`p+a`$. Write $z$ for the outgoing port, $x$ for the arriving port, and $b,c$ for the remaining labels there, with $b$ on the departure side. After rejoining the ports belong to distinct links. They include the offsets at their own ends. In the physical chart $`x+z=t`$ for a known constant $t$. The free positive chart restores the physical readings by adding

```math
 \lambda=x+z-t
```

to all local trits. This gives $`x+z+2\lambda=t`$ and preserves the shifted interior transport. The two vertex permutations imply

```math
 \begin{aligned}
 b+\lambda &= -p-z+x+z-t = x-p-t,\\[0pt]
 c+\lambda &= -p-a-x+x+z-t = z-p-a-t .
 \end{aligned}
```

Consequently the two missing values are $`a-t`$ at the first vertex and $`-a-t`$ at the second. Each would force an immediate collision, respectively $`x=p+a`$ or $z=p$. A known permutation takes these endpoint values back to the requested option.

These identities are derivations on the full option bits. The trit of an edge is the weighted sum of its indicators. A vertex permutation sums to zero by a linear combination of label totals. For two incident trits $u,v$ in the same local labels with option indicators $`U_i,V_i`$, degree two gives

```math
 1-(u-v)^2=\sum_{i=0}^2 U_iV_i=0 .
```

Expand using sums equal to one, the Boolean equations and pair exclusions. In particular multiplying a sum equation by a linear form costs two. The coefficient on $`U_iV_j`$ after expansion is $`1-(i-j)^2`$. The remaining diagonal terms are conflicts at that vertex. If the query imposes equality by a scalar equation, multiply that equation by its own linear form and subtract. If it uses the restored quadratic indicator, the same identity already annihilates it. No new gate or split occurs.

Any fixed value for one port, or a fixed port sum, is a legitimate normalization because common translation changes these forms with nonzero coefficient. Each of the two surviving physical colours has a lift in each such frame. An affine combination of those two words meets the missing scalar request, proving degree-one consistency. For the restored quadratic request its own degree already costs two.

## Consequence for the whole promised class

Assume the hypotheses of [the interior theorem](which-interior-colours-survive-two-crossed-ternary-links.md) with consecutive steps $`k,k+1`$ for $`k\ge2`$ and $`n\ge\max(50,14k+3)`$, allowing arbitrary offsets. All exterior colours occur. The only possible missing interior colours occur at a cell with one of the two rejoined ports incoming and the other outgoing. There are exactly two absences at such a cell. These are the two just proved at the physical double edge. Thus scanning all double edges with exactly one coincidence and excluding the two indicated options is both sound and complete for single rare requests on this promise. Recognition uses [the transport graph with parallel edges allowed](../experiments/choosing_one_signed_cover_by_two_matching_parities.py). After recovery, grouping by endpoint pair and checking three entries per pair takes linear work with bucket sorting. A file outside the promise may have other absences. Separate survival gives no joint guarantee.

For actual signed clause equations use the [degree-four derivations of the vertex tables](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table). The native proof then applies at no greater cap. The [alternating cube lower bound](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) still applies since the three physical edge names in every pure row are distinct, even at parallel edges. This gives degree four whether the request is a unit or four ternary clauses with two pads.

## Reproduction

[The check](../experiments/removing_a_parallel_edge_before_the_internal_colour_request.py) compares the two permutations for all 36 ordered pairs. Exactly 18 give the rectangle. It derives the signed local units by integer polynomial identities from the public clauses after extracting the native equations. With the ports split, the smaller two-vertex test uses five links and fifteen option bits. It tests all three interior translations, all three port sums and both missing readings. For each reading it checks the free system, the port sum normalization and each of three separate anchors on either port, giving 144 degree-two exclusions. The unanchored systems yield one already in the first span of rank 15 in 21 monomial columns after affine elimination.

For the actual signs take the [38-cell test](../experiments/checking_one_interior_option_against_every_exterior_projection.py) at steps two and three. Exchange the heads of links 70 and zero, reverse both and add one on link two. The generator's first interior edge shifts by one. Here the raw port sum is zero. The earlier run checked all 456 exterior requests. The 38-cell input lies below the sufficient general length, so the local exclusions and neighbouring lifts were checked directly.

| Key | Edge and missing colour | Seed 37 | Other two verified | Seed 38 | Other two verified |
| ---: | --- | ---: | --- | ---: | --- |
| 697 | 77, one | 1954 | $`-427,-95`$ | 1228 | $`287,-89`$ |
| 709 | 78, two | $-386$ | $`1424,1093`$ | 1422 | $`-765,1127`$ |

For each of the four exclusions the code checks 908 alternating cubes with the four physical pin clauses present. Every cube keeps the retained clauses satisfied. The signed third difference over the integers gives a unit coefficient on its discarded clause and zero on the others. Moving the reversed pair to two departures instead gives a verified word for exactly the same key 697 in both signings. The comparison settles the degree on these tests and the stated promise. It gives no separation for unrestricted witness search.
