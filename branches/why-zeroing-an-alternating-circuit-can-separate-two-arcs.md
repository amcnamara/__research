# Why zeroing an alternating circuit can separate two arcs

**Claim.** Work on a positive ternary chart. There are two incoming and two outgoing arcs per vertex, with distinct occurrences retained. The four readings satisfy

```math
 x+y=z+t,\qquad x=y\ \text{or}\ z=t .
```

At each vertex pair the incoming ends and pair the outgoing ends. An alternating circuit follows these pairs. Suppose one such circuit $Z$ visits each of its vertices once. Each visited vertex has two other ends. Suppose each leads to a vertex off the circuit. Suppress each visited vertex by pairing these other ends into a single edge. Call the remaining graph $H$, with a negative sign on each paired edge and a positive sign on every unchanged edge. Suppose $H$ is four-edge-connected and contains a cycle of negative sign product.

Then **any two distinct arcs, at least one outside $Z$, can be given arbitrary readings** and all remaining values can be found deterministically in polynomial time. The algorithm does not need the circuit or signs as input. The sufficient condition does not assume a small separator in the original chart.

[Reader](../experiments/choosing_a_ternary_arc_after_zeroing_an_alternating_circuit.py) · [Construction](../experiments/putting_alternating_circuits_through_a_ternary_grid.py) · [Both signings](../experiments/testing_a_singular_ternary_request_after_a_circuit_is_deleted.py) · [Lean calculations](../lean/ConstantDifferencesOnTernaryCircuits.lean)

## The different roles of the two signs

Set every arc of $Z$ to zero. At a visited vertex the equal pair is already present. Conservation says that the remaining ends take values $a$ and $`-a`$. On the new edge the readings at its endpoints therefore differ by a sign. But the two ends were both incoming or both outgoing at the suppressed vertex. They also have the same role at their surviving vertices. Thus their coefficients in the two conservation rows are opposite once the sign on the reading is included. The same cancellation holds on each unchanged edge.

Choose one trit per edge of $H$. Conservation is ordinary oriented incidence. With $m$ remaining vertices, the space $V$ has dimension $`m+1`$. The signs still matter in the two local differences between incoming readings and between outgoing readings.

For a nonempty proper set $S$ of $s$ vertices put $`U=V(H)\setminus S`$. Let $`k,l`$ count the components induced by $`S,U`$ and let $d$ count the crossing edges. When both differences vanish at a vertex, all four readings agree. This uses that two is invertible. Hence imposing both differences on $S$ leaves at most $k$ values there, one per component, transported with signs. With those fixed, conservation in $U$ has at most

```math
 2|U|-d/2-(|U|-l)
```

free coordinates by ordinary incidence rank. The rank of all offered differences on $S$ is therefore at least

```math
 s+1+d/2-k-l\ \ge\ s+1 .
```

Each component has at least four boundary edges, counted twice overall. For the whole vertex set the common value vanishes around a negative cycle. The full rank is $`m+1`$ too. This last unit of rank is missing in a connected positive chart before the suppression.

Prescribe the difference between the two original arc readings. This form is nonzero on $V$. A single surviving coordinate is free. Two distinct edge coordinates are jointly free because after deleting them a spanning tree remains, and tree edges can correct any imbalance summing to zero. If the two arcs became one edge their difference is twice a free value up to sign. If one lies in $Z$ its reading is zero and the other is free.

After imposing the difference, every subset still offers rank at least its cardinality on the homogeneous kernel. Use Rado's theorem and [linear matroid intersection](one-ternary-equation-per-square-in-a-signed-cover.md) to select one independent difference per surviving vertex. Set all selected differences to zero on the prescribed affine space by elimination. Restore the suppressed vertices and translate every original arc by one common trit to realize the first reading. The second follows by the imposed difference. Zeroing the circuit was an intermediate restriction.

The same argument imposes any one linear measurement nonzero on $V$ if no final translation is made. The implementation only uses differences. It also tries circuits with repeated vertices and other incidences. Keeping the original linear equations, it sets the circuit to zero and drops just the choices already settled at visited vertices. It accepts only a consistent system with the required independent selection and verifies the lift. Failure of the rank check makes no negative assertion.

## From an original signed request

Use the public [square recovery](when-two-square-partitions-give-different-ternary-choices.md) and [one negative link reduction](separating-two-arcs-with-one-transitive-diamond.md). There is a simultaneous centre. After subtracting it and switching signs at vertices, suppose exactly link $g$ is negative. Summed conservation forces zero deviation on $g$, so solve instead on the positive chart with this value fixed. If $g$ lies off $Z$, every external reading on any other link extends. On $g$ only the central reading does. The reader restores the signs and centre, lifts locally through each square, then checks the request and every signed clause. The claim concerns the stated recovered charts and external links.

The [opposite pair search](following-opposite-pairs-to-a-prescribed-ternary-witness.md) tries to activate a circuit, allowing a limited number of vertices with three or four active ends. [Szeider's compatible path problem (2003, problem definition)](https://doi.org/10.1016/S0166-218X(02)00251-2) specifies permitted transitions. Here even a compatible traversal may need additional choices at every vertex left behind. This comparison led to testing the zero value first and using the sign product of the surviving graph. It leaves priority open.

## A growing graph without the small pieces

Use $h$ a power of three, including one. On a five-by-five torus number vertices $0$ through $`24`$ in row order. Positive horizontal and vertical steps go to the next column and next row respectively, wrapping separately. Give each base vertex sheets $s$ modulo $`h^2`$. A column wrap adds one to the sheet and a row wrap adds $h$. Call this lifted grid $H$. It contains an ordinary grid of side $`5h`$ by writing $`s=a+hb`$ with $`0\le a,b\lt h`$ and omitting the two outer wraps.

Keep the vertical incidences. At each vertex with base label in

```math
 Q=\{19,0,17,6,20,22\}
```

reverse the roles of both horizontal incidences. Where both ends agree in direction along the horizontal step, keep the resulting arc. For both tails or both heads, insert a new vertex and attach the two ends there. The following lists give the step starts for both tails and both heads, in order from index zero.

```math
 B=(4,5,16,18,21,24),\qquad
 D=(22,0,20,6,17,19).
```

Give the inserted vertex the sheet of the step start. From each inserted vertex of type $`B_i`$ add arcs to inserted vertices $`D_i`$ and $`D_{i-1}`$ with indices modulo six. Keep their sheets except on $`B_0`$ to $`D_5`$ where the sheet increases by one. These arcs make a single alternating circuit $Z$ since one tour of the twelve base vertices changes sheet by a unit. Every vertex has two inputs and two outputs. The graph is simple. Suppression returns $H$. A lifted grid square on labels $`4,0,5,9`$ has negative product since just the step from $4$ to $0$ was subdivided. The two wraps cancel.

### The small cuts

A horizontal cycle of $H$ has length $`5h^2`$ and there is one for each base row. Vertical cycles have length $`5h`$ and each visits every base row $h$ times. Call a cycle mixed if it meets both sides of a cut. For a cut of size at most four there are at most two mixed cycles in total since their edge sets are disjoint. If none of one direction is mixed, nonconstancy forces either every cycle of the other direction to be mixed or none to be mixed and the cut empty. In the only remaining case exactly one horizontal and one vertical cycle are mixed. All pure cycles are on the same side since horizontal and vertical cycles meet. Vertices on the opposite side are confined to the intersection of the two mixed cycles. No two such vertices are adjacent, so the cut isolates just one vertex. This proves four-edge connectivity and classifies equality.

Now consider a cut of size at most six in the full graph. If the old vertices are all on one side, each separated new vertex costs two edges besides the cut on $Z$. Thus at most two are separated and two must be adjacent.

When both the old vertices and $Z$ split, the grid cut costs at least four edges on original paths, and $Z$ contributes at least two. Equality forces a singleton old vertex on one side, no excess crossing on any path and a contiguous segment of new vertices on that side. These vertices can only be inserted on edges incident with that old vertex. Consecutive vertices of $Z$ were inserted on disjoint base edges, directly from the two lists. Thus at most one accompanies the singleton.

When all of $Z$ is on one side, let $W$ be the old vertices on the other side. The cut size equals the grid boundary of $W$ plus twice the number of subdivided grid edges internal to $W$. For a grid boundary of four, $W$ or its complement is a singleton. A singleton complement leaves more than one subdivided edge in $W$. For a grid boundary of six, at most three horizontal and vertical cycles together are mixed. As above both directions must be mixed and all pure cycles lie on the same side. The vertices away from these pure cycles lies at the intersections of one horizontal with at most two vertical cycles or vice versa. It has no edges in one direction. Along the other direction, two consecutive steps cannot stay inside it, since they visit three different base rows or three different base columns. Each vertex therefore has internal degree at most one. A boundary of six permits at most two such vertices, necessarily adjacent. Again their complement contains subdivided edges. Consequently the only cuts through six isolate a singleton or an adjacent pair.

In particular there is no [four-terminal piece](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md) or transitive diamond. On the side of two adjacent vertices the six-port table has 25 states after translation out of 81 conserved states. It cannot contain even one homogeneous hyperplane, which would have 27 states. The count follows by fixing their shared arc at zero and using five choices per vertex. This excludes the bounded six-port test on the small side.

### Why both uniform choices fail at every size

Choosing the outgoing equality everywhere gives trits $`t_v`$ on vertices. Each row is twice the trit at the vertex minus the sum of its two predecessor trits. Incoming equality gives the transpose. On the 37-vertex base the first matrix has rank 36 by [direct elimination](../experiments/putting_alternating_circuits_through_a_ternary_grid.py), so constants are the only solutions for both.

Write $`w_e`$ for the sheet shift in the actual direction of a base arc. A reversed wrap contributes minus its old shift. For a subdivision with two tails the second arc has minus the original shift, while for two heads the second arc has the original shift. Thus the five horizontal wraps contribute $`-1,1,1,1,-1`$ and the added circuit contributes one.

```math
 \sum_e w_e=2+5h \not\equiv 0\pmod 3 .
```

This also holds for $`h=1`$. Let $R$ be the sheet shift operator and $`\Delta=R-I`$. On period $`h^2`$ we have $`\Delta^{h^2}=0`$ in characteristic three. Both systems commute with $`\Delta`$. Suppose a solution has vanishing second difference. Its first difference is sheet invariant, so solves the base equations and has a single value $c$ on every vertex and sheet. Write the solution as $`t_{v,s}=u_v+sc`$. Summing the equations on sheet zero gives $`c\sum_e w_e=0`$ or its negative, according to the chosen side. Thus $`c=0`$. Descend from nilpotence to first difference zero and apply the base rank again. [Lean](../lean/ConstantDifferencesOnTernaryCircuits.lean) checks the shift power, descent from the second-difference implication and rank arithmetic after a pin.

Only constant readings result. Neither uniform mode separates distinct readings. This also rules out the two uniform choices on the one-negative chart by the forced zero on the exceptional edge. A single change can nevertheless suffice in the tests below.

## Public trials and limits

Each row below gives signed literals for seeds 37 and 38, one request on each original print. Indices of arcs start at zero in the construction. In the cover the unique negative arc arrives first at vertex zero, with outgoing index 64. The final two rows distinguish different sheets of that very same base arc.

| Clauses | Requested arc | Seed 37 | Seed 38 | Arcs zeroed | Choices left |
|---:|---:|---:|---:|---:|---:|
| 1,530 | 24 | 407 | −177 | 8 | 10 |
| 2,430 | 24 | 629 | −1,366 | 12 | 16 |
| 3,330 | 40 | −953 | −1,098 | 14 | 25 |
| 29,970 | 484 | −1,263 | −16,438 | 108 | 225 |
| 29,970 | 286 | −17,662 | −8,784 | 108 | 225 |
| 269,730 | 730 | 68,304 | −80,835 | 972 | 2,025 |

The [signed replay](../experiments/testing_a_singular_ternary_request_after_a_circuit_is_deleted.py) checks each old word at zero loss with the request and loss one with the conflicting central request. It also checks both selector probes, shifted-length controls, the heavy refusal, odd counts and the 2,048-assignment host.

The first two rows are separate small graphs. The transitive diamond and six-port reader and the two-junction search decline. [Visible changes](which-independent-ternary-choices-survive-the-last-check.md) first hit at three from the tested basis and its complement. [Cubic probes](choosing-ternary-lines-without-listing-the-square-covers.md) also hit. On the second graph the [two cut images](../experiments/choosing_a_prescribed_ternary_arc_by_two_cut_images.py) at `1f187d374` also give 92,474 solutions for each noncentral reading. On the cover rows through 29,970 clauses the visible search succeeds after one change. Two junctions fail at arcs 40 and 484. These are positive comparisons, with no lower bound against a larger change budget.

The new guarantee is independent of that search and of the number of choices left. For the cover it applies to every external request away from the forced link. In a graph with just one alternating circuit, zeroing it fixes all readings, and the present rank argument gives no separation. This is a restricted witness construction. It makes no complexity class claim.
