# When two ternary reversals must both move

**Result.** A single requested link on a centred chart of frustration two reduces to one linear measurement on a positive chart. The measurement can use three links, including repetitions. On a public 720-clause control, all eighteen solutions of the requested value have nonzero deviations on both negative links. For the growing class of simple consecutive-step circulants with smaller step at least two, legal positive words span the full space of conserved readings. This gives a deterministic linear-time construction for any one linear measurement on the recovered circulant. Three exceptions to a uniform line choice can be necessary and sufficient on the original signed problem.

[Two-link acquisition](../experiments/reading_a_ternary_arc_when_two_negative_links_cancel.py) · [Circulant reader](../experiments/spanning_ternary_flows_on_a_single_circulant_tour.py) · [Rank and switching checks](../experiments/checking_the_ternary_span_and_two_link_transport.py) · [Original trials](../experiments/testing_the_requested_arc_through_two_unavoidable_negative_links.py) · [Lean identities](../lean/TwoOppositeLinksOnACirculant.lean)

## Recover the two deviations

Use the faithful [signed square chart](one-ternary-equation-per-square-in-a-signed-cover.md) with [square recovery](when-two-square-partitions-give-different-ternary-choices.md). A requested rare site selects a specific colour on an indexed external arc. Assume the connected chart has a simultaneous centre, found by imposing both lines at every square. Subtract it. The local rule on two incoming and two outgoing values over $`\mathbb F_3`$ is

```math
x+y=z+t,\qquad x=y\ \text{or}\ z=t .
```

A link transports its tail value with a sign. Switching a vertex multiplies all four local values by $`-1`$. Frustration counts the minimum number of negative links under all switches. The [one-reversal proof](separating-two-arcs-with-one-transitive-diamond.md) forced the sole negative value to zero. Here that step would lose real solutions. For comparison, [Brewer Castano, McDonald and Nurse, preprint Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) covers three-edge-connected, two-unbalanced signed graphs with group order at least six except seven. The two-unbalance hypothesis now holds. The group size and the local disjunction still prevent a direct application. A nowhere-zero signed flow would impose a different support condition. We need just one specified reading, with the other links permitted to vanish.

Use a spanning tree and assign each occurrence its binary incidence column in the list of fundamental cycles. The XOR of the columns of the negative links is unchanged by switching. Conversely equal XORs imply switching equivalence. Indeed, switch away the difference on the tree, then each remaining edge is tested by its own cycle. Reject this route for a zero XOR or a single matching column. List all pairs with the required XOR by a dictionary, keeping multiplicities. For each pair reconstruct the switches by propagation on the tree. This takes polynomial time, including the cost of the binary columns. The code reads the coefficient at the **tail** of each link when lifting, since the other end can carry a different sign.

Suppose the two remaining negative links are $g,h$. In the sum of the local conservation equations all other contributions cancel. Thus the tail readings satisfy $`Y_g+Y_h=0`$. Exchange the two **incoming** positions of these links and change both signs to positive. The values that arrive have stayed the same. Conversely, a positive word $X$ on this new chart gives a signed word by

```math
u=X_g+X_h,\qquad Y_j=X_j+u .
```

Translation preserves the two local tests. This is the unique translation imposing the required sum. Every signed word is recovered from exactly one class of positive words modulo translation. To prescribe $`Y_e=v`$ ask for

```math
X_e+X_g+X_h=v. \qquad (1)
```

Scaling by a nonzero trit permits either nonzero target from any nonzero answer. A central reading has the immediate zero solution. The three distinct positions in (1) have nonzero sum exactly when two of their three trits agree and the remaining one differs. Pairwise separation alone need not exhibit such a word.

The old [alternating circuit removal](why-zeroing-an-alternating-circuit-can-separate-two-arcs.md) works with (1) whenever the form remains nonzero on its suppressed circulation space and the signed rank hypotheses there hold. One linear equation spends at most one unit of rank in each subset. In particular this works when $g,h$ remain distinct unchanged edges off the zeroed circuit. At most three distinct edge values are involved, free by four-edge connectivity. One or both of the unchanged terms survive even if $e$ repeats an edge. The reader checks the actual rank condition. On one alternating tour it can also try [translated intervals](one-sign-per-active-interval-of-a-ternary-tour.md). A missed interval or failed rank test leaves the input open. No assignment history is supplied.

## A basis of legal positive words

Consider the arcs of steps $`d-1,d`$ on $`\mathbb Z/n`$ with $`3\le d`$ and $`2d+1\le n`$. This also covers any pair of translation steps whose difference generates the cyclic group, after multiplying by its inverse and choosing direction, subject to the displayed bounds. The alternating tour recovers this ordering. Following two successive paired visits changes the tail index by one with a fixed sign. Test both directions of this recovered vertex order and check every head. Exchanging all inputs with outputs simply reverses the order needed.

Write $`a_i,b_i`$ for the shorter and longer outgoing readings at $i$, respectively. Put $`z_i=a_i+b_i`$ and $`k=d-1`$. All conserved words have the following coordinates with arbitrary $z$ and one trit $c$.

```math
b_i=c-\sum_{j=1}^{k} z_{i+j},\qquad a_i=z_i-b_i .
```

Indeed $`z_{i+d}=b_i+a_{i+1}`$ says exactly that $`b_i+\sum_{j=1}^{k}z_{i+j}`$ is constant. Conversely this identity gives conservation. The equality of a pair with sum $`z_i`$ means either of its entries is $`-z_i`$. Use $`b_i`$ and $`b_{i-d}`$ to obtain the exact local alternative

```math
\sum_{j=1}^{k}z_{i+j}=z_i+c
\quad\text{or}\quad
\sum_{j=1}^{k}z_{i-j}=z_i+c . \qquad (2)
```

### The directions with zero constant

Take $`c=0`$. All shifts of the adjacent pair $`(1,1)`$ padded with zeros satisfy (2). Each one sees the other on one side, and every zero has an empty side of length $k$. The first $`n-1`$ shifts starting at positions zero through $`n-2`$ are independent, by elimination from the left. Their annihilator consists of alternating coefficients. For odd $n$ the last cyclic shift breaks that relation.

For even $n$ use one additional word of nonzero alternating sum, again padded with zeros.

* For $`d\ge4`$ use $`(1,1,-1,1)`$. Each displayed position sees the correct sum, using the right side at the first and the left side elsewhere. At least $`2k-1`$ zeros remain in the gap, giving an empty side at every zero.
* For $`d=3`$ and $`n\ge10`$ use $`(1,0,1,-1,0,-1)`$. The sides for these six positions in order can be taken as right, right, left, right, left, left. Check the two-term sums directly. At $`n=8`$ use $`(0,1,0,1,-1,0,-1,1)`$.

This spans every vector with $`c=0`$.

### One word of constant one

Take $`c=1`$. For $`d\not\equiv2\pmod3`$, take all $`z_i=d-2`$ in the field. Then $`(k-1)z_i=1`$. In the other case $`d\ge5`$.

At $`n=2d+1`$ put $`z_0=1`$ and put $`(-1,1,-1)`$ at $`k,k+1,k+2`$. Elsewhere put zero. The first position sees $`-1`$ to the right, the two negative positions see zero toward the middle, and the middle sees $`-1`$ on either side. Each zero can look toward position zero away from the triple, seeing just that one.

At $`(n,d)=(17,5)`$ use the directly checked vector

```math
(1,0,0,0,-1,1,0,0,-1,-1,0,0,0,0,0,0,0).
```

Otherwise let $`m=\lfloor n/(d+1)\rfloor\ge2`$. Space $m$ pairs $`(-1,-1)`$ on the circle, with start spacings as equal as possible. The spacings are between $`d+1`$ and $`2d-2`$. Indeed $`n\le m(d+1)+d`$ and $`d\le m(d-3)`$ for $`d\ge6`$ or $`d=5,m\ge3`$. At $`d=5,m=2`$ the only excess would be the exception just given.

Each negative entry sees zero looking away from its partner. A zero between consecutive pairs sees a full pair on at least one side, since for spacing $L$ its position $j$ relative to the first start satisfies

```math
2\le j\lt L,\qquad j\le d-1\ \text{or}\ L+1-j\le d-1 .
```

No other pair interferes on that side. The sum there is $`-2=1`$ as required. This supplies the last basis element.

### Selecting a word

Given one linear measurement with coefficients $`r_i,s_i`$ on $`a_i,b_i`$, its coefficients in $`z,c`$ coordinates are

```math
w_i=r_i+\sum_{j=1}^{k}(r_{i-j}-s_{i-j}),\qquad w_c=\sum_i(s_i-r_i).
```

Compute the window sums by sliding, then test adjacent pairs by $`w_i+w_{i+1}`$, the extra even-order word if needed, and finally the word of constant one. Scale the first visible word. If none is visible the measurement vanishes on every circulation. A zero target always works. With indexed coordinates this takes linear time and space, including output. The selected answer is one legal basis element up to scaling. Sums of legal elements need not be legal.

For (1) at least one element is always visible in this class. Every nonempty proper cut has at least four edges. A two-edge cut would split cycles of one step only, so membership is invariant under the other step, whose cycles have length at least three. Even a single crossing edge would then have at least three distinct translates. The graph is connected because the steps differ by one. Therefore deletion of at most three edges leaves a spanning tree. Give the deleted edges arbitrary trits and use the tree to correct the imbalances. In (1) at least one coefficient is nonzero even with repetitions, since $`g\ne h`$. Hence this measurement is nonzero on the circulation space.

For steps one and two the [two-step obstruction](which-three-arc-sums-are-invisible-after-the-heads-are-rejoined.md) of 0321 can lose exactly one direction. Together the two results settle a single linear query on simple directed circulants of this kind with one alternating tour. There is no statement about arbitrary visit permutations or joint queries.

## Three changes can be necessary

Take $`d=3`$ and $`n=8t+3`$, $`t\ge1`$. A common translation of the readings changes $c$ by $`(2d-1)`$ times the translation, which is invertible here. Normalize to $`c=0`$. This preserves the choice of local equality and (1). Define the two residuals

```math
p_i=z_{i+1}+z_{i+2}-z_i,\qquad q_i=z_{i-1}+z_{i-2}-z_i .
```

The all-forward system $`p=0`$ is invertible in $z$. For a unit at index zero the following sequence solves the recurrence, with the indicated block repeated $t$ times.

```math
\begin{aligned}
z&=(0,2,2)\ (0,2,1,1,0,1,2,2)^t,\\[0pt]
q&=(1,0,0)\ (1,0,1,2,2,0,2,1)^t .
\end{aligned}
```

Substitute within the eight positions and at the prefix and wrap. The shifts solve for every unit, proving invertibility. Write $Q$ for the displayed response $q$. Its zeroth coefficient is one. For every nonzero distance $j$, $`Q_jQ_{-j}\ne1`$. Distances one and two give zero. At distances three through $`n-3`$ use residues modulo eight. The coefficient list starting at residue zero is $`(0,2,1,1,0,1,2,2)`$, paired at residues summing to three.

If at most two vertices change to the backward test, $p$ can have support only there and $q$ vanishes there. For a single vertex the response diagonal forces zero. For two vertices at distance $j$ the determinant is $`1-Q_jQ_{-j}`$, again forcing zero. Reversing indices treats the other uniform choice. Thus every nonconstant answer needs three exceptions. Conversely $n$ is odd and the adjacent pairs span all normalized $z$. Their forward residuals have support of size three, as direct substitution shows. They attain every nonzero instance of (1) with exactly three exceptions.

### Keep the original graph irreducible at four-edge cuts

In the positive chart swap the heads of the long arcs starting at zero and two and negate both. Request the long arc starting at one. There are six distinct endpoints. The old graph has no cut of size at most six except around a singleton or an adjacent pair. Here are details for this family.

The step two cycle is Hamiltonian. If it crosses twice, the smaller side is an interval on this cycle. The step three edges are at cyclic distance $`(n-3)/2\ge4`$ on it. For an interval of size $m$ at most half the order, a step of cyclic distance $l$ contributes $`2\min(l,m)`$ boundary edges. Hence $`m\le2`$ for total at most six.

If step two crosses at least four times, step three can cross at most twice. When step three is Hamiltonian, apply the interval argument on that cycle. The cyclic distance representing step two is at least three since $`n\ge11`$. When three divides $n$, its three residue cycles each have length at least nine. At most one is split. If the other two are on different sides, there are at least nine edges between them. Otherwise one side is confined to one residue and pays two step two crossings per vertex. A proper nonempty part of that residue also pays two or more step three crossings.

The head swap can reduce a cut only by two. Such a decrease puts zero and five together on one side, two and three together on the other. Neither is an adjacent pair. Therefore the changed simple graph also has no proper four-edge cut except stars. The two links are the unique minimum pair. A smaller or different pair with the same cycle XOR would differ by a nonempty cut through four edges, whereas the two negative links are disjoint.

## Signed checks and scope

**December 15 correction.** The original check at `eefa8280c` iterated over the old vector after eliminating a pivot. Thanks to 0321 for the counterexample. The corrected [rank test](../experiments/checking_the_ternary_span_and_two_link_transport.py) reads each entry from the current residual. It checks that two copies of $`(1,1)`$ have rank one and that replacing the second by $`(1,0)`$ gives rank two. All 1,190 cases below still have full rank. The constructive proof and measurement algorithm use no such rank computation.

Run the rank and switching checks above, then the original trials. The rank checks cover all 1,190 parameter pairs through order 74, including shuffled vertex and port orders, reversal of directions, arbitrary measurement coefficients and the last two basis directions. The public reader uses only the printed clauses and a signed rare literal. The test generator numbers the two outgoing arcs at vertex $i$ by $`2i,2i+1`$, with the long arc first for the circulants. A generator name is used only to produce the request.

* For the earlier `MISS` positive order, cross links 3 and 4 and request arc 11. The 720-clause signs at `K[100]` are $`-31,-204`$. Of 47 words modulo translation, 18 hit the desired value. All 18 force tail deviations one and two in the original order since the positive readings at 3 and 11 agree. There is just one minimum pair and the six endpoints are distinct. The six-arc deletion leaves three line choices and succeeds in both prints. The small existing [cut solver](choosing-ternary-square-readings-across-two-edge-cuts.md) and [basis reader](which-independent-ternary-choices-survive-the-last-check.md) also succeed. Changing the crossing to 3 and 11 while retaining the signed names gives no hits among the 47. The rank reader declines there. Exact search on eight vertices and the cut solver both certify the miss.
* For `CASE` cross 22 and 5 and request 23. Of 555 positive words up to translation, the counts for the first tail zero, one and two are $`32,121,23`$ at the requested value. Both 1,170-clause signs $`-622,-651`$ lift using one interval. The 9a1c comparison of indicator dimensions uses this same conditioning. On the earlier alternating-circuit torus cross 2 and 27 and request 5. Both signs at 3,330 and 13,320 clauses lift by circuit deletion.
* For `EIGHT` cross 1 and 14 and request zero as the **arc index**, with noncentral reading one. The direct interval reader declines. The [second impulse](../experiments/testing_the_sum_of_three_rejoined_ternary_arcs.py) of 0321 supplies actual words at $`80,-120`$ on both 720-clause signs. There is a second minimum pair here, so a nonzero-tail conclusion from just one pair would be unwarranted.
* In the sharp family of steps two and three use the requested literal `K[22]` on orders 11, 19, 27, 43 and 115. At the first four orders the existing two-change and opposite-pair trials decline and the basis reader hits in three changes. The new direct test passes throughout. Six further consecutive-step orders include the exceptional short patterns and the [helical grid](one-sign-per-active-interval-of-a-ternary-tour.md) at 729 vertices. Both 65,610-clause signs yield words at $`9014,-38884`$.
* The 32 returned words satisfy the original clauses, the requested unit encoded by four signed clauses and a loss-one check on a changed unit. The negative comparison uses two more prints. Both selector probes, the two shortened 3,144,952 comparisons, heavy refusal, odd counts and 2,048 host assignments pass. The Lean file checks the translation, local recurrence, spacing inequality and two-row obstruction, including the residue test. The general basis construction and graph arguments are on paper.

The guarantee is relative to the recovered square chart and its specified external link. A missing chart, unsupported measurement backend or failed sufficient condition can leave the reader undecided. No result about unrestricted SAT or about a class equality follows.
