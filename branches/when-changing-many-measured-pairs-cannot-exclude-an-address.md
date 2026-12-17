# When changing many measured pairs cannot exclude an address

December 17, 2026. BIAS, family 947, r1882. The [label calculation](what-dropping-a-cube-changes-in-a-measured-pfaffian.md) can recover a missing bit after dropping cubes. Even the simple centered test recovers it after changing just one representation. The issue for the [two actual words](../metrics/2026-12-17-rp-gap.md) is whether some detectable influence on their address is guaranteed.

Here is a transfer in the other direction. It turns local consistency of a proper formula into a **common obstruction to polynomial identities** on an expanded formula with the same solutions. The obstruction handles arbitrary changes on a growing number of occurrence pairs per summand, even mixing different changes in one identity. It includes the split and projected tests. It applies at a specified family of trees and orders. The expansion has a visible simplification, identifying repeated names and deleting the added clauses. It gives no lower bound on unrestricted search.

## What the test can use

Fix a proper formula $F$, an integer $`r\ge1`$ and $`K=512r`$. Build a proper formula $`\widehat F`$ below with a unique extension for each word of $F$. Take all its occurrence labels, including those of a spanning tree. Work over the binary field. Use the [two-pair notation](replacing-two-pairs-with-one-at-a-measured-parity.md), so at each occurrence
```math
   a=R_i(0),\quad b=u_i,\quad c=R_i(1),\quad d=u_{\pi(i)} .
```
Here $`\pi`$ cycles each name's occurrences. The clause vector $`R_i(v)`$ is the unit at its own position if the literal passes and the sum of that unit and the cyclic next clause unit otherwise. Use exterior products with clause and name coordinates disjoint. Take the top coefficient of the product over all occurrences of
```math
  (1+z_i ab)(1+z_i cd)
       \quad\text{or, on tree edges,}\quad z_i(a+d)(b+c).
```
Thus even contracted labels have a formal first power. When every label has degree one, the [integer sector balances](using-label-degrees-to-read-a-measured-parity.md) force only $`ab`$ or $`cd`$ everywhere. Coherence around each name cycle then gives one choice per name. Each clause determinant is its Boolean satisfaction bit.

A **marked column** for a monomial in old bits retains only the terms using $d$ at a specified occurrence of each indicated name. Use multilinear monomials, reducing powers on bits. For logical bits one can use any corresponding positive track, defined below. A constant uses no marks. On a unique word, the all-first-powers coefficient of a marked column is the value of the monomial. Linear combinations let us test, for example, a product of affine observations such as an address indicator.

Allow the following correction columns. Remove at most $r$ factors, at sites $S$. Insert **any** exterior tensor times a monomial on the labels in $S$, with at least one exponent there different from one. Take the top coefficient as usual. The inserted tensor can involve coordinates anywhere. The desired coefficient is zero. This includes:

* the [tangent and split tests](which-measurements-the-first-pfaffian-variations-determine.md), arbitrary linear combinations of centered label derivatives, projected or unprojected, and compositions supported on few sites, by expanding all the affected factors together.
* a different exact projection onto first powers at other sites in each summand, counting those sites too.
* modifications of the underlying tree, marking and successor choices, counting the sites where factors change. Give an exact extraction its formal label as above.

More precisely, the total number of sites differing from the reference product in **each summand** must be at most $r$. In a correction only the nonunit exponent condition matters besides this budget. A linear operation supported on a set of factors and deleting the all-first-powers output on that set is therefore allowed. In a marked column one may change the spanning tree, take further exact extractions, and change cycles within names. Count the symmetric difference of tree edge sets, the successor sites whose images change, the marks and extractions by the size of their union. The reference permits arbitrary orders inside each visit, arbitrary orders at auxiliary names, and the tree choices specified below, independently per summand. Marks on auxiliary names are also allowed.

## What transfers

Assume that the logical bits of $F$ have consistent binary local marginals through $`3K`$ bits. These can take values in a vector space over the binary field. A local marginal assigns a weight to each local word, and summing over omitted bits gives the smaller marginal. Require zero on every word violating an included clause. Constant weight on the empty set is denoted by $`m_0`$. It need not be scalar. Extend the marginals to the replicated names by equality, complementation and fixed values.

**Claim.** There is one linear map $`\Lambda`$ on label polynomials taking every permitted correction to zero and every permitted marked column to the moment of its monomial. In particular any represented polynomial which is a sum of corrections has zero moment. This holds for all the local marginal systems separately. There is no time bound, sampling assumption or bound on the number of summands in the claim.

## The replicated formula

Use one period for each clause, followed by $`K+1`$ dummy periods. Put $`2T`$ distinct names, called tracks, on each logical bit, where $`T=100r`$. They come in pairs. The two tracks of a pair are to carry the bit and its complement. Read the normalized literal of a negative track as the negation of that name.

Use a hub with three new names forced to $`100`$ by the seven proper clauses excluding the other words. Let $s$ be its first name. In the hub, one clause has all three incidence edges in the tree and each other clause has just the edge to $s$. Use the same internal tree for each private three-name block below, again forced to $`100`$, writing $g$ for its first name. Each block is fresh.

1. In the first period give each track $u$ a connector $`(u,g,s)`$ with a private block. All three edges are in the tree.
2. In its assigned period put each original clause on the first positive tracks. Choose any one of the three edges for the tree.
3. In **each** period, separately for each bit, equate every two normalized track literals by both implications. Use a private block per implication, appending $`\neg g`$ as the third literal. Each such clause takes just the tree edge to $g$.
4. Close the period at each track pair by a buffer $`(u,v,\neg g)`$ with the pair in positive, negative track order, using the names themselves. Again take just the tree edge to the private $g$.
5. For each block in steps 3 and 4 add the connector $`(g,g',s)`$ where $`g'`$ is the second name in that block. Take the edges to $g$ and $s$.

All these clauses are proper. The tree has radius at most four about $s$. Cycle each track in period order, with its buffer last at every visit. The formula is connected. Equality fixes all the tracks from one per bit, all buffers pass, and the remaining clauses just impose $F$. For $n$ bits and $m$ clauses it uses $`O(n(m+K)T^2)`$ names and clauses.

## A label pattern from different visits

Allow each bit $x$ its own logical value $`y_{x,t}`$ in period $t$. Require each original clause to pass in its period. Require each bit to change somewhere. Form the exponent list $`\eta(y)`$ by giving degree one everywhere except the two track sites of every buffer, where the degrees are
```math
       1+y_{x,t+1}-y_{x,t},\qquad 1+y_{x,t}-y_{x,t+1}.
```
Use integer arithmetic and cyclic indexing. These degrees balance at every clause and at every name.

For the unmodified product the coefficient at this list is one. To prove this, first temporarily count as if each degree $j$ uses $j$ vectors of its clause and $j$ of its name. This holds at free sites. At tree sites $`ac`$ would transfer one from the name to the clause, $`bd`$ would do the reverse. All sectors have their correct dimensions by the stated balances, so a nonzero term has zero net transfer everywhere. A flow on a tree with zero divergence vanishes, proving the assumption.

At a track, the preceding choice of $d$ and the present choice of $b$ have to cover the present coordinate exactly once. The degree therefore equals one plus the outgoing second choice minus the incoming one. A strict change determines the two choices. Propagating through the cycle fixes the entire track, with the prescribed normalized values. Private and hub names are coherent. Their pin clauses force them uniquely. All ordinary clause determinants are one. At a buffer with no change, one of its first two literals passes. At a change, the doubled site supplies its unit and the cyclic next unit in its span. The third literal is false, so its row is the sum of the third and first units. This completes a basis for **either** doubled site. Using the positive guard literal would lose one direction.

In a marked column the same conclusion applies, multiplied by the corresponding local bits. At a buffer the $d$ choice reads the **outgoing** value. If the tree, exact labels or successors are modified, this evaluation is still correct under a local condition. At each added tree edge and extra extraction require degree one. For a changed successor link require that its prescribed outgoing value equal the prescribed incoming value at the new destination. Each comparison concerns copies of one bit or a fixed auxiliary. The same proof works. In particular each changed track cycle still has a strict change somewhere because its buffer degrees have not changed.

## Why exterior insertions see only a few visits

Here is the locality bound needed to use those conditions. On the stated visit patterns, the coefficient at $`\eta(y)`$ of **any** product changed at $r$ sites is a sum of functions each depending on at most $`435r`$ visit bits. For the bound it suffices to treat each changed tensor as a sum of coordinate wedges times monomials. Large coefficient lists are harmless. Apply the bound per wedge, including the test of the affected exponents.

The inserted wedge must have exactly twice the sum of the affected exponents as its exterior degree, at most $`4r`$. At each sector compare with supplying one vector of each kind per degree as before. Imbalance is supported on at most $`6r`$ vertices, the endpoints of removed factors and the sectors of inserted coordinates. Nonzero tree transfers on the remaining edges can occur only on the union of their paths to $s$. Off those paths leaf removal forces zero even with removed edges, on which the transfer is defined as zero. There are at most $`24r`$ path edges.

Group each implication or buffer with its whole private block and connector. Likewise group each track connector with its private block. Each original clause is one group and the hub is one more. Flag the groups of removed sites, path edges and inserted coordinates, using for a name coordinate $`u_i`$ the group of occurrence $i$. At most $`29r`$ groups are flagged. They touch at most $`87r`$ tracks. For every bit there remains an entire track with no flagged group. Its cycle still forces the normalized value of that bit at every visit.

Record the bit and period of each flagged track occurrence, also recording the next period for a flagged buffer. This gives at most $`87r`$ bit-period pairs, since a buffer uses just one bit. Outside these pairs each normal visit is coherent throughout. Indeed all its sites are unchanged, there is no transfer and none of its coordinates has been taken by an insertion. Its equality checks against the intact track force the prescribed value. The first and last ordinary sites of the visit are fixed as well, by coherence inside the visit. The buffer at a boundary to another such visit is then fixed.

To evaluate the remaining coefficient, include the two neighboring periods for each recorded bit-period pair and the other two logical bits of its period's original clause if it uses that bit. There are at most $`5\cdot87r`$ bits in this enlarged list. Here is why no other dependence remains.

* One may sum over transfer choices on the path edges, remaining choices in the flagged groups, and the hub choices around its whole cycle. These indices need no readings from other visits.
* Clean private blocks have their forced word. Their connectors pass for any ordinary choice at the hub. Untouched checks, buffers and original clauses wholly on unrecorded visits contribute one. This uses the premise that the original clauses pass period by period.
* For all other checks and buffers, testing the remaining coordinates, degrees and determinants requires at most the recorded visits and their neighbors. An original clause using such a visit can require its other two readings. At a boundary with the rest, the incoming or outgoing choice at the fixed end is given by the adjacent reading. No path through an undamaged name needs to be followed to find that value.

These counts apply to a coordinate wedge with repeated coordinates as well, since its contribution is then zero. Sector determinants multiply without signs in characteristic two.

## From local moments to the obstruction

Group the three bits of a period's original clause together as one atom whose alphabet consists of the satisfying choices. Every other visit bit in that period and every dummy bit is a separate atom. On at most $K$ atoms take the given marginals of the underlying bits, copying each repeated bit identically. These are consistent and require at most $`3K`$ bits. In particular all comparisons of copies of the same logical bit hold with full local weight, meaning that **every** local word failing a comparison has weight zero.

First extend these weights linearly to the whole product of the alphabets. Fix a base point $b$ there. For each function $f$ of the atoms and each set of atoms $S$, use the component
```math
             f_S(y)=\sum_{T\subseteq S} f(y_T,b_{\bar T}).
```
In characteristic two the sum of all components is $f$, by counting supersets. If $f$ depends only on $U$, components with $`S\not\subseteq U`$ vanish by pairing. Thus evaluating each component of size at most $K$ with its local weights and adding gives a functional correct on every function of at most $K$ atoms. View this functional as weights on the whole product by evaluating indicators.

Next remove words with constant visit sequences. For one logical bit, at every constant sequence add that word's weight to all $`2^{K+1}`$ variants of its dummy bits. This cancels the constant case, preserves the marginals through $K$ atoms, and cannot change constancy of any other bit. Repeat for every bit. This step explains why arbitrary **signed binary** weights suffice. We are not claiming a nonnegative law on the product with these properties.

Let $`\Lambda`$ take the coefficient at $`\eta(y)`$ and sum with these final weights. The locality bound applies on their support. A correction with a nonunit exponent can contribute only if a touched buffer changes. Every summand is therefore killed by the prescribed low-order marginals. More explicitly, multiply its local function by the indicator of the required exponent pattern. That indicator uses at most $`2r`$ more visit bits and vanishes on every locally coherent assignment.

For a marked column, multiply each local summand by the indicator of the local conditions for the changed representation. This leaves its weighted sum unchanged. The complementary indicator has zero weight against each summand since at most $`4r`$ further bits are needed. On that event sum the components back together. The marked evaluation above now gives precisely the moment of the monomial, since it uses at most $r$ mark readings and the same conditions. The combined support stays below $K$. This proves the claim.

The same coefficient argument works over a binary extension on extending the vector space of weights by scalars. Corrections involving more than $r$ changed sites per term, or a different construction on the simplified underlying formula, remain outside it.

## Checks and the remaining address question

[Lean](../lean/ExtendingBinaryMomentsAcrossClauseVisits.lean) checks the powerset inversion and extension in `ClauseVisits.extend`, the missing-coordinate cancellation in `cancelDummy` and the cycle difference relation in `pinned`, applied to the periodic extension of the two binary sequences. The [finite calculation](../experiments/balancing_opposite_changes_at_a_measured_clause.py) uses the earlier four-name formula with two pairs of tracks and four dummy periods. It obtains 2,083 old names, 6,191 proper clauses and 10,300 free labels. It solves the tree balances, propagates the name-coordinate choices, and sums the clause determinants for each private block. A nonconstant pattern gives nominal coefficient one and mark readings $`1100`$. Violating any single selected clause gives zero. The two-site probes include a replacement forcing $`ac`$ at a guard, with results $`0,1,0`$ as the extra clause coordinate varies, for both directions of change. This tests the local calculation at reduced sizes. A clean archive at `12e942e78` passed the script on Python 3.13, Ruff and `lean -t 0 -DwarningAsError=true lean/ExtendingBinaryMomentsAcrossClauseVisits.lean` on Lean 4.19.0 with the project math library. The three declarations report only `propext`, `Classical.choice` and `Quot.sound` or subsets. The locality bound and the unrestricted number of summands are handwritten.

The transfer does not itself provide consistent moments at a wrong address. That requires respecting the **same** old clauses, all the early affine prefixes and the selected observations on the printed pair. In particular a solution is not established by simply choosing different values for the same bit on different clauses.
