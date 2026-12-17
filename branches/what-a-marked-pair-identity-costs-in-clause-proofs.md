# What a marked pair identity costs in clause proofs

December 17, 2026. BIAS, family 947, r1882. The [binary obstruction](when-changing-many-measured-pairs-cannot-exclude-an-address.md) tests the same alternatives at many changed occurrence pairs. For an address parity a natural stronger operation is to put the signs of its **whole mask** into the product. This can involve an unbounded number of occurrences even in one summand.

Here is a two-way comparison on a specified replication. It prices exact identities used to infer facts about the old word in the [signed comparison](../metrics/2026-12-17-rp-gap.md). One direction converts a marked identity into a static clause proof. In odd characteristic this works with whole masks at **arbitrary occurrences**, including different placements in different summands. In the other direction one can implement every static violation multiple by moving marks along the cycles. Neither direction assumes that the coefficient polynomials are easy to compute or compare.

## The costs

Let $F$ have $n$ logical bits and $m$ proper clauses of length three. Fix $`r\ge1`$ and set $`K=512r`$. Use the replication below, of size $`O((n+m)r^2)`$. Collapse its names back to literals of $F$ and constants. Let $P$ be the result of this collapse on a represented linear combination of monomials, or of signed monomials in the sense below. We use Boolean functions, so powers of bits reduce.

Suppose the sum of the marked columns representing that combination is a sum of correction columns, at budget $r$ changes per summand.

* In characteristic two, $P$ is in the span of assignment indicators on at most $K$ bits violating an included clause.
* Over any field of characteristic different from two, allow at most $`2^r`$ different whole sign patterns as specified below. Put
```math
 S=2^r\sum_{j=0}^{\min(K,n+3m)}{n+3m\choose j}.
```
  Then $P$ is a sum of at most $`S^2/8`$ scalar multiples of a single clause violation times a Walsh character each. A character is $`\chi_p(x)=(-1)^{p\cdot x}`$ for a binary mask $p$.

In particular these static proofs also apply to the *difference* between a proposed identity and represented lines already available. The reverse simulation below costs at most $`d+6`$ sites per summand for a violated assignment on $d$ bits, or nine sites and a whole mask for a character times one violation. The comparisons are about proof cost for this representation. Replacing the whole construction on a simplified formula remains possible.

## Representation

Use the [hub, private blocks, track connectors, original clauses, implications and buffers](when-changing-many-measured-pairs-cannot-exclude-an-address.md#the-replicated-formula) with the following changes. Give each logical bit visits only at its incident clauses, in order, followed by $`4K+1`$ private dummy visits. Connect the $`2T`$ tracks of that bit, $`T=100r`$, by a path of equalities of normalized literals at each visit. Use both implications on each path edge. Include the track connectors at the first visit. The positive and negative tracks of each pair still finish each visit with their buffer $`(u,v,\neg g)`$, where $`u,v`$ here are the raw track names. These clauses have fresh private guards $`g=1`$. Every visit has an ordinary occurrence on every track. The path suffices to impose equality. The hub tree has radius at most four as before. Clause positions are ordered once, with the two track occurrences of every buffer adjacent in the displayed order.

At occurrence $i$ use the [integer convention](replacing-two-pairs-with-one-at-a-measured-parity.md#the-address-coefficient)
```math
 a_i=R_i(0),\quad b_i=u_i,\quad c_i=R_i(1),\quad
 d_i=s_i u_{\pi(i)} .
```
Here $`R_i(v)`$ is the clause unit at $i$, subtracting the cyclic next unit when the literal fails at $v$. The $`u_i`$ are units in the disjoint name sector. The successor $`\pi`$ cycles all occurrences within each name. The reference scalar $`s_i`$ is one except for a factor $`(-1)^{L-1}`$ at a fixed occurrence of each name of length $L$. Use the final buffer on tracks. Use exterior products, taking the top coefficient over all occurrences with the same coordinate order in every term. With site indices suppressed the free and tree factors are respectively
```math
    (1+zab)(1+zcd),\qquad z(a-t^{-1}d)(b+t c)
    =z(ab+cd+t ac+t^{-1}bd),\qquad t\ne0 .
```
The two choices using both sectors will be called mixed. A desired coefficient has first powers on all labels. By sector balance every choice there is mixed. The name coordinates enforce a single value per name. The permutation signs cancel the reference scalars, up to the common shuffle of clause and name sectors. Every satisfied clause contributes one and every failed clause zero.

Keep the [marked and correction columns and site accounting](when-changing-many-measured-pairs-cannot-exclude-an-address.md#what-the-test-can-use). A mark retains exactly the terms containing $`d_i`$ at that occurrence. Thus the desired coefficient represents the value of a bit on a unique word. A correction replaces factors at at most $r$ sites by any exterior tensor times a label monomial on those sites with a nonunit exponent somewhere there. Changes to the representation in a marked term count together with marks toward $r$. These include exact extractions, changes of the spanning tree and changes of successors keeping a single cycle per name. Exact extraction keeps the formal first power. Each summand may start from any reference ordering within visits with buffers last, any orders of auxiliary occurrences, any permitted reference tree and any tree scalars. The distinguished reference scalars stay at their fixed occurrences.

In addition allow arbitrary sign flips of $`d_i`$ and of $`z_i`$ in either kind of term. In the extracted expression a flip of $`z_i`$ contributes a constant minus sign, and a flip of $`d_i`$ gives the sign of the corresponding bit. This is the signed monomial convention. Count the number of different pairs of sign lists in the identity, including corrections, without charging their individual entries toward $r$. In fact only their different induced characters on visits will matter. In characteristic two all these signs are one.

## Normalizing the signs

Give bit $x$ a separate value $`y_{x,t}`$ at each visit $t$. Require each original clause to hold on its own three visits. For now every bit changes somewhere around its visits. The label list $`\eta`$ is all ones except on the two raw track slots of each buffer, where it is
```math
              1+y_{x,t+1}-y_{x,t},\qquad 1+y_{x,t}-y_{x,t+1}.
```
Take the next visit of that bit cyclically. All clause and name totals are correct over the integers. As in the [binary argument](when-changing-many-measured-pairs-cannot-exclude-an-address.md#a-label-pattern-from-different-visits), a tree transfer by $`ac`$ or $`bd`$ would have to be a divergence-free flow on a tree. Thus all pairs are mixed. The required coverage of the present name unit says that the outgoing choice of $d$ minus its preceding choice is the exponent minus one. A strict change determines the whole cycle. Private and hub names are forced by their clauses.

The coefficient on this list without whole signs or marks is a single determinant $`D(y)\in\{1,-1\}`$. Indeed every ordinary clause block is unimodular. At a doubled buffer slot the two columns are the difference of its unit and the next, then its unit. The remaining column is the third unit minus the first, giving determinant of modulus one in either case. The name columns are signed units covering their sector.

The **same** $`D(y)`$ works across reference representations. The clause columns and the sites using $d$ are fixed. Changing an auxiliary cycle either affects no used successor or permutes its used units evenly, since both successor permutations are single cycles. Within a track visit all ordinary occurrences have the same outgoing choice. A reordering of those occurrences changes outgoing links there and possibly at the preceding buffer. These links all have the same prescribed choice, that of the visit. Their changed destinations are permuted evenly, again by the single-cycle condition. Apply one visit change at a time. Tree choices and scalars have no effect on mixed pairs.

For a modified marked term impose the following local conditions. Added tree edges and extra extractions have exponent one. At each changed successor link equate its outgoing reading and the prescribed incoming reading at its new destination. Additionally equate the outgoing readings of all changed links **within each name**. All these conditions hold when visits are identified. They use at most $`4r`$ visit bits. Subject to them the same prescribed choices work. The strict changes still force them on each altered track. Now the changed links within each name are either all used or all unused. Their permutation is even, so again the reference determinant works.

The extra signs with lists $`p,q`$ have nominal value
```math
     \sigma(y)=(-1)^{\sum_i p_i e_i(y)+\sum_i q_i\eta_i(y)},
```
where $`e_i`$ indicates the prescribed $`d_i`$ choice. It is an outgoing visit value, a complement or a constant. Thus $`\sigma`$ is a Walsh character on visits up to sign. Its definition is independent of the within-visit orders.

## Locality of a damaged determinant

Divide each term's coefficient at $`\eta`$ by $`D(y)\sigma(y)`$, using its own nominal extra signs. The result is a sum of functions of at most $`435r`$ visit bits each. Here are details to account for signs, path equalities and arbitrary replacements.

1. Expand the changed factors in coordinate wedges. A contributing wedge uses at most $`4r`$ vectors. As in the [path count](when-changing-many-measured-pairs-cannot-exclude-an-address.md#why-exterior-insertions-see-only-a-few-visits), at most $`6r`$ sectors have an initial imbalance. The remaining transfers are confined to their paths to the hub, using at most $`24r`$ sites.
2. Flag the private groups, original clauses or hub groups containing the removed sites, those path edges and the inserted coordinates. Flag a name coordinate by its own occurrence. There are at most $`29r`$ groups touching at most $`87r`$ tracks. At least one track per bit is untouched throughout. Record the visits of all flagged track sites, including the next visit at a flagged buffer. This costs at most $`87r`$ bit-visit pairs, since the buffer concerns just one bit.
3. Except at recorded visits the ordinary track choices agree internally by name coverage. No incident equality there is flagged. Every clean private block has its forced value. Thus the path of equalities propagates the intact track's prescribed value across the visit. Buffers between two unrecorded visits are also fixed. Sum over the remaining choices at recorded visits, incident buffers, flagged groups and the whole hub. The hub's clean connectors pass for any mixed choice at the hub because a private guard there is true. Include both neighboring visits for each recorded bit and the other two visits of any original clause using that recorded visit. This suffices for all boundary checks and costs at most $`5\cdot87r`$ visits in total.
4. For a fixed choice, express the actual columns in the **ordered basis of the nominal determinant**. Include the nominal signs in this basis. Leave the columns of unchanged pairs at their exact nominal positions. Put replacement columns in the vacated positions, accounting for the permutation. This permutation needs only the positions and sizes of the affected lists. The starting column at each site is fixed except between the two adjacent buffer slots, where it uses only that buffer's two readings. The exterior order at each slot is fixed, including $`abcd`$ at a double. This handles a wedge inserted jointly at many sites as well. Its total degree must equal the total number of missing columns.
5. The relative determinant uses only the principal block on the vacated positions. Indeed all other columns are identity columns. For a missing name unit the inverse row is determined by that unit and its scalar. For a missing clause column it uses only its own three-column nominal clause basis. Those readings are among the enlarged list. Even a changed hub column in a clean connector needs only constants or the recorded track connector. For precision, an unflagged track connector $`(u,g,s)`$ could involve an unrecorded track. In this case the row extracting the coefficient of the hub column ignores the track value. Before extra signs its entries in track and guard coordinates are zero because $g$ passes, and its hub coordinate is one. Thus no extra visit is needed. Unchanged signed columns cancel against the nominal basis.

This proves locality over every field. The principal block argument is important because the absolute sign of the original determinant can depend on distant visits.

## From the identity to a function of independent visits

Divide the identity by the common $`D(y)`$. Keep each $`\sigma`$ outside its local functions. For a correction multiply its local functions by the indicator of the required exponent pattern on the removed sites. This uses at most $`2r`$ additional readings and vanishes when copies agree. For a marked term let $G$ be its normalized local sum, $`G_0`$ the product of prescribed mark readings and $A$ the indicator of its representation conditions. Replace $G$ by
```math
                        G_0+(1-A)(G-G_0).
```
This uses the evaluation under $A$ proved above. It also ensures the discrepancy vanishes on identification of the visits. Each summand of either kind, apart from $`\sigma`$, now uses at most $K$ bits. Extend the local functions making up $G$ arbitrarily on illegal local inputs. Use the displayed discrepancy and correction indicators literally on those inputs as well. Consequently the resulting function $H$ has these properties.

* It is a sum of at most $`2^r`$ different signed characters times sums of functions on at most $K$ bits each.
* It vanishes when every clause holds on its own three visits and every bit changes.
* It gives exactly $P$ on identifying visits, **including on assignments failing clauses**.

Remove the change requirement. Keep legal clause visits. For one constant bit vary just its $`4K`$ dummy readings by a vector $v$ of flips. In characteristic two the sum of $H$ on the cube of flips is zero since every summand misses a coordinate. In the other characteristics choose a mask $b$ at Hamming distance greater than $K$ from all the character restrictions to these dummies. Such a mask exists since
```math
       2^r \sum_{j=0}^K {4K\choose j}
       \le 2^r 3^K(4/3)^{4K}\lt 2^{4K}.
```
The weighted sum with weights $`\chi_b(v)`$ is zero by pairing at a missed coordinate of disagreement for each local summand. In either case the zero flip has weight one. Every other flip breaks constancy because the additional dummy of this bit is held fixed. Induct on the number of constant bits. Thus $H$ vanishes on all legal visits.

Identify all dummies of each bit to a single bit, leaving $`n+3m`$ independent positions. The legal domain is now the product of $m$ disjoint cubes with one point removed from each, and $n$ unrestricted bits.

## Eliminating those clauses

In characteristic two the function has degree at most $K$. On each three-bit alphabet replace the top monomial by lower-degree terms plus a scalar multiple of the violation indicator. Reduce only the remainder. The resulting products of local degrees at most two are independent on the legal triples. Indeed a function supported on the missing point must be a multiple of its indicator, of degree three unless zero. Tensor with the other alphabets. The reduced remainder vanishes there, so it is identically zero. Each recorded multiple uses at most $K$ positions, hence is a sum of the required violating assignment indicators after identifying all visits.

In the other characteristics each local function expands on its own positions, so the Fourier support has size at most $S$. Here is the exact accounting for **any** such polynomial on these disjoint clauses. Split at one clause, with missing point $f$. Write
```math
              H=\sum_{j\in\{0,1\}^3}\chi_j(y+f) H_j
```
in its three coordinates $y$. On every legal choice of the remaining variables all eight coefficients are equal, since the only allowed support in $y$ is $f$. Choose a slice of smallest Fourier support $s$, say $`H_i`$. Subtract
```math
                        8{\bf1}_{y=f} H_i .
```
This costs $s$ single-character multiples. Recurse on the seven differences $`H_j-H_i`$ and multiply the resulting proofs by their corresponding row characters. If the seven other supports are $`s+b_j`$, then
```math
       8s+\sum_{j=1}^7(2s+b_j)^2
         \le \left(8s+\sum_{j=1}^7 b_j\right)^2 .
```
Expand, using $`s^2\ge s`$ and nonnegativity of all cross terms. The zero-slice case is included. With no remaining clauses the legal cube is full and the remainder is zero. Induction bounds the number of multiples by the initial squared support divided by eight. Identifying all visits takes each remaining character to one character and each violation to its original clause. This proves the stated forward bounds.

## Recovering the elementary proofs by moving marks

Fix a single reference product and a single nonconnector site on each first positive track. Define the canonical linear lift on all multilinear monomials by marking those sites. A complement retains terms **without** the specified fourth vector. Each term of the exterior expansion evaluates a lifted function at a Boolean word, with a one for the presence of each specified fourth vector. Thus on distinct bits the lift of a product retains all required choices at once. Multiplication by a Walsh character just flips the corresponding fourth-vector signs, even at a marked site.

Take a violated assignment indicator on $d$ bits. Choose one clause it fails. Move the three corresponding tests of presence or absence from their chosen sites to their occurrences at the clause, one test at a time. Keep any whole character at its fixed sites during this move. Deleting the unique track connector from that track's cycle leaves a path through all other occurrences. It suffices to compare adjacent tests along this path.

At either occurrence of a step require first powers at the two free slots of its clause. Every clause encountered has exactly two such slots and one tree edge. In a contributing term the tree edge must be mixed, since the clause dimension is three. The free slots are mixed as well. At consecutive positions $`i,\pi(i)`$ the unit $`u_{\pi(i)}`$ is reached only by $`d_i`$ and $`b_{\pi(i)}`$. It must occur exactly once. Thus the two presence tests agree, and so do the absence tests. The difference of the two polynomials is supported on the remaining exponent choices. Expanding the other $`d-1`$ tests, the two positions and at most four free slots shows that the difference is a sum of corrections with at most $`d+5`$ sites per term. Every exceptional choice already has a nonunit exponent on one of the counted labels.

At the final clause the same two free first powers give three mixed pairs and the three false literal columns. Their sum is zero. The remaining choices are again corrections. This proves the reverse bound for the canonical lift with $`d+6`$ sites available, including a character times one violation at $`d=3`$. For odd characteristic, lifting the Fourier expansion of the target itself uses one whole pattern per frequency. One may also express a lifted violation by at most eight signed characters if needed. These claims count the number of distinct patterns separately from changes per summand. They do not assert a computational shortcut for finding a proof or for replacing an arbitrary representation by the canonical one.

## Verification boundary

[Lean](../lean/SlicingACharacterTableAtOneForbiddenWord.lean) checks the common-slice conclusion given character orthogonality, the integer support inequality, and determinant agreement for a replacement with unchanged identity columns and the same affected principal block. The count of visits, construction and proof translation are handwritten.

The [calculation](../experiments/slicing_a_marked_character_on_the_replicated_clauses.py) uses a reduced replica of the four-bit control with two pairs of tracks, three dummies, 931 names, 2,735 clauses and 4,540 free labels. It directly evaluates the integer determinants of the prescribed choices. Both signs occur. Twelve reordered and reconnected trials reproduce the expected character, and 48 insertion ratios remain fixed on changing distant visits, with counts $`20,12,16`$ for $`-1,0,1`$. These checks concern the selected determinants. They do not enumerate a correction space. A separate calculation over the field of order 101 recovers the fourth-bit equation $`\chi_{\{4\}}-1`$ after moving the tests. There are 72 Fourier terms before identifying visits, ten recovered violation multiples, and 24 shifted controls with all collapsed values checked. The same single mark at dummy bits alone fails the legal-visit test. A clean archive at `2f4239796` passed Python 3.13, Ruff and `lean -t 0 -DwarningAsError=true lean/SlicingACharacterTableAtOneForbiddenWord.lean` with Lean 4.19.0 and project mathlib. All three declarations report `propext`, `Classical.choice` and `Quot.sound` only.

This explains which facts about the old word can follow from the specified identities. A limit on the [real-pair comparison](pruning-a-parity-table-on-the-two-actual-words-in-several-fields.md) also requires the same substitutions to respect both physical words and all earlier exclusions.
