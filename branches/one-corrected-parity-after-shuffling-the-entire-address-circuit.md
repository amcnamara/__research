# One corrected parity after shuffling the entire address circuit

December 16, 2026. Family 947, BIAS, r1871.

An address with many independent inputs makes a particular change of word hard to see by repetition. It need not make a useful cut hard to find. **For every fixed $h$ we can decide in deterministic polynomial time whether one corrected parity works perfectly on all active formal pairs of the fixed walk layout.** When one exists we return the parity and its correction table. The input is just the arity and the proper signed ternaries. The names, polarities, clause order and literal order can all be shuffled. No satisfying word, source positions or address labels are supplied.

This works at full address rank on an explicit family where polynomially many repetitions give the earlier [square sampler](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md) only superpolynomially small excess. Plain parity cannot be perfect on the formal pairs in this example. Two positions in the correction suffice. There are also prints where perfect simultaneous separation fails. A reader for the two **actual** words need only beat one half there.

## Inputs and decisions

Use [the fixed growing grammar](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#obtaining-the-list-from-the-formula-alone) of [the protected walk](../experiments/one_public_walk_for_all_constant_correction_sizes.py), without extra appended paths. The promised source is any proper unique-solution formula on $`m=2^k`$ original bits. For sufficiently large $k$ the parameters are

```math
 d=a=2^{\lceil\log_2 k^2\rceil},\qquad s=\log_2 d,\qquad T=2k,\qquad K=2k^5.
```

The $a$ address bits are affine in the source. Each is formed by adding $`s+2`$ separate affine rows whose chains run through **all** $m$ positions. Distinct chains may have identical coefficients. The address goes into field polynomials with $K$ coefficients each. The walk has $T$ enabled steps, represented exactly as in `Protected` with the constant full limits in `Schedule`. All positions except the array have copies. Every position, copy, padding clause and gate counts. Denote the total arity by $n$.

The two readings of the array are $`V(v)`$ and $`V(w)`$, where $`V(v)`$ lists the upper triangle of $`vv^{\mathsf T}`$ including the diagonal. The vector $v$ has $d$ bits. The vector $w$ toggles one bit per walk step from $v$. Only these array cells can differ between the two words. On the actual solution we keep the earlier promise that $v$ and $w$ are linearly independent. For a dummy prefix we allow every case. Call a pair *active* if $`v\ne w`$ and *dormant* otherwise. A dormant prefix has a single reading repeated twice.

On all clauses restricted to a designated set of positions, collect the forbidden patterns separately for each three-element scope. Take all affine equations satisfied by the remaining patterns on that scope. Linear elimination gives an affine superset of the possible assignments to the designated positions. All arithmetic below is over the binary field. We will designate the source and its early computations, called the exterior. A formal pair uses **any** point of that superset, followed by the two readings obtained from the remaining clauses. In this grammar the exterior computation propagates affine gates exactly, so this is also the relaxation using the local equations of the source and then computing all the gates. Indeed, every padded equality and constant imposes the corresponding affine equation, as does each four-row XOR. Every non-source scope there has its own fresh output. A source triple has only the original source restrictions.

We allow precisely the [original corrected cuts](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice)

```math
 C(x)=p\cdot x+\phi(x_J),\qquad |J|\le h.
```

For a fixed $J$, each active formal pair $`X,Y`$ gives one linear equation in the parity coefficients and truth table entries,

```math
 p\cdot (X+Y)+\phi(X_J)+\phi(Y_J)=1.
```

All the equations use the **same** unknowns. Enumerating $J$ is polynomial for fixed $h$. The issue is how to impose all the equations when the number of addresses alone can be superpolynomial.

## Reading the boundary from the signed clauses

The [reader](../experiments/choosing_the_parity_after_shuffling_every_address.py) first recovers the changing alphabet, meaning the whole set of array cells, including any that happen to agree. Use [the pair-incidence test](../experiments/reading_a_parity_without_an_anchored_public_word.py). Resolving two rows differing in one sign gives binary consequences. Every common name participates through its alias. The two rows tying a cell to its base under zero displacement differ in two signs. In each two-cell scope the repeated third name, if repeated, also occurs with a two-sign difference. Thus no cell occurs in a resolved binary. Shared-index pairs have multiplicities $`2,2`$ on third names, disjoint pairs $`1,1,1,1`$. The incidence graph gives $d$ and the diagonal.

Call a position heavy if it occurs more than $`100d^2`$ times. Every address output and both of the first two padding names are heavy. Each field evaluation uses each address output in $`(K-1)a`$ products, and each of its $a$ initial constants has both padding names on all four rows. There are more than $d$ field evaluations. A high-degree source position is harmless.

Every later name, including a cell, is light. Here are details of a fan-out check, using the [actual gate and pair definitions](../experiments/hidden_symmetric_words_on_a_public_noise_table.py).

* A multiplier input other than the address goes to at most $a$ products at that step. One product is put into at most $a$ output bins. Every bin has at least $a$ inputs, since for each nonzero basis vector multiplication onto the field hits that output bit. Thus a product itself is never carried through a later multiplier as a singleton sum. An internal XOR of a bin has one use before the end of that bin.
* For $`r=2s+3`$ shares, a secret input to the equality tests at all $d$ indices is used in at most $`dr`$ products. An intermediate masked share is used in at most $r$ products at the next round. The pads, cross terms and partial sums have at most two immediate uses until the next round. A selector bit is used at most twice per pair of steps. A flag controls at most $`2d`$ products.
* Put $`b=d(d+1)/2`$. An array output occurs in at most $`2+4(b-1)`$ clauses. A diagonal base can also supply the corresponding latent bit. An upper bound on the number of its uses and those of any other base or difference is $`b+2d+4`$ each, counting the other cells, row products, direct XORs and tests. Intermediate pair controls have at most four uses. Each gate operand costs at most four clause occurrences. The defining rows and the single alias together cost at most nine more.

These estimates are below the threshold for the stated parameters. The late gates never use a late name as a spare padding position.

Delete the heavy vertices from the graph joining distinct names sharing a clause, **retaining edges between the remaining vertices of each clause**. Take all components meeting the array. Their union is the late set. In fact every path from the source or an early row must cross an address output or a padding name. Conversely every later computation is connected to an array cell. In a field multiplication, every old basis position is linked through products to every output bin by surjectivity as above. Every product enters at least one bin. This accounts even for unused high bits of a final field value. At least one output is used, and the index computations, flags, paired controls and all their aliases are linked through their uses. Zero polynomial coefficients do not erase any gates.

All remaining positions form the exterior. In rows meeting the late set, an exterior literal that always comes paired with its opposite in the same context is a filler. The other exterior names are exactly the $a$ address outputs. Each has a genuine product row with a fresh output and no opposite mate there. This sign test still works after complementing any subset of positions.

Pin an exterior assignment and ignore the rows entirely within the exterior. Ordinary unit propagation now computes every common late position. Branch on the first unsettled position if any. All remaining unsettled names are changing cells and their relative parities are fixed by the pair clauses. Thus the two branches settle everything. We do not have to know which reading comes first.

## Testing every correction on a small section

Write the affine exterior as $`b+U`$. Project to the address positions. Choose lifts of a basis of the projected linear space and a basis of the kernel by elimination. A point is now specified by a subset $S$ of the chosen lifts and a kernel offset $u$. Only $S$ affects the late circuit.

Give the two formal readings their latent order for analysis. Every position in each, for a fixed $u$, is a Boolean polynomial in the indicators of $S$ with multilinear degree at most

```math
 D=6s\big(\mathrm{bitlength}(K)+1\big).
```

Here are the degree charges.

* The address itself is affine. In characteristic two, squaring in the extension field is linear over the binary field. Each field power with exponent below $K$ therefore has degree at most the number of its nonzero binary digits. This bounds every **completed** Horner suffix. Every intermediate bit product during the next multiply, and every partial sum in its bins, adds at most one to that bound. Negations do not raise the degree.
* Write $`D_0=\mathrm{bitlength}(K)+1`$. In a comparison with the full alphabet size, all intermediate less-than bits are zero below the top comparison and the final one is constant. The intermediate ANDs, equalities and complements in that comparator have degree at most $`D_0`$. In a masked equality test, multiplying the current shares by the shares of the next index bit adds at most $`D_0`$. The extra masks enter additively. This bounds every intermediate wire after $s$ rounds by $`sD_0`$. Thus both latent vectors have that same bound.
* Products for array entries, differences and sums of two bases have degree at most $`2sD_0`$. The product of two difference bits costs $`4sD_0`$. Gating this by the sum of bases or its complement costs at most $`6sD_0`$. Each alias and each polarity change preserves the bound.

Let $`H=\max(1,h)`$. For each physical position $i$ consider the failure polynomial

```math
 F_i(S,u)=(X_i+Y_i)\big(1+C(X)+C(Y)\big).
```

All readings depend on $`S,u`$. For fixed $u$ this has degree at most $`R=(1+H)D`$ in $S$, since an arbitrary table on $h$ bits has multilinear degree at most $h$. The expression is invariant under exchanging the two words, vanishes on a dormant pair and vanishes at **all** positions of an active pair exactly when the cut separates it. Using $H$ charges even a plain parity. For instance the displacements $`00,01,10,11`$ in order on a two-bit section are linear, but the parity of both bits separates every active pair of weight one and fails at weight two.

It suffices to test $`|S|\le R`$. For a multilinear polynomial the value at a set is the sum of its coefficients on all subsets. If all the test values vanish, induction on cardinality shows every coefficient through degree $R$ vanishes, and those are all the coefficients. This also shows why deleting dormant points from the linear system is safe. We did not condition the low-degree argument on the circuit being active.

For a proposed $J$, two kernel motions agreeing on $J$ change the parity by the same amount on both words when passing from one motion to the other. The nonlinear readings are unchanged. Thus at most $`2^h`$ offsets per tested $S$ suffice. Compute them by projecting the kernel to $J$ and taking one lift per value. In a linear system one can use the original displacement for each of them and only change the two table indices. This covers even nonlinear positions in the exterior. A position whose readings are identical to another on the tested pairs and motions, up to complement, can be replaced there by the other with a suitable table change. Interpolation certifies the resulting cut.

For $`h\le2`$ there is a shortcut. A position that can move in the kernel is common on each pair. If a two-position table uses that position and one varying name, its only term beyond affine terms is their product. A motion changing the common position then reverses the separation bit on any pair where the varying name changes. Such a table cannot work perfectly. With two common names the correction cancels. We can ignore every moving position at these sizes. For larger $h$ ignoring them could lose the XOR of two common positions that move together.

The cost is polynomial on every print of this grammar. There are at most $a$ basis directions in the section. The number of propagations is at most

```math
 (a+1)^R=2^{O_h((\log k)^3)}=m^{o(1)}.
```

All remaining work uses $`O_h(n^h)`$ choices of $J$, linear algebra and the finite tables. Use $`2d^3\ge K`$ in the code to avoid recovering the precise length of the walk. Decline if there is no incidence chart, too many boundary positions, a failed propagation or $`d\gt 2\,\mathrm{bitlength}(n)^2`$. The same estimate with $`\log n`$ in place of $k$ bounds the test even off promise. Use the arity as part of the input length, or reject oversized arity before allocating arrays if using sparse input. All named positions occur on the promised prints. The callable chooser returns a uniform parity on a decline. Any cut returned is defined on the full Boolean cube. The proof of perfect separation requires the layout and existence hypotheses.

## An alternative with a known source set

The [first implementation](../experiments/one_corrected_parity_on_all_active_dummy_pairs.py) can use just a known source set and upper bounds on the address count and degree. This avoids the fan-out argument if the order is retained. Dense common terms cancel in $`F_i`$. For each cut that expression depends on the affine address and at most $h$ extra early affine forms. So it depends on at most $`t=\min(m,a+h)`$ linear directions in the source seeds, plus offsets.

Use the rank-preserving maps of [Gabizon and Raz, ECCC TR05-108, Lemma 6.1](https://eccc.weizmann.ac.il/report/2005/108/download/#page=17). For completeness the zero-based implementation uses columns

```math
 (z^{ji})_{0\le i\lt m},\qquad 1\le j\le t,
```

for $`mt^2+1`$ distinct choices of $z$ in a binary extension of degree $`O(\log m)`$. For any binary rank-$t$ test, reduce its rows to polynomials with strictly increasing leading degrees. The determinant evaluating them at the $t$ powers of $z$ has a unique highest term by pairing largest degree with largest exponent and so is nonzero. Its degree is at most $`mt^2`$. At least one choice works. Separate each column into binary components in the extension basis. These components still project onto the full binary image, since a binary dependence of the projected rows would hold over the extension. Lower ranks can first be extended to $t$. Testing subsets of at most $R$ columns for each choice of $z$ thus suffices by the same interpolation. This takes $`m^{1+o(1)}`$ propagations.

The searches for XOR recovery in SAT, affine-source extraction and rank-preserving matrices changed two steps. [Soos, Nohl and Castelluccia, SAT 2009, Sections 3.1–3.2](https://www.msoos.org/wordpress/wp-content/uploads/2011/03/Extending_SAT_2009.pdf#page=4) support taking clause patterns together and using elimination. The proof here uses all linear consequences of each small scope. The [rank lemma](https://eccc.weizmann.ac.il/report/2005/108/download/#page=17), also discussed in [Forbes and Shpilka, version 1, Section 4](https://arxiv.org/pdf/1111.0663v1#page=17), removed an enumeration of all seed directions through a growing degree. The shuffled implementation further removes the source set using the actual clauses. The cited steps supply neither a choice of correction nor a reason a simultaneous cut exists. Priority remains open.

## A high-rank test beyond repetitions

Take full address rank $a$. For example use the eight-clause [four-bit source](../experiments/one_corrected_parity_on_all_active_dummy_pairs.py) on disjoint blocks. Before translation its forbidden assignments are the endpoints of

```math
 (2,3),(4,5),(6,7),(8,10),(9,13),(11,15),(12,14),(1,3).
```

Each edge differs in one bit, so one ternary excludes its endpoints. Only zero survives. On each scope the permitted patterns affinely span the whole three-bit cube. The most used direction changes the low bit and excludes four patterns on the other bits, leaving $`0,4,5,7`$ there. These span by affine differences. The other directions exclude at most three patterns apiece. Translate each block to any desired word. Take the first $a$ bits as the address, distributing each linear form over its allotted rows. Thus conditioning on all the local source equations still leaves full rank. More generally the construction needs only the address range below, and imposes no other structure on the source.

Use coordinates numbered from zero. Write $j$ for the two low address bits as an integer. On coordinates $`1,2,3`$, set $v$ to the corresponding unit vector for nonzero $j$, and to all ones for zero. With low and high bits $`l,b`$ these three entries are $`1+b,1+l,1+l+b`$. On the other $`d-3`$ coordinates use distinct remaining address bits as a tail. Ignore one bit. The first two flips are $j$ and $`\tau(j)`$ where the low and high bits of the second are $`b,l+b`$. This cycles $`1,2,3`$ and fixes zero. Use equal flips in each remaining step pair.

These data occur on the exact grammar. Each specified bit is affine in the address. For any public nonzero binary coordinate functional on the field, multiplication by a variable coefficient gives all binary linear functionals by nondegeneracy. Solve a binary linear system for that coefficient and add a constant for the desired bit. Leave higher coefficients zero, including all unused share and pad polynomials. The printer keeps the entire multiplication circuit. Pick a true address with nonzero $j$, for example $`j=1`$. The required independence holds.

At each fixed tail the active readings give the three edges of a triangle on the three array patterns. A plain parity on the full word restricts on their differences to one parity of the array, since every other bit is common within each pair. It cannot cut all three edges. But let $B$ be the computed first-step indicator for index one. This is an actual equality-output wire. On the original orientation use

```math
 C(X)=X_{33}+B\,X_{11}.
```

For $`j=1`$ the second term changes, while for $`j=2,3`$ the first term changes and the second vanishes. The zero case is dormant. A signed permutation transports the rule, up to an irrelevant constant. The algorithm discovers a working rule without these labels.

On uniform dummy sources the true chord occurs with probability $`p=2^{1-d}`$. Indeed the diagonal and one row of the displacement recover its unordered endpoints. Only the correct $j$ and tail work. The [earlier square sampler](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#one-parity-distribution-for-all-the-edges) uses only edges on observed vertices. If the true tail never occurs on an active sample, both true endpoints are absent. The Fourier coefficient on the true chord is then zero by the earlier three-edge rule. The chance of seeing any active sample on that tail among $N$ repetitions is at most $`3Np`$. Thus even its absolute excess is at most $`3Np/2`$, negligible for polynomial $N$. This comparison is specific to that sampler. A random balanced cut of the three visible diagonal vertices could already attain two thirds if told which triple to use. In the block example the true source is also easy by separate inspection. The point of the algorithm is the simultaneous guarantee **without** those inputs.

## The first obstruction

Suppose all unordered pairs of distinct unit vectors are attained as the two latent vectors. Then the varying cells lie only on the diagonal. If the correction has no common positions in it, it gives a two-coloring of the unit vectors and fails on a triangle as soon as $`d\ge3`$. Otherwise it touches at most $`h-1`$ varying positions. At $`d\ge h+2`$ there are three untouched vertices. On their three edges the correction cancels and the same obstruction applies even though common positions depend on the edge.

This happens on the actual small print with $`d=a=4`$, $`h=2`$, two flips and four coefficients per polynomial. On the [fixed tower](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py) encode the first index by the low bits of $`5x,10x`$ and the second by those of $`x,2x`$ for address $x$. The low bit of $`3x^3+15x`$ equals the product of the first two index bits, checked for all sixteen elements. Therefore the four indicators of the first index can be implemented as the four base bits. The two indices take all sixteen ordered values, with twelve active and four dormant. There is no perfect simultaneous two-position correction. A balanced diagonal cut still wins with probability $`2/3`$ on each active input. This disproof of perfection leaves the inverse-polynomial target open.

## Checks and limits

The source-only [filter](../experiments/filtering_the_public_prefix_before_choosing_its_difference.py) at `87e83ef7b` also improves ordinary sampling whenever the address image of the local affine superset has small rank $r$. Gaussian elimination sends uniform seeds onto that affine space with equal fibers. Thus the true displacement has probability at least $`2^{-r}`$ and all earlier sampling estimates apply. Explicit pins and a nonsingular four-row parity system each forced the correct answer on 76,206 names. A 135-name source on 80,660 total positions retained a wrong prefix with the right displacement. Hiding one through four pins behind [contradictory cores](../experiments/testing_unequal_private_dimensions_on_two_signed_words.py) on 79,742 total positions lowered the single-trial excess successively to $`1/4,1/8,1/16,1/32`$.

The section checks at `a997fd92f` and `d71b285f6`, updated at `e73368ba7` to include the degree cost of the linear term when $`h=0`$, passed in an extracted signed tree. The implementation uses finite smaller parameters for the tests. The polynomial statement above uses growing parameters.

* All 1,953 unordered pairs of distinct nonzero six-bit rows had a full-rank projection in the 25 tested matrices.
* The triangle and plain controls each had 19,884 names and 83,503 clauses. The four-index obstruction had 50,436 and 212,143. Each of six signed shuffles with no positions supplied returned the expected decision and recovered exactly the four address positions. The positive cuts were checked directly on the actual satisfying assignments and every dummy.
* Adding four independent source directions gave 20,020 names and 84,039 clauses. Sixteen probes sufficed to find a cut separating the 192 active pairs out of 256. The kernel test matched expansion in 100 additional small systems. In a separate three-edge control a two-position correction works on one section but fails across the offsets, while three positions suffice.

[Lean](../lean/CorrectedCutsOnLightSections.lean) at `eaa4d0801` reuses [HiddenSides.smallWords](../lean/TheTwoSidesOfAHiddenParity.lean), the first result of the [recorded search](../metrics/lean-search-benchmark/captures/corrected-cut-on-light-address-sections.json). `LightSections.representatives` proves the passage from tests of the indicated weight at representative offsets to all active pairs. Its assumptions include the individual degree bounds and common offsets. It proves the composition with the entire truth table and the parity, including the dormant case. It leaves the circuit reading, degree audit and numerical complexity arguments to the proof above. Lean 4.19.0 with `--trust=0` reports only `propext`, `Classical.choice` and `Quot.sound` for the three printed declarations.

```sh
python3 -B experiments/filtering_the_public_prefix_before_choosing_its_difference.py
python3 -B experiments/one_corrected_parity_on_all_active_dummy_pairs.py
python3 -B experiments/choosing_the_parity_after_shuffling_every_address.py
R=$(mktemp -d)
cp lean/{TheTwoSidesOfAHiddenParity,CorrectedCutsOnLightSections}.lean "$R/"
cd ../math
for f in TheTwoSidesOfAHiddenParity CorrectedCutsOnLightSections
do
  LEAN_PATH="$R:$(lake env printenv LEAN_PATH)" lean --root="$R" --trust=0 -DwarningAsError=true -o "$R/$f.olean" "$R/$f.lean"
done
```

The unproved link is a uniform inverse-polynomial gain on the true pair on **every** promised formula, including those lacking a simultaneous cut. The signed-history consequence of such a reader and both class objectives are unchanged.
