# Which integer count is needed on the two signed slot tests?

December 15, 2026. Family 947. The [two sets of odd demands](choosing-the-same-slots-for-two-sets-of-odd-demands.md) admit two separate matches on the rejected trial. On the same public clauses one can recover a joint capacity violation without finding the vertices of a representing graph. A deterministic procedure compiles the violation to a formal binary polynomial calculus proof of degree three with binary gates.

**On the three-spare cyclic family even ordinary degree three suffices.** A second procedure proves this by multiplying by one tentative event at a time. Its only extra names are affine abbreviations, removable at the same degree. Every original clause has three distinct variables, so a lower cap cannot even use one clause. Field equations alone are consistent. This gives the exact degree on the rejected trial. It leaves the cost of general mixed guard problems open.

## Where the counting test begins

Grant the [public local recovery](choosing-a-witness-by-matching-hidden-odd-demands.md) and [formal local compilation](compiling-the-failed-matching-from-the-numbered-clauses-alone.md). The first input is an ordered sequence of signed triples. Recover the independent local coordinates and keep all linking affine equations. In local coordinates $`U_j`$ the latter have the form

```math
\sum_{j=1}^{m} B_j U_j = y
```

over $`\mathbb F_2`$. Each slot has seven points forming an affine simplex of dimension six. Their images in $`M_j`$ under $`B_j`$ are distinct. Use the [generator](../experiments/two_families_of_odd_demands_on_the_same_slots.py) with three odd spares, no neutral entry, and either setting of its extra left label. In a source presentation each menu consists of three shared spare units and four pairs in a two-by-two rectangle. The solver may have applied a common injective linear change on differences and independent slot translations, with the corresponding change of target. The proof requires the local reader's hypotheses. The derivation on the source family itself also works with the generating coordinates.

There are $`m=2t+2`$ slots for $`t\ge3`$. In the first $t$ slots the left labels are the cyclic adjacent pairs of $t$ special demands. Their partners are ordinary right labels. In the next $t$ slots the roles reverse. Both remaining slots use only ordinary pairs and spares. At the zero pin each special demand and every spare is odd. At the one pin one special right demand is exchanged for an ordinary right demand. The [joint reader](choosing-the-same-slots-for-two-sets-of-odd-demands.md) already supplies witnesses and a weighted matching decision. In a named representation with all demands saturated the flow comparison is classical, as in [Ford and Fulkerson on systems of representatives, page 79](https://doi.org/10.4153/CJM-1958-009-1). The question here is what one must prove from the printed clauses. Searching for violated redundant parity constraints in arbitrary codes has a different objective and a hardness result [in Puchert and Tillmann, Theorem 1](https://arxiv.org/pdf/2004.03387#page=2). We use a restricted list with exact parity and slot bounds.

## Finding odd sets without a representation

An event is a slot and one of its menu entries. A set $T$ of events is usable if a common linear functional $d$ and local bits $`b_j`$ satisfy

```math
\begin{aligned}
[(j,v)\in T]&=d\cdot v+b_j &&(v\in M_j),\\[0pt]
d\cdot y+\sum_j b_j&=1.
\end{aligned}
```

[Subtract one base point per menu](../experiments/finding_a_common_capacity_from_sparse_odd_probes.py) and solve by binary elimination. Check the second equation on the returned solution. Its value is unique whenever the translated target belongs to the span of differences. This holds on both trials. Indeed the one pin is feasible. To get the change in the target, add a special right pair to an ordinary pair through the same spare, cancelling that spare. Correct the ordinary left coordinate along the adjacent pairs in the second bank, and the ordinary right coordinate along the first bank. Each ordinary cycle spans every even change on its labels, including with the optional extra label. Thus the two targets differ by a sum of within-slot differences. Outside this promise the procedure can decline.

* The four pair entries are the unique zero-XOR quartet of distinct entries in their slot. A spare cannot occur in such a quartet. In the complementary triple label each entry by the XOR of the other two. These labels are invariant under slot translation and match the three spare occurrences across slots. Check each of the three resulting dense sets for odd parity.
* For each pair of slots try two of the four rectangle entries in each, in all $`36\binom m2`$ ways overall. Retain all usable sets. These include the supports of the $`2t`$ special labels at the zero pin. Each of those labels occupies exactly two positions in each of two slots. Their supports are disjoint because the banks are separate. No choice of orientation or of row names enters this search.

## A polynomial count even with ambiguous supports

The [implementation](../experiments/finding_a_common_capacity_from_sparse_odd_probes.py) tries disjoint sparse tests first. Here is a fallback requiring only a distribution on the sparse tests with each event used with probability at most $`1/s`$ for $`s=m-2`$. The disjoint supports just proved give such a distribution. It need never be computed.

Let $D$ be the union of the sparse supports. After $q$ choices let $`c_x`$ be the number using event $x$, with price $`d_x=\max(0,s c_x-q)`$. Choose a set minimizing the sum of its four prices. Averaging against the stipulated distribution gives

```math
s\sum_{x\in T}d_x\le \sum_{x\in D}d_x.
```

Increment all selected loads. For a selected price the increase is at most $`s-1`$. A skipped price decreases by one down to zero. Thus the increase of the sum of squares is bounded by

```math
2s\sum_{x\in T} d_x -2\sum_{x\in D}d_x+C\le C,
\qquad C=4(s-1)^2+|D|-4 .
```

Stop when $`q\gt(s-1)R`$ for $`R=\max_x c_x`$. This happens by $`q=(s-1)^2 C+1`$. Otherwise the maximal load has price at least $R$ and $`q^2\le(s-1)^2 R^2\le(s-1)^2 q C`$, impossible. [Lean checks the step and stopping inequalities](../lean/RepeatedOddProbeCapacity.lean) given the displayed price and energy bounds. The averaging and iteration are the mathematical argument above. At the first crossing $`q=(s-1)R+1`$ and $`R=O(m^3)`$ since $`|D|\le4m`$. Append $R$ copies of each dense test. There are $`mR+1`$ odd tests and at most $R$ uses of each event. This is a certificate even if the tests repeat. A failed partial search gives no rejection.

## Two compilations on the original clauses

The [producer](../experiments/proving_the_slot_count_from_local_signed_indicators.py) reconstructs every local coordinate with binary XORs. The [independent checker](../experiments/replay_a_printed_cubic_extension_trace.py) ranks the input names, generates all added clauses and field equations and checks the final constant one. Multiplications count before any cancellation, including repeated powers. Each new XOR costs four ternaries. Each new AND costs three using a proved false pad. Logarithmic depth below counts ANDs from original variables, with affine gates free only in that measure.

Interpolate one affine indicator per simplex point. Name all seven, even when some are not needed. Prove the cross products of distinct indicators in one slot zero by the local cubic closure of the [Hall compiler](compiling-the-failed-matching-from-the-numbered-clauses-alone.md). To see why it applies here, before mixing the guard equations are $`x_i\sum_{h\gt i} x_h=0`$. For fixed $i$ go downwards in $j\gt i$. Multiply by $`x_j`$ and cancel the larger terms by the pair equations already obtained within the suffix. Reduce the square by its field equation. Hence every pair product vanishes at cap three. After Boolean reduction every quadratic vanishing on zero and the units is a sum of these products. Invertible affine changes preserve this derivation by linear expansion and field reductions. The producer verifies the equations by elimination from the actual gate rows.

For each test the sum of its indicators in a slot equals $`d\cdot B_j U_j+b_j`$ on all local points. This is an affine identity by the simplex property. Add these identities to the corresponding sum of the global rows. Thus the required odd parity is proved for each test before it is used. Dense coordinate and interpolation costs are polynomial, including the stored elimination coefficients and every private wire.

**With counting.** Mark exactly one true occurrence per odd test using the [balanced parity trees](near-linear-cubic-counting-proofs-for-the-even-matching-graphs.md). At a marked node of odd parity exactly one child has odd parity. Its mark is the product of its parity with the incoming mark. For each event route its successive appearances to different copies of its own slot. Thus no copy sees the same event twice, and marks there are pairwise incompatible. Fill each copy to count one with the complement of the parity of its marks. Compare the two orders of the marks by the same binary count and permutation proof. The test count $`mR+1`$ plus the fills would equal the slot count $`mR`$. The comparison has a final column above the fill word, so the putative all-ones difference fails there. The [implementation of this comparison](../experiments/proving_the_tutte_deficit_on_the_original_even_edge_bits.py) proves the carry and permutation steps in degree three. There are $`O(mR)`$ occurrences, at most seven marks per slot copy. After preparing the parities and exclusions the counting portion uses $`O(mR\log(mR+2))`$ gates and operations with $`O(\log(mR+2))`$ multiplicative depth.

**With one tentative event.** Use all the sparse tests, even the ones omitted by a successful packing. For each event $x$ derive products $`xz=0`$ for unavailable alternatives $z$. Initially these include all other points in its own slot and all points already globally deleted. Multiply a test parity by $x$. If all surviving events $A$ lie in one slot this gives

```math
x\Big(1+\sum_{a\in A}a\Big)=0 .
```

Multiply by any event outside $A$ in that slot and cancel by the known pair exclusions times $x$. This makes the new product zero at degree three. If $A$ is empty the earlier equation deletes $x$ altogether. Repeat until stable. Every advance deletes a point globally or forbids one under the present trial, giving a polynomial procedure.

Trying any spare point at a special slot removes both incident demands from that slot. Follow the cycle in one direction. The adjacent special label must now use its other slot, which excludes the next label from there. Repeating gives a label with neither position available. This uses the disjointness of the two pairs of events carrying the two adjacent labels at each step. It works independently in each bank, and extra exclusions can only hasten the contradiction. All spare points at the first $`2t`$ slots therefore disappear. At either remaining slot, trying one spare forces both others to the opposite slot, where their events are incompatible. A whole odd test vanishes. No AND names are needed.

Remove every new affine name by substitution back to original variables. Its field equation reduces by original squares, and each added XOR clause becomes a polynomial of degree at most three vanishing on the Boolean cube. Reducing repeated powers at that cap leaves the zero multilinear polynomial. Multiplication by a substituted affine form expands into scalar and single-variable steps. With cap three this expansion has polynomial size. Together with the degree of every original proper ternary this proves the ordinary claim.

## Replays

Run [the two-trial script](../experiments/check_odd_probes_on_the_two_signed_slot_trials.py) with the [graphic comparison executable](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope) set by `CMR_GRAPHIC`. The proof producer itself needs no graphic executable. The earlier rooted and all-differences graphic readers decline on both trials in both layouts. The first has 104,573 original clauses. Enabling the extra left label gives 113,577. On the wrong pin each has six sparse tests plus three dense ones on eight slots. All four counted proofs use one copy. Here are checked costs including all generated names, with operations counted in the compact affine or counted trace before removing abbreviations.

| Layout | Sign | Method | Extra clauses | Total names | AND depth | Operations |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| First | 0 | Affine | 3,768 | 27,370 | 0 | 232,982 |
| First | 0 | Count | 52,340 | 41,188 | 10 | 445,958 |
| First | 1 | Affine | 3,768 | 27,370 | 0 | 232,977 |
| First | 1 | Count | 52,142 | 41,132 | 10 | 444,504 |
| Extra | 0 | Affine | 3,636 | 29,587 | 0 | 252,593 |
| Extra | 0 | Count | 51,986 | 43,342 | 10 | 464,086 |
| Extra | 1 | Affine | 3,636 | 29,587 | 0 | 248,421 |
| Extra | 1 | Count | 51,986 | 43,342 | 10 | 459,921 |

On each repair exactly four old clauses change. The public reader produces a word. Extending it through the negative proof's gates satisfies all old and added clauses. Eight test supports are hit once, the ninth never. Each slot copy has one mark, the fills are zero, and the refutation fails. These are checks on a returned word. They do not assert that every positive helper is forced before the primary bits are chosen.

Direct menu checks ran through $`t=12`$ for both layouts. A shuffled list at $`t=4`$ used 36 sparse tests at maximum load five when the fallback ran by itself. Lean 4.19 at trust zero reported only the standard propositional extensionality and quotient soundness axioms for the two potential estimates. No growth lower follows for an enlarged spare pool from the two-position argument. The last step used exactly three spares on two slots.
