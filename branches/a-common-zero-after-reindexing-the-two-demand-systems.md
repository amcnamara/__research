# A common zero after reindexing the two demand systems

**The first exchange still excludes the opposite marker. The second one gives a complete opposite word on either signed input.** This is a decision from the jointly indexed kernels followed by an extension in the indexed signed base printer. In particular a negative answer to the common-zero test can be a genuine ambiguity of the instance. The second exchange lies outside the one-marker promise.

At growing length, even a polynomially checkable lower bound of logarithmic order on every nonzero check support leaves the decision NP-hard in the direction that asks for a pair without a common zero. A separate randomized construction gives a high-probability linear lower bound. The latter construction assumes the support promise when calling a solver. Neither hardness result prices finding the honest marker in protected inputs.

## Aligned test

Use the [two charges](how-many-numbered-demand-totals-can-share-one-boolean-placement.md#the-two-charges). There are $n$ groups of 133 Boolean sites, sixty tokens of each sign per group and one public ordering shared between the fields after the [alignment](../experiments/relative_indexing_of_numbered_common_zero_kernels.py) at `040d92aed`. Let $`z_i`$ count positive sites in group $i$ less sixty. The realizable range is the integer interval from zero through thirteen. At trial $`\beta`$ and printed sign $`\kappa`$ the systems in their original orientation are

```math
 A_q(z+(\beta+\kappa)\mathbf 1)=0,\qquad q\in\{3,5\}.
```

The honest trial permits $`z_i=13\kappa`$ everywhere. At the opposite trial the input to the check matrix is $`z+\mathbf 1`$. A whole-group reversal changes $`z_i`$ to $`13-z_i`$, so $`z_i+1`$ changes sign modulo fifteen. Joint signed permutations preserve common zeros. A permutation in just one field need not.

A group entry $`(j,b)`$ denotes the event that numbered Boolean label $j$ has value $b$. In the field expansion substitute $`x_j=1-b+(2b-1)t_j`$ with $`t_j`$ the indicator of that event. The [solver](../experiments/joint_cover_on_reindexed_demand_checks.py) checks that each collapsed row is constant in coefficient throughout each signed group and vanishes at group counts 59. Thus that row is homogeneous on $`z+\mathbf 1`$. This check uses both the coefficients and the affine constant. It is only a test of the chosen trial. When the honest trial happens to pass the same centering test, the honest word itself supplies a pair.

Given these rows, find bases for $`K_q=\ker A_q`$ by elimination. Enumerate every line of each nontrivial kernel by normalizing its first nonzero message entry to one. For a zero-dimensional kernel use the zero word alone. A witness with one zero word can replace it by any nonzero word of that kernel if available. Scaling by any nonzero field element preserves the set of zeros. Thus these enumerations decide the question including the two axes. For each coordinate store a bit set of the representatives on the smaller list that are zero there. For each representative on the larger list remove the union of these bit sets over its zero positions. An empty remainder for every representative certifies a common zero in every pair. Any survivor $`(u,v)`$ gives

```math
 z_i=((10u_i+6v_i)\bmod 15)-1.
```

The residue is between one and fourteen precisely because the two entries do not vanish together. The converse follows by reducing $`z_i+1`$ at each prime. For dimensions $`k_q`$, the cost after elimination is polynomial in $n$ times $`L_3L_5`$, with $`L_q=\max(1,(q^{k_q}-1)/(q-1))`$. Only the smaller list and its masks need to be retained. This is a polynomial decision when both dimensions are logarithmic. The general negative certificate here is exhaustive and can be exponential.

## Extension and tied pools

In each genuine group choose any $`60+z_i`$ members and return the underlying signed bits. At either polarity place the sixty different tokens on the first sixty available sites of that polarity. Fill the successive prefix variables by the OR of the leaves already seen. Both banks are feasible, no two equal-polarity tokens use the same site, and the two signs select disjoint positions. Use the actual printed order when filling the private variables. On each check, the blocks of 135 signs and sites contribute the specified residues. Fill the successive links by canceling the running residue. Its final value vanishes by construction. Within each linked module use the [forest completion and local indicators](../experiments/check_common_zeros_against_four_numbered_demand_rows.py). The [signed lift](../experiments/check_both_alignments_on_dense_signed_placements.py) tests the header and every resulting triple, including twists in the maps of local literals. This costs polynomial time after the choice and uses the indexed base layout. It does not infer that layout from an arbitrary normalized matrix. Separate access to the packet equations and to the true token pools is an explicit premise here.

There is a failure if equal columns are split by the field equations alone. Take the single row $`(1,1)`$ at both primes, the base printer's seed 2 and either printed sign. The two recovered pools get excesses $`(13,0)`$. The numbered site bits pass both field systems and the linked controls. On the actual two pools the positive counts are **57 and 76**. Neither bank pair can be filled on this assignment.

For a nonzero class of equal columns up to joint sign, take one common column orientation and the actual partition of its labels into pools. Unsigned membership suffices here because choosing the opposite orientation of an entire pool leaves its allowed counts unchanged. For zero columns one needs independent orientation information or a separate choice using the token layout. Write $`p_i`$ for the current positive counts in the common orientation, $`c_i=\min(73,\max(60,p_i))`$, and $`T=\sum_i p_i`$. When the arbitrary field split used that orientation, its counts imply $`60h\le T\le73h`$ for $h$ pools. The exact minimum number of site changes at a fixed feasible new sum $`T'`$ is

```math
 \sum_i |p_i-c_i|+\left|T'-\sum_i c_i\right|.
```

Indeed, every allowed target path on the integer line passes through $`c_i`$. The triangle inequality gives the bound and moving from the clamped counts in just the required direction attains it. Each count adjustment of one costs exactly one site bit. Set $`T'=T`$ to preserve both field rows. For a weaker requirement preserving the class sum only modulo fifteen choose the feasible congruent total nearest $`\sum_i c_i`$. Both rules concern the specified class totals. A global repair allowed to change totals in a coupled nullspace could be cheaper.

The [tied-column replay](../experiments/replay_common_zeros_from_tied_numbered_columns.py) moves six site bits, obtaining 60 and 73. Both complete 90,338-bit assignments pass 1,338,138 clauses apiece. Across the 3,436 ordered pairs of counts in the range zero through 133 with feasible original total, both formulas match exhaustive minimization. The congruence rule strictly saves edits in 1,272 cases.

## The two exchanges on the original names

Keep the ternary positions fixed. Exchange quinary position zero with one or two using the [same 110-group instance](how-many-numbered-demand-totals-can-share-one-boolean-placement.md#finite-discriminator). The ranks are 105 and 106, so the two lists have 121 and 156 entries.

| Zero-based exchange | Projective pairs with exactly one common zero | Pairs with none | Opposite placement |
| --- | ---: | ---: | --- |
| $`(0,1)`$ | 30 | 0 | impossible |
| $`(0,2)`$ | 25 | 1 | verified at both printed signs |

One replay independently permutes groups, flips their orientation and shuffles their members. Another supplies `align` only the projected sparse numbered rows from `Dense.numbered`. It recovers 110 unambiguous groups beginning with the three entries $`(11,1),(15,0),(103,1)`$ in the first group. The solver receives only its two check matrices. At the second exchange the recovered excesses use all fourteen values. The returned site assignments lift to 11,234,842 named bits on each print. The first sixteen SHA-256 digits of the opposite words, one byte per bit in variable order, are `7e89c7ac1b88e73a` and `edb62d62819496af` for printed signs zero and one. Each passes all 131,567,638 clauses, including the 71,063,780 module clauses in 3,785 packets. The independent orientation replay also verified both honest signs at each exchange and changed 7,370 raw site bits for each opposite extension. These are full base clauses before regularization. The protected difference comparison applies only where the wrong placement is impossible.

## Large check supports with a deterministic test

Consider the language of pairs of ordered matrices admitting kernel words with no common zero. Membership has the two words as witnesses. The basic [graph tension correspondence](https://jeremymartinmath.github.io/papers/colorings.pdf#page=2) uses one position per oriented edge. At each prime take as kernel all differences of vertex labels along the edges. Two words without a common zero are exactly a proper coloring by fifteen colors, using the two labels as color coordinates. A join with a fresh twelve-clique converts [graph three-colorability](https://www.sciencedirect.com/science/article/pii/0304397576900591) to this problem. Both fields and their shared edge order are public. Elimination converts kernel generators to check matrices.

We strengthen this baseline to exact kernel dimension $`N/100`$ at both primes and a polynomially verifiable lower bound of order $`\log N`$ on the support of **every nonzero linear combination of checks** (meaning every nonzero resulting vector). Here $N$ denotes the new length. The complementary common-zero question is coNP-hard on the same inputs.

Let $d$ be the joined graph's edge count. Use $`m=2000+200\lceil\log_2(d+1)\rceil`$ and $`N=md`$. For each prime build a length $m$ auxiliary space $`B_q`$ with dimension $`m/100`$, with a prefix subspace $`P_q`$ on the first $`m/200`$ independent generators. Every pair from the two full spaces must have a common zero. Require additionally that the minimum support in $`P_q^\perp`$ exceed $`\delta m`$ for $`\delta=2^{-18}`$.

The [earlier conditional expectation construction](how-many-numbered-demand-totals-can-share-one-boolean-placement.md#existence-and-generation) works with this shorter prefix. For independent uniform generator entries, a union bound on the expected number of bad events is

```math
 15^{m/100}(14/15)^m+
 \sum_{q\in\{3,5\}}\big(q^{m/100-m}+2^{m/512}q^{-m/200}\big)\lt1.
```

The first term also bounds pairs with a zero message because they are even more likely to have a common zero. The next term counts dependencies. For the last term the number of candidate nonzero sparse vectors is bounded by $`x^{-\delta m}(1+14x)^m\le 2^{m/512}`$ at $`x=2^{-14}`$. Orthogonality to all prefix generators costs $`q^{-m/200}`$. To see the displayed strict inequality use $`30(14/15)^{100}\lt1`$ and bound the negative powers of each prime by the corresponding negative powers of two. Each term is decreasing and below a tenth at $`m=2000`$.

Reveal both new generator columns at each step. For each dependence or missing-zero event, a prefix either kills the event or leaves the appropriate independent one-column probability raised to the number of remaining columns. For the last term use the uniform cost just given while a nonzero coefficient remains unexposed, and the actual indicator thereafter. Enumerate all column choices and take one minimizing the exact conditional sum over all events. This takes $`2^{O(m)}`$ operations on rational numbers of polynomial bit length, polynomial in $d$. The final event count is integral and below one.

In each prime's new kernel insert the old words repeated constantly across each corresponding block of $m$ coordinates. Add the direct sum of the prefix subspaces on these blocks. The dimension is at most $`d+N/200\le N/100`$. Extend to dimension $`N/100`$ using individual generators from the direct sum of the full spaces, which already has that dimension. Any old covering pair, meaning two words with no common zero, still works with auxiliary words zero. Conversely, in any decomposition of a new pair, if the two old words share a zero at an edge then that block consists entirely of auxiliary words from $`B_3,B_5`$. These share a zero. Therefore the extension is exact in both directions.

For certification restrict all printed checks to each consecutive block and take their span. The span lies in $`P_q^\perp`$. Test the claimed minimum by enumerating all nonempty subsets of size at most $`\delta m`$ in the block and checking by elimination whether any nonzero vector of the restricted span is supported there. Any global nonzero check has a nonzero restriction somewhere. This is a deterministic sufficient test with at most $`2^m`$ subsets per block, using the printed order alone. Block size is recoverable by trying positive divisors with the stated formula. Thus the no-common-zero-pair decision remains NP-complete when restricted by this polynomial test and the two dimensions. On inputs passing the test the universal common-zero decision has the dual coNP-completeness statement. The test need not accept every high-distance code in an arbitrary order.

## Linear support as a promise

The next reduction has one-sided correctness for the **unrestricted algebraic language** and a separate small chance of leaving the support promise. Start with $d$ edges as before. Use 105 copies of each edge and $`19d`$ copies of every edge of one disjoint fifteen-clique. Copies of an edge share their vertex labels. There are $`N=2100d`$ coordinates. The rank $h$ of the old differences at either prime is at most $`d+14\le 2d`$. Append $`r-h`$ independently sampled uniform generator rows at each prime where $`r=N/100=21d`$. Output their combined annihilators, computing bases by elimination. Every original coloring extends by a proper labeling of the extra clique and by zero fresh messages. The probability of failing to reach dimension $r$ or of having any nonzero check supported on at most $`\delta N`$ sites is at most

```math
 \sum_{q\in\{3,5\}}\left(q^{r-N}+2^{N/512}q^{-(r-h)}\right).
```

A dependence uses some fresh row since the old rows are a basis. A sparse check must annihilate each fresh row. Both bounds decay exponentially since $`r-h\ge19d`$.

For old NO inputs, two zero fresh messages cannot remove all common zeros. For any fixed pair with both fresh messages nonzero the probability of removing them all is $`(14/15)^N`$. If only the ternary fresh message is nonzero, the old quinary labeling of the added clique has at least fifteen monochromatic edges by balancing five classes of fifteen vertices. This forces at least $`285d`$ quinary zeros, giving at most $`(2/3)^{285d}`$. If only the quinary fresh message is nonzero the ternary labeling has at least thirty monochromatic edges. The bound is $`(4/5)^{570d}`$. Each case costs at most $`30^{-r}`$, since

```math
 30(14/15)^{100}\lt1,\qquad 30(2/3)^{12}\lt1,\qquad 30(4/5)^{24}\lt1.
```

There are only $`15^r`$ message pairs. The chance of a false covering pair is at most $`2^{-r}`$. The sampling costs polynomially many field operations. Independent uniform entries can be obtained from fair bits by rejection with a polynomial cutoff, charging the exponentially small timeout probability separately.

A polynomial algorithm for the promised decision would therefore put NP in BPP by running it with a clock and counting out-of-promise draws as possible errors. Standard witness verification also gives RP by amplifying the Boolean decisions, fixing successive SAT bits and testing the returned word. This implication needs a solver. The argument does not certify linear check support deterministically on each random draw. The growing reductions address the aligned decision, even on instances that admit both placements. They give no lower bound for reading the one protected marker and no implication from $`P=BQP`$ alone.

## Reproduction and verification

```sh
python3 -B experiments/check_both_alignments_on_dense_signed_placements.py
python3 -B experiments/replay_common_zeros_from_tied_numbered_columns.py
python3 -B experiments/growing_check_support_at_a_common_demand_zero.py
lean --trust=0 -DwarningAsError=true lean/CenteredGroupExcess.lean
```

The [finite growth tests](../experiments/growing_check_support_at_a_common_demand_zero.py) check the old incidence count on all complete graphs from two through four vertices and the exact probability constants above. In a smaller block control, the two 110-column systems have restricted distance at least three before shortening. Removing one generator direction chosen outside the columns leaves distance exactly two in each case. Repeating the old clique labels on 11,550 and 13,200 coordinates gives zero holes on fifteen vertices and one hole on sixteen. The good inner pair preserves the latter obstruction. The bad inner exchange contributes a disjoint pair on the lone hole, producing a false positive. These are structural checks, with different rates than the asymptotic construction. The large-length results are proofs.

Signed checkpoints are `7cddb0c97` for the aligned test, `848059f59` for the first signed scoring, `1803ab4b7` for the joint replay, repair and Lean and `e83372e5f` for the growth checks. [Lean 4.19](../lean/CenteredGroupExcess.lean) verifies `crt`, `recover`, `flip`, `blockObstruction` and `nearest` in namespace `CenteredGroupExcess` with trust zero. Dependencies are at most `propext`, `Classical.choice` and `Quot.sound`. These cover the residue equivalence, reversal, preservation of an outer zero and the cost identity at one site. The sampling and runtime arguments, projection and printer remain mathematical or executable checks.
