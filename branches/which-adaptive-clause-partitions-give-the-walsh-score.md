# Which adaptive clause partitions give the Walsh score?

December 17, 2026. BIAS, family 947, r1880.

**Even adaptive orders encounter a distinction on the same signed pair.** A program can assign every wrong word to a physical violation with constantly many reads of a bit on each input, on the family below. Requiring the read bound on every path, including paths with inconsistent answers, prevents even a small counting error with $`\alpha\log\log n`$ reads per bit. This matters to the [proposed signed score](charging-several-tensor-orders-for-one-genuine-cut.md#the-step-toward-search). A read-once partition allows a polynomial Walsh evaluation. For the more permissive model even summing one program at frequency zero can count arbitrary satisfying words. The permissive construction on this family uses its layout. It gives no general algorithm for finding the two words.

Grant the distinction between semantic and syntactic reads, including the [separation for ordinary functions](https://homes.cs.washington.edu/~beame/papers/focsbranch.pdf#page=1), and the [regular resolution correspondence](https://logic.pdmi.ras.ru/~dmitrits/papers/tseitin1nbp.pdf#page=2) for deterministic read-once contradiction search. For a selected subset of variables grant also [Mengel and Vinall-Smeeth, December 2026 preprint, Lemma 3.3](https://arxiv.org/pdf/2612.18629#page=5) on disjoint strongly balanced rectangles for deterministic decomposable circuits. Our use requires splitting into many small factors with **overlap**, estimating a signed sum on proper clauses with counting error, and keeping the genuine separation test. We derive the splitting step directly. No priority claim is needed.

## What is counted

Take the [three tests with independent tensor orders](independent-tensor-orders-for-the-true-pair.md#guarantee), including all the input names, counting error and arbitrary low-degree squares. Write the identity as
```math
     p-\beta=\sum_i V_i h_i+\sum_j F_j^2+R.
```
The separation test has the two signed copies with inequality. The other tests include the old address score averaged over the full random measurements and the old residual approximation to one. Replace the clause terms by the following.

* Use binary addition and multiplication circuits, arbitrary real constants and arbitrary unary functions at input leaves. Shared gates are allowed. A parse at the output selects one child at each addition and takes both at each product, unfolding shared occurrences with independent choices. Every parse uses each physical bit at most $`B=\lfloor\alpha\log\log n\rfloor`$ times, with a sufficiently small absolute $`\alpha\gt0`$. Natural logarithms are used. In fact we will only bound the reads at specified slots and their direct copies.
* Replace leaf values by their absolute values and keep the two operations to get the nonnegative majorant $`h_i^+`$. Assume for a fixed $`0\lt\xi\lt1`$
```math
           \max_i\mathop{\mathrm{size}}(h_i)\le 2^{n^{1-\xi}},
       \qquad \sum_i\|V_i h_i^+\|_\infty\le 2^{n^{1-\xi}}.             \qquad (1)
```
The constant $`\xi`$ may be decreased to absorb polynomial factors.

Then **all three impossibilities persist**. In particular no such certificates on the adverse family give a separation guarantee beyond $`1/2+C_h\sqrt k/m+n^{-2}`$ at $`c=1`$. No such partition leaves small counting norm on the old formula. A Boolean partition of the wrong inputs uses polynomial total maximum if there is one deterministic program per physical clause.

To see the adaptive interpretation, replace a bit test by the sum of the two continuations multiplied by their complementary indicators. Each parse traces a path, including paths of weight zero. Thus the restriction here is syntactic. Outputs of a deterministic program indicating the first reported violation have nonnegative majorant at most one. Randomized programs with fixed nonnegative branch probabilities can be treated the same way. So can unambiguous accepting paths. A deterministic decomposable negation normal form has disjoint alternatives at each OR and disjoint input sets at each AND. Replacing these by addition and multiplication gives at most one read and a Boolean majorant.

For a read-once program the Walsh sum of an output can be computed by dynamic programming. With uniform bits, a tested input is fresh in every continuation, and a coordinate which disappears before testing contributes its mean character. One can explicitly equalize the syntactic past sets at merges by testing the missing variables with two identical continuations. Use the union of all past sets at each vertex, disjoint from every future test by the read-once property. Add all missing bits at exits. Each step then averages two signed child values, with the extra literal requirements of $`V_i`$ included when its variables are visited. This explains why the read-once case is relevant to the signed measurement.

## Splitting a circuit with shared gates

Use $`P`$ shared blocks from the [random placement construction](independent-tensor-orders-for-the-true-pair.md#one-distribution-of-placements-works-term-by-term). Mark only their physical slot bits and all direct copies. There are at most $`A P`$ such bits for an absolute $`A`$. Control bits are unmarked. At each gate $`v`$, let $`m(v)`$ be the vector of maximum possible parse multiplicities per marked bit, and $`w(v)`$ its coordinate sum. At an addition take coordinatewise maxima. At a product add the vectors. Hence the root weight is at most $`A B P`$.

Let $`t=\lfloor P/K\rfloor`$ for $`K`$ specified below. A size-$`s`$ circuit expands as a sum of $`(2+s)^{O(1+ABK)}`$ products of $`O(1+ABK)`$ functions. Each factor uses at most $`2t`$ marked bits, and the indicator vectors of the sets used by the factors of a single product sum coordinatewise to at most the root vector. Each whole product is bounded in magnitude by the original majorant at each input.

Here is the expansion. Stop at weight at most $`2t`$. Otherwise, starting at $`v`$, follow the selected summand at addition gates and a heavier child, with fixed tie breaking, at products. Stop at the first edge that reaches weight at most $`w(v)-t`$. A leaf has weight at most one, so the edge exists. Group by this directed edge out of $`u`$. Parallel edges retain separate identities.

The factor on the path strictly above $`u`$ is the sum of products of all sibling circuits taken at product steps, over all the indicated prefixes. Along any prefix the vector sum of these sibling multiplicities is bounded by $`m(v)-m(u)`$ by telescoping. The same bound holds coordinatewise on the union of their supports over paths, and its weight is below $`t`$. If the crossing edge leaves an addition, recurse on the selected child. If it leaves a product, recurse on **both** children. Their weights sum to $`w(u)`$, and both are at most $`w(v)-t`$. In either case the multiplicities promised to the descendants sum to at most $`m(u)`$. This proves the support claim. Grouping partitions the parses, so taking absolute values is paid by the original majorant.

The number of internal expansions below weight $`w\gt2t`$, including the current split, is at most $`2w/t-1`$. This follows by induction. With two internal children use the sum of their weights, with only one use its drop of at least $`t`$. The recursion tree therefore has $`O(1+ABK)`$ vertices. Each internal choice has at most $`2s`$ labels and arity one or two, giving the advertised count. No bound is placed on the effort to evaluate an individual resulting factor.

## Paying for the increasing overlap

We give the estimates because in the [fixed-repetition argument](independent-tensor-orders-for-the-true-pair.md#from-many-overlapping-splits-to-one-exponential-estimate) the exponential rate could be extremely small. Use the same even $`N`$, role bound $`C`$, graph, balanced alphabet, candidate list sizes, marked blocks, $`\eta=\xi/20`$ and size padding. Now take
```math
        \delta=e^{-\sqrt{\log N}},\qquad d=\lfloor\delta N\rfloor,
        \qquad K=\lceil\delta^{-4}\rceil.
```
The same odd interpolation nodes give $`\log U=O(\delta\log(1/\delta)d+\log N)`$ by the explicit factorial estimate, where $`U`$ is the total absolute mass. The character identities used for positivity still hold at every support size $`O(n^{1-\xi})=o(d)`$.

Use the factors of one product as the components to color. Each touches at most $`2P/K`$ blocks. Each block appears in at most $`AB`$ factors. The [candidate properties](independent-tensor-orders-for-the-true-pair.md#candidate-lists) still hold. The tail per role for any set of at most $`2P/K`$ blocks is at most $`\exp(-\Omega(N^{2\eta}/K))`$ by the multiplicative binomial bound. Its product over $`\lceil N^{1-\eta/2}\rceil`$ exceptions still absorbs the union over all block sets and role sets. The expected collision estimate is unchanged. Use the same law, moving collisions to fallbacks.

The total number of edges using a role exceptional on any component or assigned to a fallback is $`O((1+ABK) C N^{1-\eta/2})=o(d)`$. For each other edge the probability before conditioning that one component sees both sides is at most $`4ABC^2/K`$. Selecting $`j=\lfloor d/(4C^2)\rfloor`$ edges with disjoint role sets as before bounds the exceptional probability by
```math
         2\binom{65N}{j}(4ABC^2/K)^j\le e^{-d}
```
for large $`N`$, since $`B/(\delta K)`$ tends to zero. Otherwise at most $`d/2`$ edges are lost. Each remaining edge is split correctly with probability at least $`p_0=2^{-ABC}`$. At fixed values of nonsplit symbols, the product **already** separates into two factors. The same holds after multiplying by the violation indicator. Hence the required rank is one.

Choose $`\alpha`$ small enough that $`p_0\ge(\log N)^{-1/8}`$ eventually, using $`n=N^{1+4\eta+o(1)}`$. In the [complex interpolation step](independent-tensor-orders-for-the-true-pair.md#combining-the-bounds), the width-$`p_0`$ angle strip maps by cosine onto the interior of the ellipse with semiaxes $`\cosh p_0,\sinh p_0`$. Indeed the curves at fixed nonzero imaginary part are the corresponding concentric confocal ellipses, filling the interior together with the real segment. One may take rectangle margin $`b_0=p_0^2/16`$ since
```math
             \frac{(1+b_0)^2}{\cosh^2 p_0}
                 +\frac{b_0^2}{\sinh^2 p_0}\lt1
```
by $`\cosh^2 p_0\ge1+p_0^2`$ and $`\sinh p_0\ge p_0`$. Consequently
```math
        c_0=\tfrac12\log\frac{\tanh(1/b_0+1)}{\tanh(1/b_0)}
                    \ge \exp(-O((\log N)^{1/4})).
```
For example integrate the derivative of $`\log\tanh x`$ over that unit interval. Thus $`\log U=o(c_0 d)`$ and $`c_0 d=N^{1-o(1)}`$. This absorbs (1) and the extra log count $`O((1+ABK)\log(2+s))\le N^{1-2\eta+o(1)}`$. The same counting error and square estimates finish the proof.

## A successful program when only actual paths count

The following scanner shows exactly where the expansion can fail. Give it the layout, so this is an upper bound for the representation. Its state uses $`O(\log n)`$ bits and it can be unrolled to polynomial size. It has no oracle for whether a path can be taken.

First use the old instance with activation bit $`g`$. Use three fixed zero bits for proper padding. One can pin this triple by forbidding the seven wrong tuples, read it once and retain it. Check every short clause by its unpadded version, returning the falsified padded clause when it fails. The proper version of each failure is determined by the retained bits. Sign reversals and reordering merely change lookups.

1. Read $`g`$. Check the selector OR circuits including their required outputs. Verify at most one selected entry in each list and at each shared block by scanning the corresponding selectors and retaining the first selected index, if any. These are the actual pairwise exclusions. Every selector participates in only constantly many scans at this stage.
2. Check each slot triple for its OR and the inactive requirements. Check filler and other pins. Visit each logical binary link. Read the lists at its two ends to find the chosen blocks. Verify **all** joint selector gates for this link by comparing their values to the conjunctions computed from the two chosen indices. If a joint gate is wrong, the two input values together with the wrong output specify a violated defining clause. An internal link can use its one selector directly.
3. At this link read data slots only for the selected combination, if present. Check the corresponding guarded clause. Every other guard at this link is off, since its inputs and gate were checked. Stop at a failure.

Every list has only constantly many incident links, by bounded incidence of the fixed circuits per vertex and the equality chains, even though the constant can be very large. Each chosen shared block represents at most one role by the first scan. Thus each physical slot is queried only constantly often on any actual run. The program also handles $`g=0`$. If all checks pass then $`g=0`$ by the impossible graph, and the old word is the unique inactive one. This scan verifies the controls even on inputs outside the embedded sector.

The rest of the true print can be checked at a constant additional number of reads.

* Use the [private core from 24 partitions](why-an-affine-symmetry-can-fix-both-public-words.md#cores-at-growing-widths) as in the [one-guard source](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). Store the outer guard and scan its marker and private clauses, including the helpers defining its conjunctions. Each private bit occurs in at most 24 original triples. On success the guard, private bits and markers are zero.
* The source is now known to the scanner. Verify the remaining complete gates in order by comparison with the predicted values, retaining the original padding bits as required. At the first discrepancy the inputs are correct, hence the wrong output gives a violated clause. The same check covers copies and unused pins. In the [array](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions), zero-displacement cells have a forced value and the changing cells have prescribed pairwise differences. Read one changing cell. Each remaining changing value follows directly by its relation to this cell. A mismatch gives an actual bad pair clause since the controlling values have already been checked.
* Do this on both copies. Keep the two array choices and check the inequality gates in order including the final requirement. Layout and all predicted constants can be stored in the program itself, with polynomially many positions and constantly many possible choices of the array readings.

If a padding position elsewhere is used repeatedly, its value is stored from the start. The grammar permits the same fixed zero names in all short-clause padding. All these choices can be made before the signed permutation.

Let $`p`$ be the XOR at a fixed differing coordinate of the two copies. This is separation for one permitted parity. Let $`A_i`$ be the indicator that the scanner returns physical clause $`i`$. On every assignment
```math
                   p-1=\sum_i V_i(p-1)A_i .
```
Indeed if no violation is found the assignment is an ordered pair of distinct satisfying words and $`p=1`$. Otherwise precisely one selected violation is present. Thus with the semantic read bound one gets $`\beta=1`$ exactly and no squares or error. On the old formula alone the analogous partition has $`1-\sum_i V_i A_i`$ exactly the indicator of the real word, with counting norm squared one.

At the critical indexing step, paths inconsistent on repeated selector reads can query the **same** slot on behalf of many roles. The earlier syntactic argument included these paths in the mass vectors even though their indicators vanish. There cannot be a polynomial-size repair imposing that read bound on the programs for all clauses, by the lower bound just proved.

### Even two reads on the old formula

For this refinement make the following change to the old instance before applying either test. It does not require changing the walk. Arrange the scans at each role with one fixed local index per incident link and a separate index for the initial slot checks. Give every slot constantly many equal copies, one per possible local index and literal position needed in those checks. Choose the copy at a link according to that role's fixed index. Equality is imposed along a path of copies by binary clauses. Each occurrence in each guarded link reads its assigned copy. At the control names use fresh equal copies for the successive scheduled reads, again imposing equality along a path. A clause on these controls may always use a designated representative. The schedule for control reads is fixed except for early exit. If verifying that clause fails, the values at its representatives are known from the equality check and the scheduled reads. Keep the three padding bits as before.

The number of scheduled control reads is $`O(N^{1+4\eta})`$ before any padding to the old length. List scans cost the total number of candidates times a constant, since the block scans also count each candidate once. Joint selectors cost at most the number of links times the squared maximum list length. Elementwise padding pins can use one read each. The growth thus fits the same arity estimate. The active embedding sets each group of copies equal, the change at marked slots is just a constant increase in $`A`$, and all extra control copies are fixed by the placement. The same lower proof applies after reducing $`\alpha`$ if needed.

First scan the copies of each name in order, using one read per position to find any adjacent disagreement. On success execute the earlier scanner, using each position at most once more on every actual path. The slot guarantee follows from the previously checked injection, even for a slot occurring in many conditional links. Thus the old test has a deterministic semantic read-two partition on the modified instance.

### What the bypass fails to supply

For a general proper ternary formula, split each variable into one copy per incidence and first test equality within each list. Then test all clauses on their respective incidence bits. This is even syntactically read-two, with count of accepting inputs exactly the original count after including one position for any unused variable. Computing its zero-frequency Walsh sum would compute that count. Hence mere access to such a program does not give the efficient summation used by the read-once construction.

The easy certificate above also uses the layout and an actual differing coordinate. It does not locate such a coordinate for every promised input. Neither the syntactic obstruction nor this semantic bypass settles the unrestricted signed gap.
