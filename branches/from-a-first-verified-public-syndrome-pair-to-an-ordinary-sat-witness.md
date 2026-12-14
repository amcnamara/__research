# From a first verified public syndrome pair to an ordinary SAT witness

[The rank stop and public pivot comparison](which-public-selector-pivots-give-the-first-verified-address.md#a-stronger-dense-threshold) extend the direct extraction radius to $0.49$ on the same dense word. Small rank permits a last exact choice of at most eighteen forms.

On the [two-promise SAT print](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair), **one address passing both archived checks gives a full satisfying assignment in deterministic polynomial time**. This holds on that same input, including formulas with many solutions, without further queries or uniqueness. It also holds from any nonzero legal table of dense relative weight below $21/64$. The latter version applies to [filtering coordinates by an affine proposal](../experiments/check_affine_slice_ranks_for_the_public_pair.py) whenever the filter leaves such a solution.

There is a barrier to starting from the equations alone. On a connected growing YES family, drawing a uniform normalized solution and trying **every** adaptive sequence of binary linear contractions finds a rank-one selection with probability at most $`2^{-\Omega(L^2)}`$, where $L$ is the number of labels. Having a genuine short lift for the sampled difference costs $`2^{-\Omega(L^{20})}`$ on that family. These are two different events. The first can happen on a long word. The second estimate uses an order-eleven description of all short directions.

The public input here is the formula and its specified public construction, including indexing and the shift. The hard step is still obtaining a first verified pair on every YES instance. No search or separation result for arbitrary polynomial-time methods follows.

## Recovering the difference

Use the [one-percent construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at $d=20$, $m=649$, with delay $t=N/8$. A selection chooses one label per block, avoiding each conflicting pair. The formula, its forced test input, its mode, and local clause records have this [public encoding](what-it-costs-to-switch-an-affine-prism-file-in-private.md#selection-blocks-and-tensors). The pigeon mode cannot give an actual selection. It does give normalized linear solutions even for a contradictory formula.

Run the [field-anchor verifier](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print) at $s$ and $`s+\sigma`$. Keep each verified word immediately after the literal syndrome and weight tests. Reject on either decline. Their XOR has syndrome $`\sigma`$ and weight at most $2t$. Read the first core's first copy of each dense bit. The core equations give a dense word $C(T)$ for a normalized symmetric binary tensor $`T\in S_d`$. Thus every entry containing an incompatible pair is zero and every one-index fiber has equal sums on all blocks. Total means contraction on every index by the sum of the coordinates of a fixed block. Normalization means total one.

Use line direction zero and polynomial argument zero. The remaining bits give $`E^{\otimes d}T`$. Here $E$ evaluates a length-$`L`$ binary coefficient vector over the field of order $`Q\ge64L`$, then applies all binary linear forms at each point. Recover $T$ by a binary left inverse in each index. This only needs the coordinates used by a basis of $L$ independent rows of $E$. At most $`L^{2d}`$ dense bit reads suffice even if recomputing each output separately.

Write $`p=|E^{\otimes d}T|/Q^{2d}`$ and $`c=|C(T)|/B`$, with $`B=Q^{4d}`$. The [regular-copy accounting](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#paying-for-all-physical-positions) gives $K=k+2R$ compulsory copies per active bit. The omitted forms are zero and free padding cannot decrease the weight on these copies. Therefore
```math
 c\le\frac{2t}{KB}\le\frac{3201}{12800}=\gamma .
```
The last inequality uses $N=kB+8D$ and $`8D/(kB)<1/3200`$. For a nonzero table the pairwise-independent line sample has mean $2mp$ nonzero symbols and variance at most its mean. By the second moment inequality and the [nonroot and final-form factors](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#deterministic-distance-amplification-by-affine-samples),
```math
 c\ge\frac{63}{64}\frac{mp}{1+2mp}.
```
In particular $`c<21/64`$ implies $`p<1/m\le\alpha`$, where $`\alpha=(3/2)^{19}(63/128)^{20}`$. At the actual two-word bound,
```math
 p\le\frac{\gamma}{m(63/64-2\gamma)}<\min(1/1250,0.52\alpha).
```

## Greedy descent

Grant the independent-column bound of [Kudria and Luo, preprint v2, Theorem 6.2](https://arxiv.org/pdf/2611.09497v2#page=23) and the [rank-one test](what-it-costs-to-switch-an-affine-prism-file-in-private.md#selection-blocks-and-tensors). The descent uses their argument constructively on one tensor even when its ambient space contains many rank-one matrices.

At any nonzero order $`j\ge2`$, flatten the first axis against the rest. If rank one, its common nonzero column $a$ gives the power $`a^{\otimes j}`$ by symmetry. Equal block sums and within-block zeros force exactly one choice per block. Every pair of selected labels is compatible. Return the selected input values and check the original formula.

Otherwise, two independent columns and their sum each have encoded relative weight at least $`\delta=63/128`$. The union of the first two supports has relative size at least $`3\delta/2`$, since every position in the union contributes twice. At order two the density is therefore at least $`(3\delta/2)\delta`$. At higher order contract the first axis by each row of $E$. At least a $`3\delta/2`$ fraction leave a nonzero tensor. Every child is legal and the average remaining product density, including zero children, is the parent density. Continue at a nonzero child of least product density, stopping immediately on any rank-one child.

Failure would force starting density at least $`(3\delta/2)^{d-1}\delta=\alpha`$. At fixed order this deterministic search is polynomial even counting every product-code position explicitly at each visited node. It does not branch recursively on all viable choices. Alternatively use one uniformly random nonzero child at each step. By induction the failure probability at order $j$ is at most the current density divided by $`(3\delta/2)^{j-1}\delta`$. At a verified difference the random path succeeds with probability greater than $0.48$. Enumeration of the nonzero children suffices for this comparison. The deterministic rule needs no random bits.

The diagonal alone can be wrong. At one real guarded row with first literal false and its split bit true, use the last two positive variables in the three states $10,01,11$. Keep the same valid assignment outside that row. The sum of the three selection powers has total one and $`c\le 3m/2^{20}`$, but the two input diagonals are both zero. An actual compatible selection is required.

## An obstruction even with adaptive contractions

Let $w$ denote one block-total form. In any legal tensor,
```math
 T(\ell,\ell,\ldots)=T(\ell,w,\ldots)
```
for every binary form $`\ell`$. Cross terms cancel by symmetry. On a coordinate form the identity holds because other labels in its own block conflict, and the block can be changed by balance. This argument also works after arbitrary contractions in other slots.

Suppose a sequence of $d-2$ linear contractions gives $`M=aa^\top\ne0`$. Then **every** used form obeys $`\ell(a)=1`$. Indeed $`M(\ell,w)=M(w,w)=1`$ by the identity applied at the occurrence of $`\ell`$ already contracted. A rank-one hit earlier can always be extended by $`w`$'s to such a hit.

Take $`n\ge3`$ cyclic indices, with a connected positive proper source
```math
 (x_i\lor y_i\lor z_i),\qquad (x_i\lor x_{i+1}\lor u_i)
 \quad(1\le i\le n).
```
Keep the indicated order. Use either sign on the fresh forced input added by the public reduction. This family itself is easy to satisfy by inspection. Here $`L=\Theta(n)`$ because the order and the extra pigeon system are fixed. Every compatible selection lies on an affine cube of dimension $n$ of compatible selection vectors. Hold the mode, all $`x_i,u_i`$, all split bits and all other auxiliaries fixed. For each private pair $`y_i,z_i`$, at least three local assignments are possible at those fixed values. Choose one alternative to the given pair and update its record. The sets of changed labels are disjoint across indices, including the gate records. Independently toggling the alternatives gives the cube.

Draw $T$ uniformly from the affine space of normalized solutions of the public tensor equations. Uniform linear solutions of the full normalized print project to this law since every dense solution lifts and fiber sizes are equal. Fix any ordered list of $d-2$ binary forms. If no rank-one hit is possible the probability is zero. Otherwise start from **one possible hit**, solely for estimating the probability. The preceding identity leaves a cube of dimension $`h\ge n-d+2`$ on which all the form values equal one, by imposing at most $d-2$ affine equations. Use $`n\ge d`$ below.

Write that subcube as $`a_0+\sum_i x_i b_i`$, with $`x\in\mathbb F_2^h`$. The $`b_i`$'s are independent, annihilated by $w$, and $`w(a_0)=1`$. Project by a linear map sending its points to $(1,x)$. Every difference between two of their $d$-th powers is a legal homogeneous direction. After the chosen contractions and projection, these translate the candidate matrix by differences of $`(1,x)(1,x)^\top`$. Those differences span dimension $`h+\binom h2`$. Use $x=0$, the unit vectors, and pairs of unit vectors to isolate every first moment and mixed second moment. Uniformity permits conditioning on the resulting coset. Within it at most $2^h$ matrices can be projections of a rank-one success, since the first coordinate is one. This proof does not presume that all solutions are combinations of selection powers.

Union over **all** lists, including choices based on looking at the whole drawn tensor. The probability of a rank-one contraction is at most
```math
 2^{(d-2)L-\binom{n-d+2}2}=2^{-\Omega(n^2)} .
```
This allows arbitrary binary forms and a full search through them. The same bound times $2^b$ holds with a loss of $b$ min-entropy bits in the normalized tensor space, including any consistent conditioning by at most $b$ independent affine equations. Polynomially many trials retain the exponential loss for $b=o(n^2)$. The statement concerns a high-entropy **tensor** start. A direction chosen by a targeted sparse rule or a highly concentrated conditional law requires a separate test.

## How many low moments distinguish all short differences

Take any nonzero $j$-tensor in the legal space. Its order-$`r`$ moment is obtained by filling the other $j-r$ slots with $w$. For $r$ the first nonvanishing order, the moment is alternating, since repeating a form reduces the order by the identity above. For independent uniform binary forms in all $j$ slots the probability of value one is at least
```math
 f(j,r)=2^{r-j}\prod_{i=0}^{r-1}(1-2^{i-j}),\qquad
 f(j,r)=0\ \text{for }r>j .
```
At fixed $j$ the profile is nondecreasing up to $j$. Adjacent ratios there are $`2(1-2^{r-j})`$. It is sharp on the sum of the powers over an affine $r$-cube whose affine span misses zero. In that case the output equals the parity of the number of solutions to $j$ independent uniform affine equations on the cube. Odd means full column rank and consistency. The first nonzero moment has order $r$, by summing all monomials of smaller degree and then the product of the $r$ coordinates.

Here is the lower-bound induction. At $r=0$, any nonzero tensor gives probability at least $`2^{-j}`$ by retaining a nonzero contraction at each step with probability at least half. This includes the scalar base. For $`r>0`$, contraction by a uniform form preserves a nonzero moment of order $r-1$ with probability $`q\ge 1-2^{-r}`$. The first-axis rank of a nonzero alternating $r$-form is at least $r$, as seen by taking an input tuple with value one and testing the $r$ contractions against the other $r-1$ arguments in turn. On a hit, the child has least order $r-1$.

Among misses, pair $`\ell`$ with $`\ell+w`$. Both miss because contracting the first nonzero moment with $w$ gives zero. The child tensors sum to the contraction by $w$, which still has least order $r$ if $`r\le j-1`$. By the XOR bound their probabilities sum to at least $f(j-1,r)$. At $r=j$ use zero. Since $`f(j-1,r-1)\ge f(j-1,r)/2`$, the complete lower bound is
```math
 q f(j-1,r-1)+(1-q)f(j-1,r)/2
 \ \ge\ (1-2^{-r})f(j-1,r-1)+2^{-r-1}f(j-1,r)
 =f(j,r).
```

Replace a uniform form by a uniform row of the actual $E$, one slot at a time. With all other slots fixed this tests a linear form, so the success probability falls by a factor of at most $64/63$ per replacement. Two normalized directions of physical weight at most $2t$ have product-code XOR density below $2/1250$. If their order-eleven moments agree then so do all lower moments, and a nonzero XOR would have density at least
```math
 (63/64)^{20} f(20,12)>0.0028397>2/1250.
```
Thus moments through order eleven distinguish them. The estimate at order eleven itself is below $0.001423$, insufficient to replace eleven by ten in this argument.

At the other end, order eight can actually lose information for short differences. Split a nine-cube of selections into arbitrary parts of 255 and 257 vertices. Each part sums to a normalized direction with dense relative weight at most $`257m/2^{20}<0.16`$, hence has canonical lift of weight below $2t$ by the regular-copy bound including $2A$ auxiliary bits. The sum over the entire cube vanishes through order eight. This example concerns differences of short words and makes no claim about which two words the verifier would choose.

On the connected family, the affine dimension of normalized tensors is at least $`\sum_{i=1}^d\binom ni`$. Restrict to one $n$-cube and project onto $(1,x)$ as before. Entries of the projected powers include evaluations of every square-free monomial of degree at most $d$. They are independent functions on the cube by triangular evaluation on subsets. Removing the constant gives the stated affine rank. An order-eleven moment takes at most $`L^{11}`$ bits. Thus a uniformly chosen normalized solution admits a physical lift within $2t$ with probability at most
```math
 2^{L^{11}-\sum_{i=1}^{20}\binom ni}=2^{-\Omega(n^{20})}.
```
This still holds with $`o(n^{20})`$ bits of min-entropy loss. Distinguishing short directions by low moments gives neither an algorithm to choose these moments nor a decoder from those moments alone.

## Checks and scope

The [search implementation](../experiments/extracting_a_selection_from_a_verified_public_syndrome_pair.py) uses the optional callback in [the ordinary endpoint reader](../experiments/decode_affine_prism_by_all_incident_lines.py). Its caller provides the public record validator. A full SAT instance at the one-percent parameters is covered by the proof. The finite physical tests use [the shortened two-mode controls](when-public-prism-shifts-miss-the-paired-address-verifier.md#public-shifts-and-explicit-checks). The controller uses the known direction only to produce the positive test address. The reverse call gets the public layout, first address and shift, and accepts a selection only after both statuses are verified.

| Regular rows | Cutoff | First word | Second word on signs 0 and 1 | Recovered column mask |
|---:|---:|---:|---:|---:|
| 3,144,952 | 393,119 | 270,336 | 306,240 and 306,242 | 2 |
| 1,769,464 | 221,183 | 67,584 | 103,488 and 103,490 | 2 |

These costs are for the generated comparison words. Sign one reverses the query order. Both smaller layouts also tested the public flat shifts with genuine short witnesses on both sides. The archived decline prevents extraction. The small alphabet uses two raw labels and a shortened first axis. Its full-rank competitor is an algebraic control, outside the full SAT block promise.

Run the [checker](../experiments/check_first_contractions_on_public_and_verified_prism_tables.py) with Python 3 and NumPy. It also covers the following cases.

* The full field inverse used 22,230 dense bit reads on 24 tensors. A shortened four-symbol axis gave 48 successes among 60 nonzero probes, including three explicit minimum comparisons. No full-distance guarantee is claimed at that alphabet size.
* On the [direct pigeon comparison](../experiments/check_near_uniform_protected_syndromes_by_affine_sampling.py) at order three and both signs, 4,096 forms gave 2,048 rank-one hits on the real table, zero on the impossible one and 32 on their homogeneous sum. Of 512 specified rows of the true field axis, the impossible one again gave zero. This uses direct pigeon blocks instead of the larger source-clause replacement.
* On three free bits the profile tests covered 1,514 nonzero tensor presentations, with 530 attaining equality. All 128 normalized third-order tables there admit a first contraction. On four free bits 4,480 of 16,384 normalized third-order tables admit none. At support mask 0x357 even the full 256 forms on both labels of each bit fail. For the census, evaluation of degree up to three on four bits has a one-dimensional kernel generated by the full cube. Omit vertex 15 to choose unique representatives. The second-moment rank check covered 2,731 distinct nonempty affine slices of six bits.

[PublicPairContraction](../lean/PublicPairContraction.lean), built with Lean 4.19.0 and Mathlib at c44e0c8, proves the repeated-form identity from its basis instances and the answer equality from the stated symmetric slice and normalized square. It also checks the numerical cutoff and order-twelve separation. Run `lean --trust=0 lean/PublicPairContraction.lean` with that Mathlib on the Lean path. The four axiom reports used only propext, Classical.choice and Quot.sound. The full moment induction, counting and link to the SAT printer are mathematical arguments above.
