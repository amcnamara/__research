# Certifying linear check support at both demand primes

**Every draw now passes a deterministic polynomial test on the ordered checks themselves.** At each prime the kernel has dimension $`N/100`$, and every nonzero check in the full row space has support greater than $`N/262144`$. The reader has no graph, random seed or list of evaluation multipliers. The input order and the construction of the short inner spaces are public.

This removes the [earlier linear support promise](a-common-zero-after-reindexing-the-two-demand-systems.md#linear-support-as-a-promise) from the coloring reduction. A graph coloring always produces a pair of kernel words without a common zero. With probability at least $`1-3\cdot2^{-9N/10000}-2^{-N}`$ the converse also holds. The probability concerns spurious words. The check-support guarantee holds even on a draw with spurious words. Thus the reduction is randomized with one-sided error. It does not prove deterministic many-one hardness at linear support.

## What needs to be preserved

Grant the [ordered graph encoding](a-common-zero-after-reindexing-the-two-demand-systems.md#large-check-supports-with-a-deterministic-test) and its reduction from graph three-colorability. At each prime $`q\in\{3,5\}`$ use the space of edge differences of vertex labels on the graph joined with a twelve-clique. A pair of words covering every edge by at least one nonzero entry is a proper fifteen-coloring. The number $d$ of edges is at least 66. The two fields have the same edge order.

The distance product for ordinary concatenation is [Guruswami, Rudra and Sudan, October 2023 draft, Theorem 10.1.1](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/prev-ver/web-coding-book-Oct3-2023.pdf#page=196). For quotient spaces compare [Hamada, Concatenated Conjugate Codes, Theorem 1, preprint](https://arxiv.org/pdf/quant-ph/0610194#page=3). The [earlier binary syndrome construction](constructing-high-rank-sketches-for-the-remaining-quantum-queries.md#a-uniform-compiler-at-fixed-rate) already uses short inner codes to certify linear distance. Here the printed checks annihilate a space enlarged by old graph words. The needed tests are interpolation on **two** quotients, recognition of their respective multipliers after elimination, and a bound on new pairs with one or two active upper evaluations. We prove these steps directly.

Use $D$ blocks, each of length $m$, with

```math
 D=256d,\qquad m=4000\lceil\log_2(D+1)\rceil,\qquad N=Dm.
```

A symbol of the old space is repeated constantly in a block. The first $d$ blocks are graph positions. Split the rest into $`127d`$ blocks where the ternary symbol is always zero and $`128d`$ where the quinary symbol is always zero. At each prime use one free common scalar on the other padding blocks. A coloring extends by setting both free scalars to one. Write $`U_q`$ for the larger old space permitting arbitrary symbols on the first $d$ blocks and the same scalar padding rule. Its dimension is $`d+1`$. This larger space will make one probability estimate valid simultaneously for all graph choices at this length.

## Short inner spaces

At each prime fix nested spaces $`L_q\subset B_q\subset\mathbb F_q^m`$ of dimensions $`m/500`$ and $`m/100`$. They must satisfy four requirements.

1. Every pair in $`B_3\times B_5`$ has a common zero.
2. Each ternary word in $`B_3`$ has at least $`m/5`$ zeros and each quinary word in $`B_5`$ at least $`m/10`$.
3. Every nonzero word in $`L_q^\perp`$ has weight greater than $`m/8192`$.
4. Every nonzero word in $`B_q^\perp`$ has weight greater than $`m/1024`$.

Generate each full space with independent uniform rows and use the first $`m/500`$ for its smaller space. Rank failure contributes at most $`\sum_q q^{m/100-m}`$ in expectation by counting dependencies. The expected number of failed pairs is at most $`15^{m/100}(14/15)^m`$. To bound the second requirement for a fixed nonzero message, let $X$ count zeros. Then $`\mathbb E[2^{-X}]=(1-1/(2q))^m`$. For $`p_3=5,p_5=10`$ count violations with the upper bound

```math
 q^{m/100}2^{m/p_q}(1-1/(2q))^m.
```

This bound and the failed-pair bound are each smaller than $`4^{-m/1000}`$, by raising the per-coordinate factors to the thousandth power.

For a sparse word of relative size at most $`\eta`$, the number of candidates is at most $`x^{-\eta m}(1+4x)^m`$ for $`0\lt x\lt1`$. Use $`1+4x\le2^{8x}`$. For the two weight tests take respectively $`x=2^{-15},2^{-12}`$. The base-two exponents per coordinate satisfy

```math
 \frac{15}{8192}+\frac{8}{32768}+\frac1{1250}\lt\frac3{1000},
 \qquad
 \frac{12}{1024}+\frac{8}{4096}+\frac1{1250}\lt\frac{15}{1000}.
```

For each nonzero candidate the probability of annihilating the rows is $`q^{-m/500}`$ or $`q^{-m/100}`$. Since $`\log_2 3\gt3/2`$, all four expected violation counts are individually below $`2^{-m/1250}`$. The total expectation is less than one already for $`m\ge4000`$.

Construct the matrices deterministically by the [conditional expectation procedure](how-many-numbered-demand-totals-can-share-one-boolean-placement.md#existence-and-generation). At every position choose the lexicographically first pair of columns minimizing the exact conditional expectation of the total number of violations, counting each message, pair, dependence or sparse vector separately. For the new zero-count event use the binomial tail on the unexposed positions. All other events have the independent-column calculation in the earlier procedure. This takes $`2^{O(m)}`$ operations on polynomial-bit integers and is polynomial in $D$. The choices are independent of the graph and of the later random bits.

## Two evaluation spaces

Use the given row bases, extending first from $`L_q`$ to $`B_q`$, then to the full block by appending the first independent standard units in order. The two added portions provide sections of the lower and upper quotients. Their dimensions are

```math
 s_1=m/125,\qquad s_2=99m/100.
```

The upper section is supported on exactly $`s_2`$ coordinate positions in a block, with one free coefficient per position. Its positions may depend on $`q`$. Interpret the coefficients in section $j$ as a symbol of $`\mathbb F_{q^{s_j}}`$. Use the first monic irreducible in coefficient order, with the power basis. Trial division through half the degree suffices within $`q^{O(m)}`$ time. At each layer take the first $D$ distinct field elements as evaluation points, by increasing integer index using its base $`q`$ digits with low powers first. The field size exceeds $D$ at both layers.

Insert the following generators into the kernel.

* Insert $`L_q`$ independently on each block. This costs $`N/500`$ dimensions.
* On the lower section evaluate every polynomial of degree less than $`D/32`$. This costs $`N/4000`$ dimensions over the base field.
* On the upper section use polynomials of degree less than $`D/100`$, multiplying each evaluated symbol by an independent uniform nonzero field scalar for its block. Choose independent scalars at the two primes. Take generator rows in order of increasing monomial degree, with the power basis for each coefficient.
* Insert the old space, a subspace of $`U_q`$ of dimension $h$.

The degree bound for an integer-valued row index means the indicated strict inequality, including when the right side is nonintegral. Retain exactly $`31N/4000-h`$ upper rows. This includes all rows of degrees less than $`D/256`$ because

```math
 \frac{99}{100\cdot256}+\frac{d+1}{N}
 \lt \frac{31}{4000}
 \lt \frac{99}{100\cdot100}.
```

Evaluation is injective at each layer by polynomial interpolation, as in the [original Reed–Solomon construction](https://sites.math.rutgers.edu/~zeilberg/akherim/reed.pdf#page=2). The three new portions are independent by their block sections. In fact their sum meets $`U_q`$ only at zero. A vector in the intersection vanishes on at least $`127d`$ designated blocks. Its upper polynomial must vanish on all of these, so it is zero. Each remaining block belongs to $`B_q`$ and is constant. The second inner requirement rules out a nonzero constant. It follows that the combined dimension is exactly $`N/100`$ on every draw. Print an arbitrary basis of the annihilator as the check matrix.

## Recognition on the ordered checks

The deterministic reader takes the length and the ordered check matrices. It recovers $d$ from the length formula, checks ranks and reconstructs the fixed short bases and evaluation points. It verifies that each separate copy of $`L_q`$ lies in the kernel. At each layer ask for inclusion only at the two guaranteed degree bounds $`k_1=D/32`$ and $`k_2=D/256`$. Neither the larger upper set nor the old graph space must be identified to certify support.

For the layer in question let $E$ be its extension field, let $J$ denote the section and let $`\alpha_i`$ be its evaluation points. Solve for the multiplier vector $`a\in E^D`$ by requiring

```math
 \left(J(a_i f(\alpha_i))\right)_{i=1}^D\in\ker A_q
 \qquad\text{for all polynomials of degree less than }k_j.
```

These are linear equations over the base field. Test every power-basis multiple of each permitted monomial. The solution space is also linear over $E$, since any common scalar multiplying $a$ can instead multiply $f$. This closure matters. A general linear space over a small prime field may hit every position separately without containing a word of full support.

Check each position for a nonzero entry on some solution basis vector. If it exists everywhere, construct one solution nonzero everywhere. When a coordinate is zero, add a multiple of a vector nonzero there. Zero is disallowed and at most one scalar per previously protected position is forbidden. There is a choice because $`|E|\gt D`$. The [reader](../experiments/linear_support_by_two_recovered_evaluation_spaces.py) also handles equality of the alphabet size and the number of positions. If all nonzero scalars fail at the last position, every earlier position must have forbidden one scalar. Then the new vector itself is already nonzero everywhere. Verify the resulting inclusion directly. The recovery is polynomial, including the enumeration of field scalars. The reader is a sufficient test in this public block order. It makes no claim for every high-distance code after an unknown permutation.

## Why all nonzero checks are long

Take any nonzero check $w$ in the row span, written in blocks $`w_i`$. Each restriction annihilates $`L_q`$. For a layer with section $J$, look at the positions where the linear functional $`x\mapsto w_i\cdot J(x)`$ is nonzero. If this set is nonempty, it contains more than $`k_j`$ positions. Otherwise interpolate a polynomial of degree less than $`k_j`$ giving a prescribed nonzero pairing at one of them and zero symbols at all the others in that set. The multipliers are invertible, so the desired values before multiplication exist. The resulting kernel word pairs nontrivially with $w$, a contradiction.

If any lower functional is nonzero, more than $`D/32`$ blocks each cost more than $`m/8192`$ positions. Otherwise every $`w_i`$ annihilates $`B_q`$. Some upper functional is nonzero since the basis is complete. Now more than $`D/256`$ blocks each cost more than $`m/1024`$. Both products are $`N/262144`$. This argument works for the entire annihilator of the verified subspaces, including any further restriction caused by extra kernel generators.

## Pricing the new pairs

All old covering pairs remain available. Conversely if both upper polynomials vanish identically, any old simultaneous zero survives somewhere in its repeated block by the first inner requirement. We bound the chance of **any** covering pair using a nonzero upper polynomial, allowing arbitrary old symbols in $`U_q`$ and the first $`31N/4000`$ upper rows. This enlargement is independent of the particular graph. Consequently a single good draw works for every graph at this edge count.

At one prime the enlarged message dimension is at most $`101N/10000`$. Without upper rows it is at most $`23N/10000`$. Indeed the independent base and lower portions together cost $`9N/4000`$ and $`(d+1)/N\le2/(256\cdot4000)`$. Fix a message pair in advance. Each nonzero upper polynomial is active on more than $`99D/100`$ blocks by the root bound. On each active block its scaled value is uniform among nonzero extension symbols. It is independent between blocks and primes. Analyze these symbols first as fully uniform vectors on the upper coordinate sets. Conditioning on nonzero symbols costs at most a total factor $`2^{2D}\le2^{5N/10000}`$. Fixed additive shifts do not change the uniform entry calculation before conditioning.

1. **Two active polynomials.** More than $`98D/100`$ blocks are active at both primes. The upper coordinate sets each have size $`99m/100`$. Their intersection has size at least $`98m/100`$, even for different pivot choices. Thus at least $`96N/100`$ positions have two independent uniform entries. The per-position chance of avoiding a simultaneous zero is $`14/15`$.
2. **Only the ternary polynomial is active.** On the $`128d`$ blocks with old quinary zero, the full quinary word locally belongs to $`B_5`$. Each such block has at least $`m/10`$ quinary zeros, with at least $`9m/100`$ on ternary upper coordinates. Even using the smaller padding fraction, more than $`(127/256-1/100)D`$ of the designated blocks are active at three. This gives over $`43N/1000`$ independent tests of a uniform ternary entry against zero, with per-position survival $`2/3`$.
3. **Only the quinary polynomial is active.** On the blocks with old ternary zero at least $`19m/100`$ zeros are on quinary upper coordinates. There are over $`92N/1000`$ tests with survival $`4/5`$.

Including the message counts and the conditioning factor, the three union bounds have the following respective bases raised to $`N/10000`$.

```math
 \begin{aligned}
 &2^5\,15^{101}(14/15)^{9600},\\[0pt]
 &2^5\,3^{101}5^{23}(2/3)^{430},\\[0pt]
 &2^5\,5^{101}3^{23}(4/5)^{920}.
 \end{aligned}
```

All three are below $`1/512`$ by integer comparison. This gives $`3\cdot2^{-9N/10000}`$ for independent uniform nonzero multipliers. For a worst-case fair-bit clock let $`M=((3^{s_2}-1)(5^{s_2}-1))^D`$. Draw $`\lceil\log_2 M\rceil+N`$ bits and reduce the resulting integer modulo $M$. Enumerate the product alphabet in mixed radix. The total variation loss is at most $`2^{-N}`$. This uses $`O(N)`$ random bits and polynomial time with no exceptional output. The output still passes the deterministic support test for every bit string.

A solver for the accepted family, deciding whether a covering pair exists, would yield a one-sided randomized decision for three-colorability if the solver were deterministic and exact. The only reduction error accepts a false coloring. Search by amplifying the decision on SAT prefixes and verifying a proposed assignment gives RP as well. A bounded-error quantum solver would put NP in BQP by repetition and ordinary polynomial reductions, hence give $`P=NP`$ under the external hypothesis $`P=BQP`$. Neither solver is supplied here. The accepted family includes instances with both markers available. No inference about the cost of returning one honest word on protected prints follows just from this result.

## Finite verification

```sh
python3 -B experiments/check_the_two_recovered_evaluation_spaces.py
lean --trust=0 -DwarningAsError=true lean/TwoDemandCheckSupportLayers.lean
```

The [checks](../experiments/check_the_two_recovered_evaluation_spaces.py) at `f04363081` with the reader at `84d45cecc` start on three blocks of length three with one local direction and one quadratic extension layer. Evaluations at zero, one and a root of $`X^2-2`$ give minimum six at both primes. Deleting one coefficient at the last point keeps the dimension and admits a check of profile $`(0,0,2)`$. With the program's deterministic polynomial choice, all 64 ternary and 576 quinary multiplier triples up to a common scalar were recovered up to that scalar. A four-block case requires combining basis solutions. A three-block equality-of-alphabet control at three and the corresponding five-block test at five check the boundary of the greedy argument.

The two-layer control has three blocks of length five, dimensions one and three for the nested inner spaces, and two and one for the outer layers. The table counts the actual projective checks at the two branches of the proof.

| Prime | Detect lower | Only upper | Minimum weight | Minimum after extra generator |
| --- | ---: | ---: | ---: | ---: |
| 3 | 324 | 40 | 6 | 6 |
| 5 | 3,750 | 156 | 6 | 6 |

After suppressing one block's base, lower or upper protection separately, the minima fall to one, two and three respectively. The reader declines all six damaged controls. The example exercises the verifier with small local spaces. The growing inner search and the large random family are mathematical constructions. The final numerical comparisons in the growth proof allow distinct upper positions at the two primes. The initial 97 percent test on shared upper coordinates at `84d45cecc` would require identical positions. The signed correction at `f04363081` tests 96 percent for arbitrary choices instead.

[Lean 4.19](../lean/TwoDemandCheckSupportLayers.lean) at `7b5f8079e` checks `restrictTotal`, `zeros`, `touches`, `sumBound` and `support` with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. The support proof uses the explicit isolation property of interpolation and the local weight inequalities. The field construction, multiplier search, inner-space existence and probability bounds are outside the formalization.
