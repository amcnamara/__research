# The forced SAT phase at any fixed rate of syndrome entropy loss

Fix any rational $`\epsilon>0`$. There is a polynomial-time generated family of binary matrices with exactly three ones in every row and column, a single marked coordinate $p$ and delay $t=N/8$, with the following property. Require accuracy **only** at syndrome min-entropy

```math
 H_\infty\ \ge\ \log_2|\mathcal R|-\epsilon N,\qquad
 \mathcal R=\{Me:|e|\le t\}.
```

Either uniform polynomial operation below is equivalent to $`\mathrm{SAT}\in\mathsf{BQP}`$.

1. Implement the protected phase $`|s\rangle\mapsto(-1)^{f(s)}|s\rangle`$ on supplied states supported on $`\mathcal R`$, where $`f(Me)=e_p`$ for short words. Allow a retained reference.
2. Produce explicit reversible private circuits for the [delayed affine file](what-it-costs-to-switch-an-affine-prism-file-in-private.md), correct for callers meeting this entropy floor. The lower direction needs the full ordered disclosure continuation alone, in both classes.

Use trace distance at most $1/10$ including references, polynomial clocks even off promise, and the [translated comparison's access and gate conventions](spreading-a-forced-sat-comparison-over-reached-syndromes.md). The entropy is measured in the syndrome basis of the ideal state at the cut. This is the ordinary distribution of that measurement, without conditioning on the external reference. The same equivalences hold for exact operations and $`\mathrm{SAT}\in\mathsf{EQP}`$. The private direction uses the written controlled inverses. It makes no assertion about reversing unknown channels.

The family **depends on the fixed loss rate**. In fact each arm used for hardness has at least $`(h_2(1/8)-\epsilon)N`$ bits of min-entropy, with $`h_2`$ binary entropy. The entire reached set has at most $`h_2(1/8)N`$ bits. Thus both arms are close in entropy rate to the uniform law on distinct reached syndromes. They can still be far in total variation. The statement gives no uniform-distribution hardness at constant error and no sublinear deficit guarantee with one fixed polynomial clock. Under the external premise $`\mathsf P=\mathsf{BQP}`$ an efficient implementation of either operation would imply $`\mathsf P=\mathsf{NP}`$. Their existence is open.

## The parameter that has to change

The [cubic typical-case theorem](the-protected-phase-on-uniform-reached-syndromes.md) already gives a deterministic phase accurate at deficit $0.03N$ on its original layouts. Its ambient code corrects a positive fraction of disagreements between repeated coordinates. The [earlier translation](spreading-a-forced-sat-comparison-over-reached-syndromes.md) placed the two comparisons at absolute entropy floors $0.063N$ and $0.13N$ by keeping both physical schedules short. Increasing the order makes a real selection cheap, but the raw tensor distance then drops below the required protection at $t=N/8$. We amplify the distance of **marked** directions while keeping the selection weight small. The new ambient code contains the very light selection words, so the earlier cubic decoding radius does not carry over.

Use the [compatible block construction](what-it-costs-to-switch-an-affine-prism-file-in-private.md#selection-blocks-and-tensors) from 2a44aef7. [Kudria and Luo, preprint 2611.09497v2, Theorem 6.2](https://arxiv.org/pdf/2611.09497v2#page=23) give the encoded tensor weight mechanism in the absence of a rank-one matrix and for a unique rank-one solution. Here a single label is absent and other choices may be numerous. We iterate the [cubic activation proof](why-an-absent-prism-label-stays-active-after-contraction.md) through every order. For comparison, the usual [direct sum of a binary code](https://arxiv.org/abs/2011.05467) on all ordered $m$-tuples would send density $p$ to $(1-(1-2p)^m)/2$ by independence. With odd $m$ this suffices for amplification at large fixed order. Its full length costs $`Q^{2dm}`$. The construction below uses $`Q^{4d}`$ coordinates and keeps the exact triples needed by the regular printer.

## Every active contraction pays again

Let $L$ be the number of labels. At each order $d$ use symmetric binary arrays on labels. Each incompatible pair forces zero at every location containing it. In every one-index fiber the sum on a block must be independent of the block. Let $`S_d`$ denote this linear space. Every compatible selection vector $a$ gives $`a^{\otimes d}\in S_d`$, of total one. The total is the sum over a product of any $d$ blocks. On a repeated block only diagonal entries survive. Call label $i$ active if an entry containing it is one. It is absent if no compatible global selection includes it.

Use a field of power-of-four size $`Q\ge64L`$. Map a label vector to the degree-below-$`L`$ polynomial with those binary coefficients, evaluate at every field point and then apply every binary linear form. This is the earlier binary code $E$ of length $Q^2$. Every nonzero input has weight between $`\delta=63Q^2/128`$ and $Q^2/2$.

**Claim.** If $`d\ge2`$, $`T\in S_d`$ and an absent label $i$ is active in $T$, then

```math
 |E^{\otimes d}T|\ \ge\ \delta(3\delta/2)^{d-1}.
```

For a nonzero legal matrix, either two columns are linearly independent or the active columns give a selection. Indeed in rank one the matrix is a symmetric outer square. Block balance and pairwise conflict zeros imply the claim. At order two the selection alternative would include $i$. Thus we have two independent columns. Their encodings and the encoding of their sum each have weight at least $`\delta`$. The union of the two supports has size at least $`3\delta/2`$, since each point in the union contributes twice to the three weights. On each such first index the remaining row is nonzero and encoding it costs at least $`\delta`$.

At higher order, freeze the last $d-3$ slots from one active entry, using symmetry to place $i$ first. The resulting cubic has a nonzero matrix slice at $i$. If that matrix supplied a selection, all selected labels would be compatible with $i$ or equal to $i$. The choice in its own block would have to be $i$, a contradiction. Apply the same two-column argument to this frozen matrix. For at least $`3\delta/2`$ first-mode encoding forms, contraction of the **whole** tensor leaves $i$ active. The first-two-slot swap is what moves the evidence in the frozen slice to the desired row after contraction. The remaining tensor is legal, since its equations are linear and involve only the remaining indices. Apply induction and sum disjoint slices. No step assumes that the next active entry still lies on the diagonal.

## Deterministic distance amplification by affine samples

It suffices to treat $`0<\epsilon\le1/8`$ by decreasing a larger requested loss. Set

```math
 \alpha_d=(3/2)^{d-1}(63/128)^d,\qquad
 m=\lceil 1/\alpha_d\rceil,\qquad \eta=m/2^d .
```

Choose the first $`d\ge4`$ with $`\eta\le\epsilon/16`$. This exists since $`\eta\le(3/2)(128/189)^d+2^{-d}`$. Now use the least power of four $`Q\ge\max(64L,64m,1/\epsilon)`$. These choices give $`d=O(\log(1/\epsilon))`$. The tensor estimate gives relative weight at least $`\alpha_d`$ on marked directions. The selection word has relative weight at most $`2^{-d}`$.

Leave off the last binary functional of the ordinary product encoder. A table $W$ of field symbols indexed by $`z\in\mathbb F_Q^{2d-1}`$ remains. Each of the first $d-1$ modes supplies an evaluation point and a binary functional identified with a field-sized bit string. The last supplies its evaluation point. The fraction of nonzero symbols of $W$ is twice the relative weight of the ordinary binary encoding, since all binary functionals are used. The original map and this intermediate map are injective.

Fix $m$ different field elements $`c_j`$ with $`c_0=0`$. For **every** $`u,v\in\mathbb F_Q^{2d-1}`$, $`\xi\in\mathbb F_Q`$ and binary linear functional $h$ on the field, output

```math
 h\left(\sum_{j=0}^{m-1}\xi^j W(u+c_jv)\right).
```

The resulting map $C$ is binary linear. At $`\xi=0`$ we recover all functionals of $W(u)$, so the full map has a computable left inverse. The length is $`B=Q^{4d}`$. For each fixed $`(u,v,\xi)`$ rotate the bit pairs of $h$ as in [the regular compiler](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay). The nonzero forms fall into triples with binary sum zero. Exactly $B/Q$ omitted positions are zero forms. Some other output positions can also vanish. They retain their assigned triples.

* For a selection, a union bound over the $m$ samples gives a nonzero symbol with probability at most $`m 2^{1-d}`$. The final functional costs a factor of half, so relative weight is at most $`\eta`$.
* For an active absent label, let $X$ count nonzero sampled symbols on the line. The sampled points are pairwise independent uniform for uniform $u,v$, including $v=0$ in the enumeration. For a pair of different indices solve the two equations for the origin and direction coordinate by coordinate. Hence $`\mathbb E X\ge2`$ and $`\mathop{\mathrm{Var}}\nolimits X\le\mathbb E X`$. Cauchy–Schwarz yields $`\Pr[X>0]\ge2/3`$. At a hit the polynomial in $`\xi`$ is nonzero and loses at most $m-1$ of its $Q$ arguments. At least a $63/64$ fraction remain. Half the functionals then give one. The resulting relative weight is at least $(2/3)(63/64)/2=21/64$.

This uses only pairwise independence for *hitting*. Substitution of a single fixed argument before the final functional can destroy the signal, as the finite check below illustrates.

## Protecting a designated answer

Use the two-label block of an input bit. Let $H$ consist of independent equations cutting out $`C(S_d)`$ and one further check reading the total. Obtain the latter using the left inverse of $C$. Take the normalized target to be zero except for this final check. Read the diagonal entry at label one of the input bit by a second linear functional $y$. At a forced step every homogeneous solution on which $y$ is one has both input diagonals one, since the total on that block is zero. One label is absent. The weight bound above applies, while a real answer to the normalized target has weight at most $`\eta B`$.

It is possible to keep the odd kernel nonempty throughout. Here are the details, since otherwise row-space elimination could sometimes answer even a forced step. Keep variables for the remaining inputs of a residual SAT problem. Use proper ternary clauses, preserving the assignments on these inputs under existential projection. For example, use fresh variables for gate outputs, delete tautologies and duplicate literals, and pad each short disjunction by all signs on fresh variables. Handle an empty disjunction directly as a contradiction.

Add the [pigeon mode](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md) with $q=d(2d+1)$ colors and $q+1$ pigeons. Reserve three fresh variables forced to zero by seven ternary exclusions. For each pigeon require the sum of its color bits to equal the common mode bit. Use the indicated binary successive residual sums, with three-term relations enforcing each split into the next bit and residual, final equality, and pairwise prohibitions of equal colors across pigeons. Use a forced zero as binary padding. Replace each source clause with literals $`a_1,a_2,a_3`$ by

```math
 (b\lor a_1\lor v)\ \land\ (\neg v\lor a_2\lor a_3)
```

using its own fresh $v$ and the mode bit $b$. At $b=0$ these clauses project to the source, and all pigeon bits vanish. At $b=1$ set the $`v`$'s to zero. This mode would require a globally impossible injection, but it supports normalized tensors at **either** value of the designated input.

Indeed, each local record uses at most two pigeons. For $2d$ pigeons we have exactly the number of colors in [Ciardo and Živný, Proposition 7](https://www.cs.ox.ac.uk/people/standa.zivny/publications/cz23stoc-preprint.pdf#page=6). Use signed tables of injections, ordered by pigeon number. The empty table has mass one. At level $j$ reserve $j$ new colors, one per position. For each nonempty set of positions $S$ put their reserved colors there and fill the rest from the lower table of the appropriate size, with multiplier $`(-1)^{|S|-1}`$. When deleting a position, nonempty sets avoiding it cancel their partners containing it by induction. Just the singleton of that position remains, giving the required marginal. All terms are injections. Fix all source inputs arbitrarily, including the desired marked sign. For each tuple of at most $d$ blocks push forward the signed table on the union of its pigeons to the corresponding local records. Repeated blocks agree. Consistent deletion gives block-independent sums and the local injections give every conflict zero. Reduce modulo two. Subtract the tensors for the two input values to get a marked homogeneous direction. This construction uses no solution of the source. In particular the total check is independent of the image equations and $y$ is outside the row space of $H$.

## Paying for all physical positions

Apply the [exact three-check construction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#exact-degree-three) with the public triples just constructed. Write $M$ for the resulting square matrix, $p$ for the one marked column in its first core and $`\sigma`$ for the duplication of the normalized target on both cores with all other checks zero. Let $A$ count the running parity bits and the mark in one core, $R$ the repetition count there, and $G$ the total number of five-column groups including the endpoint ties. The equations use

```math
 R=\max(\text{maximum original incidences including }y,\ 16+\lceil128A/B\rceil),
 \quad D=2(RB+A)+5G .
```

There are at most $B$ independent checks before attaching the mark. The usual bounds $`A\le 2B^2`$, $`R\le300B`$ and $`G\le RB+A+B+B/3`$ give $`D\le3000B^2`$. Use $k=B^2$ layers on each triple. Add a circulant of length $kB/Q+7D$. Then

```math
 N=kB+8D,\qquad t=N/8,\qquad K=k+2R .
```

There are exactly three ones in every row and every column. The two cores and the endpoint ties force literal repetitions of every dense coordinate. The $B/Q$ omitted coordinates vanish in both dense fibers. Assign each such coordinate $k$ distinct circulant slots for bookkeeping, away from the last two pad slots. They are zero in all chosen lifts. Thus there are $B$ disjoint blocks of $K$ positions. Since $`8D/(kB)\le24000/B<\epsilon/32`$, a marked kernel word at a forced step has weight at least $`(21/64)KB>N/4=2t`$. The two marked fibers cannot overlap on short words. Unmarked differences of weight two still occur.

For any real selection use its canonical lift $e$, with zero extra pairs and pad. Choose

```math
 b_0=\lfloor K(1/8-\eta)\rfloor
```

slots per block for a shift $a$, nothing elsewhere. With $`v\le\eta B`$ active dense bits,

```math
 |a|=Bb_0,\qquad
 |a+e|\le Bb_0+(K-2b_0)v+2A\le KB/8+2A\le t .
```

The last inequality uses $`D\ge2RB+2A`$. There is no mark in the shifts. All addresses $Ma$ and $`Ma+\sigma`$ are distinct across the two arms and all shifts. Otherwise a difference of two shifts solves syndrome zero or $`\sigma`$. Its pad must vanish by the circulant recurrence and the last two reserved zeros. Every dense difference bit must repeat on its full block, while each block has at most $`2b_0\lt K`$ differences. Thus the dense part vanishes. This rules out normalization, and equal shifts are then the only collision in the homogeneous case.

## Counting the reached set and the two arms

Use independent binary ranks per block, each taking the first power-of-two sublist in a lexicographic enumeration of $`b_0`$-subsets. Precisely, the number of uniform bits in an arm is

```math
 r = B\left\lfloor\log_2\binom{K}{b_0}\right\rfloor
 \ \ge\ KB\left(h_2(b_0/K)-\frac{1+\log_2(K+1)}K\right).
```

The lower bound follows by taking the mode of the binomial distribution with parameter $`b_0/K`$. We have $`b_0/K\ge1/8-\eta-1/K>1/16`$, so the entropy slope in this interval is at most four. Both $1/K$ and $`(1+\log_2(K+1))/K`$ are at most $`\epsilon/32`$ from $`K\ge Q^{8d}`$ and $`Q\ge\max(64,1/\epsilon)`$. Also $`KB/N\ge1-\epsilon/32`$. Thus each arm has

```math
 r/N\ \ge\ h_2(1/8)-4(\epsilon/16+\epsilon/32)-2\epsilon/32
 \ >\ h_2(1/8)-\epsilon .
```

These counts concern distinct syndrome addresses. For the whole reached set, the kernel dimension is at most $G+L^d+2$. Indeed, the dense tensor supplies at most $L^d$ bits and determines both cores and all chain bits. Each five-column group contributes one free bit and the pad at most two. The Hamming ball upper bound and its outer shell alone give

```math
 Nh_2(1/8)-\log_2(N+1)-G-L^d-2
 \ \le\ \log_2|\mathcal R|\ \le\ Nh_2(1/8).
```

In particular the reached entropy is $`Nh_2(1/8)-O_\epsilon(B^2)`$, with total length $N=B^3+O(B^2)$. Field arithmetic, listing all coordinates, constructing the linear equations by elimination and unranking via binary Pascal counts all cost polynomial time at fixed $`\epsilon`$. The length bound is $`O_\epsilon(L^{12d})`$. At $`\epsilon=1/100`$ the rule chooses $d=20$, $m=649$ and the exponent of this bound is 240.

## One observation that retains the sign

Let $`e_p=\beta`$ be the forced answer and write $`a_z`$ for the known shift at rank $z$. For the supplied phase operation prepare the uniform rank register and a fair control, computing $`Ma_z`$ on one branch and $`Ma_z+\sigma`$ on the other. The two address computations are public and reversible, independent of $e$. The ideal relative sign at every rank is $`(-1)^\beta`$. Uncomputing both addresses and measuring the control after a Hadamard gives success at least $0.9$ under the stated trace guarantee.

For the private compiler use the [ordered comparison](spreading-a-forced-sat-comparison-over-reached-syndromes.md#the-private-circuit-need-see-only-a-legal-prefix). For clarity, a hypothetical caller makes the query schedules $`a_z`$ and $`a_z+e`$ under coherent control, using minus responses on their subsets and plus responses to fill to exactly $t$. The caller retains the rank and control and reverses each query preparation, allowing fresh response registers for every call. This is a legal polynomial-size caller with a fixed classical string $e$ in its description. In the ideal prefix the uniform file seed in its Walsh basis has precisely the syndrome probabilities just counted. Only the **known** schedule will run in the reduction.

Write $`\Phi_0,\Phi_1`$ for the two actual pure branch states of the registers other than the external control, purifying any randomness. Solve $`Ml=\sigma`$ by elimination with no weight constraint. For each class $h$, let $`V_h`$ implement the purified full disclosure. Use the visible character and its conjugate circuit

```math
 D_h(w)=(-1)^{l\cdot w+h l_p},\qquad U_h=V_h^\dagger D_h V_h .
```

On the honest file $`w=M^\top x+h\mathbf e_p`$ this character cancels the seed contribution in the product of the two schedule signs. The external control's Hadamard sign times the disclosed character has expectation $`(-1)^{h\beta}`$ ideally. The error bound gives

```math
 (-1)^{h\beta}\mathop{\mathrm{Re}}\nolimits\langle\Phi_1|U_h|\Phi_0\rangle\ge 0.8 .
```

After padding private work, prepare $`\Phi_0`$ alone and interfere $`U_0`$ and $`U_1`$ with a fresh control. The squared norm of $`(U_0\Phi_0+(-1)^\beta U_1\Phi_0)/2`$ is at least $0.64$ by projecting onto $`\Phi_1`$. This is the success probability of reading the bit. Uniform generation, all calls, phase correction, workspace and the controlled inverses count. The computation does not require access to the hypothetical lift.

At each remaining input of a satisfiable instance rebuild the system for the residual problem. On forced steps amplify with logarithmically many repetitions in the original input count to lose an extension with total probability below $1/4$. On flexible steps either choice preserves a solution and the off-promise clock suffices. Verify the final assignment on the original clauses, so unsatisfiable instances never pass. The exact version needs one trial per step. Conversely [ordinary quantum SAT gives the protected phase and private circuit](what-it-costs-to-switch-an-affine-prism-file-in-private.md) by evaluating the short-word predicate coherently. All dimensions and the radius test are explicit. This works on all supported inputs in these families.

## What was checked

[Implementation](../experiments/near_uniform_protected_syndromes_by_affine_sampling.py) and [checker](../experiments/check_near_uniform_protected_syndromes_by_affine_sampling.py), signed 315cd7cb. Run the checker with Python 3 and NumPy. A clean archive also passed the translated packet and uniform reached-syndrome regressions.

* For loss rates $`1/8,1/10,1/100,1/1000,10^{-6}`$ the orders were 14, 15, 20, 26 and 44. The respective line sample counts were 105, 143, 649, 4,003 and 942,607. The checker used rational entropy bounds including rank rounding.
* A direct compatible-block fourth-order instance used 11 pigeons and 10 colors plus a default, with 123 labels. The genuine and opposing tensors had 1,365 and 34,365 nonzero sorted tuples. Both signs passed all conflict and fiber equations. Two actual successive field contractions kept the absent label active, leading to nonzero final field symbols 15,440 and 11,803 at $Q=16384$. A separate proper ternary guarded sign used 36 colors, 2,632 variables and 29,239 clauses. It checked the genuine words and the two-pigeon scope cap. The injection marginal tests ran through six positions.
* On the four-element field, each of the three sample counts 2, 3 and 4 gave 256 distinct outputs from all 256 one-dimensional symbol tables. Every pair of distinct sample slots covered all 16 ordered point pairs. With two slots the constant-one table vanished at every line if the polynomial argument was restricted to one.
* A complete small compressor on the two-dimensional field domain gave a weight-1,536 marked direction out of 4,096 and two weight-216 singleton inputs. The test imposed a one-dimensional kernel by pinning zeros and chaining the support. The separate finite layout used 512 repeated layers and 73,217 five-column groups. On 3,354,616 original ternary checks, the delay was 419,327. The actual marked lift cost 838,658, four above twice the delay. The two announced targets used 182 and 181 nonzero checks per core. A rank string per sign from 872,448 available rank bits gave known cost 176,128 and compared costs 275,488 and 275,490. Both classes returned the required relative sign. This is a literal test of the field compressor and regular translation. The asymptotic SAT printer uses the larger parameters above.

[Iterated activation](../lean/IteratedPrismActivation.lean), signed 7074c675, checks preservation under contraction and the recursive lower count `heavy` from the legal frozen matrices and scalar encoder distance. [Line sampling](../lean/PrismLineSample.lean), signed e21634dc, checks the second-moment inequality `coverage` given the first two moment bounds and the arithmetic `binaryPrice` given the nonroot count. Use Lean 4.19.0 in a fresh directory, running `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` in order on `CubicPrismActivation`, `PrismSyndromeAnchorFilter`, `IteratedPrismActivation` and `PrismLineSample`. All ten new reports in the two signed replays used at most `propext` and `Quot.sound`. The finite-field construction, its moment hypotheses, entropy and circuit transfer remain mathematical arguments.
