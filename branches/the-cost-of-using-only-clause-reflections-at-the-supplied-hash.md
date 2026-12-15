# The exact price of using only clause reflections at the supplied hash

December 15, 2026. QBIAS, family 947. Keep the [original histories](one-witness-from-the-average-over-forced-histories.md#one-activated-input), with **no padding variables** and no prescribed values of any source bits. A uniform circuit may compute with all the free data bits and arbitrary coherent work. We compare its verified output with the same task when it can touch the data only by the individual signed clause reflections at one fixed slope. The two probabilities differ by an explicit, attainable factor. The preparation can retain arbitrary work entangled with multiple valid words.

The [earlier computation in the free bits](a-single-slope-and-logarithmic-quantum-work-for-the-public-sign.md) used padding coordinates as a known syndrome for erasing a direction. Here the **original verifier itself** erases the direction. A second issue is precision. One layer of neighbors gives the leading rate, but an additive error on that scale could swallow a small circuit advantage. A bounded number of layers gives any prescribed inverse-polynomial accuracy. The proof uses locality of one column of a dense inverse square root.

## A comparison of algorithms

Fix any $`\alpha>0`$. Use proper ternary inputs with $n$ variables, all used, and a disjoint clause packing of size at least $`n^\alpha`$ up to a constant. This includes all bounded-occurrence inputs using every name. A greedy maximal packing suffices. Use the actual public history with both signs. Affine elimination gives $`x=b+Ry`$ on $d$ free bits, with a uniformly randomized kernel basis. The basis is independent of the forced question. The extra coins for the basis and for the circuit can be sampled on a polynomial clock. For example take the first $d$ independent columns from $`d+n`$ fresh uniform candidates, failing fairly if necessary. This changes probabilities by at most $`2^{-n}`$. The same public preparation of the affine input is used on each side.

* An ordinary preparation has $d$ data qubits and $s$ work qubits. It may apply arbitrary elementary circuit gates, starting with a prescribed clean input. Its success is the actual probability $p$ that its final data word verifies against **both** the source and supplied affine rows. It may also require a flag in the work. The work may be dirty. Take $p$ conditional on the history, basis and classical coins. No witness or promise that $p$ is positive is supplied.
* A restricted preparation uses the [direct access model](returning-from-a-neighbor-with-the-original-clause-reflections.md#model-and-an-upper-bound). The data start at $`o=|+\rangle^{\otimes d}`$. The only gates on them are individual controlled clause reflections at $`\beta=(\ln n)/n`$. It too verifies the actual data word and may require a flag. Let $`p_{\rm raw}`$ be the resulting probability. On verification it answers with that word's public sign. On failure it returns a fresh fair bit. Thus its mean signed score given forcing is its probability of verification given forcing.

Both circuits are uniform and polynomially bounded on all histories, including dead ones and both signed layouts on an unsatisfiable source. Use the same conventions on compilation, verification, coherent controls and inverse as in [the space account](a-single-slope-and-logarithmic-quantum-work-for-the-public-sign.md#space-synthesis-and-adjoints). The claims count the quantum workspace **during preparation**. Polynomial classical preprocessing, the description of the circuit, the input history itself, and reversible simulation of that preprocessing and of the final verifier are separately charged. Inconsistent affine rows can immediately fail. Write
```math
 \tau=\tanh(\beta/2),\qquad
 c_d=(1+\tau^2)^{-d/2},\qquad
 \gamma_d=1-c_d^2.
```
For every fixed $`A>0`$ there are the following two uniform transformations, adding only $`O(\log n)`$ work qubits in either direction. The polynomial time exponents and space constants can depend on $`A,\alpha`$ and the input circuit bound. All expectations are on the joint law **conditional on forcing**, for every sufficiently large satisfiable input.

1. From an ordinary preparation one obtains a restricted one satisfying
```math
 \left|\mathbb E p_{\rm raw}-\mathbb E(\gamma_d p)\right|\le n^{-A}.     \qquad (1)
```
2. From a restricted preparation one obtains an ordinary one satisfying
```math
 \mathbb E p_{\rm raw}\le\mathbb E(\gamma_d p)+n^{-A}.                   \qquad (2)
```

The dimension stays **inside** the expectation. In particular, this compares algorithms even when the original advantage is small or concentrated at selected widths. The second direction uses the same final state and a reversible short-list check. The first works for arbitrary relative phases among successful words. Neither one conditions an execution on a lucky measurement.

Since $`\gamma_d\sim d\ln^2(n)/(4n^2)`$ uniformly at the relevant dimensions, this is an equivalence of inverse-polynomial verified success with the same quantum space up to a logarithmic additive term. With unrestricted polynomial work the [coherent step at the supplied hash](what-one-inverse-at-the-original-forced-hash-recovers.md) can first convert a signed reader to an ordinary verified algorithm. In particular QBIAS would supply a restricted reader on this family. Conversely, a restricted reader of specified positive inverse-polynomial conditional score throughout the bounded-occurrence subfamily would give SAT in $`\mathrm{BQP}`$ by sampling histories and verifying, since forced mass is at least $`3/(32q)`$. The usual cloning reduction gives the bounded-occurrence input and verification projects back. This establishes a conditional comparison. **The arbitrary-input preparation with the required first advantage remains open.**

## Good seeds and the upper price

Write $S$ for the set of surviving free words and $`X=|S|`$. By the [width and cover tests](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md#producing-the-covers), except on negligible conditional mass the affine dimension is at least $`c_0 n^\alpha`$ for a constant $`c_0>0`$. The maximum packed size can of course be linear only. The probability of more than the public tag order $`O(\log^2 n)`$ survivors is negligible given forcing. Indeed any set up to that order has independent tags by the [odd power sums](what-one-inverse-at-the-original-forced-hash-recovers.md). A bucket containing that many points has forced-mask mass at most two to the power one minus the order. Divide by the lower bound on the forced mass. The [free distances](checking-a-short-list-at-one-random-slope-of-the-public-reader.md#why-the-balls-are-disjoint) are at least $`d/3`$ except on negligible additional mass. These are distributional statements. Nothing needs to decide if the supplied history is forced.

At any survivor $u$ the data ray
```math
 g_u=\bigotimes_i\frac{|u_i\rangle+\tau|1-u_i\rangle}{\sqrt{1+\tau^2}}
```
is fixed by all the controlled reflections. Its final overlap in norm against all work is the initial $`2^{-d/2}(1+\tau)^d c_d`$, exponentially small. Now split
```math
 |u\rangle=c_d g_u+h_u,\qquad \|h_u\|^2=\gamma_d .
```
Outside radius $L$ about $u$, the squared norm of $`h_u`$ is at most $`(d\tau^2)^{L+1}`$, by a union bound on $`L+1`$ success coordinates of the product distribution. Take $L$ a sufficiently large constant throughout. The balls are disjoint. Stack the work-valued amplitudes for all $u$ in a direct sum. By Cauchy–Schwarz on the balls, the combined norm on the raw survivors is at most
```math
 \sqrt{\gamma_d}\sqrt{p_{\rm ball}}+
 \sqrt X\left[2^{-d/2}(1+\tau)^d c_d+
                  (\sqrt d\,\tau)^{L+1}\right].
```
Here $`p_{\rm ball}`$ counts the actual probability of lying in the union of balls before any work check. This sharpens the [short-list comparison](checking-a-short-list-at-one-random-slope-of-the-public-reader.md#measuring-a-prefix) at a single slope. To realize $`p_{\rm ball}`$ in the ordinary circuit, find a valid shift of weight at most $L$, store its index and shift the data to the survivor. A counter can check all $`O(n^3)`$ distinct possible ternary clauses using the three affine readings per clause and then run backwards. Enumerate the polynomial list of shifts. For example, reversibly accumulate the number of earlier successes and XOR in the current index only on the first success. Keep the count and index. This takes $`O(\log n)`$ work. Squaring and accounting for the exceptional mass proves (2). All ideal gates in the comparison allow arbitrarily small inverse-polynomial total synthesis error.

## The covered coordinates at adjustable precision

Use the [unmodified construction](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md#coverage-at-a-prescribed-point) and the [two sign averages](a-single-slope-and-logarithmic-quantum-work-for-the-public-sign.md#recovering-two-families-of-gates). Its covered coordinates form $`W\subseteq S^c`$ because membership requires actual violations. Put
```math
 D=\left(\frac{I-\tau X_1}{\sqrt{1+\tau^2}}\right)^{\otimes d},
 \qquad J_W=D|_W,\qquad G_W=J_W^*J_W,\qquad P_W=J_W G_W^{-1/2}.
```
Here $`X_1`$ is the two by two interchange. The restriction selects columns. In this note $`P_W`$ is the **isometry** from the covered coordinates, and $`P_WP_W^*`$ the projector. Write $`t=\tanh\beta`$. The entries of $`G_W`$ are $`(-t)^{|y+y'|}`$. The columns of $D$ are orthogonal to $`g_u`$ except at their own label $u$.

We will need an arbitrarily large **fixed** exponent of accuracy. Here are the substitutions to get it. Choose a large integer $H$. In the earlier covers take $`l=192H\lceil\log_2 n\rceil`$, keep $`256l`$ pool clauses and set the sum cutoff to $`n^{-540H}`$. The other numerical constants are unchanged. The bound on the number of lists per pattern is $`n^{965H}`$, the mean discarded sum at the selected list at most $`2n^{-574H}`$, and the elementary binomial terms scale by the same multiple in their exponents. The pool surjectivity test still loses negligible mass because $`l=O(\log n)`$. Thus for each fixed surviving physical word and each prescribed nonzero free offset $z$, on a good used prefix,
```math
 \Pr_R[u+z\notin W]=O(n^{-20H}),\qquad
 \mathbb E_R(1-2^{-d}|W|)=O(n^{-20H})+2^{-d}.                  \qquad (3)
```
The address $u$ varies with the basis $R$. The physical word is fixed before choosing that basis. At most $`O(\log^2 n)`$ choices of that word will be used in a union bound. The oblique readings have error $`O(n^{-54H})`$ by the square-root aggregation. Taking field degree at least $`62H\log_2 n`$ in the averages makes every simulated elementary gate accurate to $`O(n^{-17H})`$ by the same clock, inverse and root bounds. This concerns the algebraic error. Choose the separate gate synthesis accuracy after fixing the polynomial circuit sizes. Only logarithmically many coherent index bits are needed even at these constants.

Consequently a polynomial circuit of ordinary gates on the logical address $`y+a`$ and its work can be run on the $`P_W`$ coordinates, with a fresh uniform $d$-bit translation $a$. This translation is a **classical coin independent of the entire ordinary computation**, including its basis, public history and question. The full logical input can first be made clean by logical Hadamards. By the [translated comparison](a-single-slope-and-logarithmic-quantum-work-for-the-public-sign.md#translation-across-missing-vertices), the expected norm error for $T$ gates is at most
```math
 O((n^4+T)\sqrt{\mathbb E_R(1-2^{-d}|W|)}+T n^{-17H})
```
plus the synthesis allowance. This compares with the unnormalized restriction of the full logical output, mapped by $`P_W`$. It also holds when ordinary gates touch external work, since each data step can use one matching with diagonal or controlled action on the record space. Split elementary gates into single-bit gates and controlled flips if necessary. Only the number of **logical** operations enters $T$, independently of the much larger block implementation cost.

Before removing the translation, compute a success flag in this same simulation by checking the logical label against the actual source and affine rows, and the original algorithm's optional flag. Keep it. Failed components do not enter the following success calculation. For a given successful address $u$, its present label is $`u+a`$. Flip the first bit, then undo $a$ in order with bit one first. The offsets $`a,a+e_1`$ can be zero at cost $`2^{1-d}`$. Every subsequent offset has first bit one. After conditioning on $a$ use (3) and a union bound on every such offset and every survivor. Hence apart from arbitrarily small inverse-polynomial loss the successful component is now
```math
 \sum_{u\in S} P_W |u+e_1\rangle\otimes w_u,\qquad
 \sum_{u\in S}\|w_u\|^2=p .                                    \qquad (4)
```
The vectors $`w_u`$ can depend on the basis and contain the original work. They need not be mutually orthogonal. The union bound is over all potential survivors in the bucket, so choosing the successful word after seeing the basis is harmless.

## A local inverse square root

For a survivor $u$ and any subset $B$ omitting $u$, define
```math
 v_B=J_B^*|u\rangle,\qquad
 f_B=G_B^{-1/2}v_B=P_B^*|u\rangle .
```
Extend vectors by zero to the full cube. For the punctured cube $`\Omega=\{0,1\}^d\setminus\{u\}`$, the range of $`J_\Omega`$ is exactly $`g_u^\perp`$ by dimension and orthogonality. Consequently
```math
 \|f_\Omega\|^2=\gamma_d .
```
Write $`B_L`$ for the punctured ball of radius $L$ about $u$. We claim, uniformly for $`B_L\subseteq B\subseteq\Omega`$,
```math
 \|f_B-f_{B_L}\|\le C_L n\,r^{L+1},
 \qquad r=\sqrt d\,t .                                        \qquad (5)
```
The constant depends only on the fixed radius. It suffices to compute the vector on a ball centered at zero, then add $u$ to every index.

[Benzi and Razouk, Theorem 3.4](https://etna.ricam.oeaw.ac.at/vol.28.2007-2008/pp16-39.dir/pp16-39.pdf#page=9) bound matrix-function entries using the graph distance of a sparse matrix. Here the off-diagonal entries of the Gram are all nonzero, so that distance is one. We use **total Hamming length of a path with unrestricted jumps** and an absolute majorant that factorizes by bit. This also avoids expanding the inverse in a convergent operator-norm series about identity. Such convergence need not hold.

Set $`H_B=G_B-I`$ on the selected coordinates. Consider a product $`H_B^j v_B`$. A term travels from $u$ to a different initial label, then makes $j$ nonzero jumps. Its absolute coefficient is bounded by $`t^m`$ for total Hamming length $m$, since $`\tau\le t`$ on the first jump. All lengths are at least $`j+1`$. Contributions differing between $B$ and $`B_L`$ must have length at least $`L+1`$. When comparing products, all common paths have exactly the same coefficient.

For $`r<1`$, a path of length $`m\ge k`$ costs at most $`r^k (1/\sqrt d)^m`$. Sum the remaining positive weights over **all** paths, allowing zero jumps and all vertices. The endpoint vector is
```math
 \left((I+X_1/\sqrt d)^{j+1}\right)^{\otimes d}|u\rangle.
```
Its squared norm is
```math
 \left(\frac{(1+d^{-1/2})^{2j+2}+(1-d^{-1/2})^{2j+2}}{2}\right)^d
 \le \exp(2^{2j+2}),
```
by keeping the even terms of the binomial. Thus for fixed $j$,
```math
 \|H_B^j v_B\|\le C'_j r^{j+1},\qquad
 \|H_B^j v_B-H_{B_L}^j v_{B_L}\|\le C'_j r^{L+1}.
```
[LongTiltedPaths.omitted](../lean/LongTiltedPaths.lean) checks the signed comparison grouped by endpoint. For the first bound compare the product with zero, retaining only paths of nonzero jumps in the product.

Let $`p_{L-1}`$ be the Taylor polynomial of degree $`L-1`$ for $`(1+x)^{-1/2}`$ at zero. For $`\lambda\ge n^{-2}`$,
```math
 |\lambda^{-1/2}-p_{L-1}(\lambda-1)|\le C''_L n |\lambda-1|^L .
```
For $`\lambda\ge1/2`$ use the derivative bound on the segment to one. Below $`1/2`$ the function is at most $n$, the polynomial is bounded on the interval and $`|\lambda-1|\ge1/2`$. Every $`G_B`$ has this spectral lower bound by the singular values of $D$. Hence the spectral remainder applied to $`v_B`$ costs at most $`C''_L n\|H_B^L v_B\|`$. Apply the two path bounds to both remainders and the polynomial differences to get (5).

This is also an effective construction. A classical compiler can use $`p_{L-1}(H_{B_L}) v_{B_L}`$ directly, incurring at most another $`O_L(n r^{L+1})`$. It uses only a polynomial-sized matrix at fixed $L$ and a fixed number of products. Inverse-polynomial precision suffices after accounting for the size and normalization. The finite controls below evaluate the local inverse square root itself.

## Preparing and erasing the offsets

Take a unit vector $`z_u`$ by normalizing the computed local coefficients about $u$. Use the sign of each coefficient, without taking absolute values. Since $`\|f_\Omega\|=\sqrt{\gamma_d}`$, (5) and the reverse triangle inequality give, whenever $`B_L\subseteq W`$,
```math
 \|f_W-\sqrt{\gamma_d}\,z_u\|\le C'''_L n r^{L+1}.             \qquad (6)
```
As $`r\le(\ln n)/\sqrt n`$ and $`\sqrt{\gamma_d}`$ is at least inverse polynomial on the good widths, large fixed $L$ ensures a nonzero normalization with a polynomial lower bound. The coefficients relative to the center are independent of $u$, $W$, the basis and the success work.

Starting at (4), prepare this same list of signed amplitudes in an offset index of $`O(L\log n)`$ qubits. A classical list of polynomially many controlled two-level rotations suffices. For each nonzero offset $z$ of weight at most $L$, move from $`u+e_1`$ by turning on the other bits of $z$ and then, if necessary, clearing bit one. These paths have only nonzero offsets, of weight at most $`L+1`$. The probability of missing **any** required vertex for any survivor is
```math
 O_L\left((1+X)n^{L+1}n^{-20H}\right)
```
on good used prefixes by (3). Reserve that entire loss. On the other bases each full matching flip is exact up to the chosen gate accuracy.

The index must now go back to zero. For every candidate offset $`z'`$ in the list, test the shifted physical word
```math
 b+R(y+z')
```
by computing the number of violated source clauses, toggling the zero-count predicate and uncomputing. Only affine parity phases on the current orthogonal label and reversible counters in work are needed. The affine equations hold by construction. XOR the index of $`z'`$ into the offset register on verification. The test does not read the offset register. For $`y=u+z`$, exactly one offset passes by the distance bound. This erases the index coherently even for the simultaneous superposition (4). It never needs to know which word the algorithm found. Ambiguity for close solutions is an actual failure of this operation in the control below.

Let $Z$ have columns $`z_u`$ on $W$, and $C$ have columns $`|u\rangle`$ on the raw output space. Both are isometries by disjointness. Row $u$ of $`C^*P_W Z`$ is $`f_W^* Z`$, using the definition of $`f_W`$ for that center. From (6),
```math
 \|C^*P_W Z-\sqrt{\gamma_d}\,I\|\le
                   \sqrt X\, C'''_L n r^{L+1}.                   \qquad (7)
```
Use the sum of squared row errors and $`\|Z\|=1`$. The same bound holds tensored with identity on the work. Even a tiny marked success component has its raw verified amplitude scaled by the claimed factor, up to this operator error times the successful norm. The verification also requires the recorded mark so failure histories cannot interfere. The earlier full-vector implementation error is paid additively. Norm error $e$ changes any outcome probability on two subunit vectors by at most $`2e`$.

To order the choices, first take $L$ so that the errors in (7) and the ball tail of (2) are $`o(n^{-A-1})`$, for instance $`L=\lceil4A+20\rceil`$. Then bound the number of logical gates including the enumeration and counters by a fixed polynomial depending on $L$ and the supplied circuit. Choose $H$ to pay all these gates, the missing-vertex bounds, translation and the initial error. Finally compile to smaller total synthesis error on that resulting clock. There is no loss exponential in $`L\log n`$ beyond a polynomial in $n$ of fixed degree. The estimates prove (1). When using a superposition of masks, keep all compiler inputs and coins and use reversible classical control, then reverse all work for the coherent call. Use the actual asked-for sign on a verified word. An independent fallback bit on the other branches cancels from the clean signed amplitude. This is a uniform gate construction with no access to the hidden accepting set.

### Just the first layer

For a simpler leading-order version take only the uniform immediate neighbors. For a normalized superposition of centers including arbitrary work let $`c,g,v,w`$ denote its computational, tilted, uniform-neighbor and $`P_W`$-mapped neighbor images respectively. Then $`v,w`$ have unit norm and $`g\perp w`$. For $`a\ge\|v-w\|`$, $`b'\ge\|g-c-\sqrt d\,\tau v\|`$,
```math
 -\mathrm{Re}\langle c,w\rangle\ge \sqrt d\,\tau(1-a^2/2)-b'.
```
The [single-word moment estimate](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#from-the-label-to-the-right-neighbor) gives $`a=O(\sqrt{Xd}\,\beta)`$. Indeed the one-center moments of orders $`1,2,4`$ differ from one by $`O(d\beta^2)`$, and summing over centers loses at most $`\sqrt X`$. The tilted expansion gives $`b'=O(\sqrt X\, d\tau^2)`$. Both errors are small enough for the leading factor. [SimultaneousNeighborReadout](../lean/SimultaneousNeighborReadout.lean) checks this real-inner-product step and the lower probability after adding orthogonal failure and coherent implementation error. The stronger additive comparison (1) uses the longer local vector in (6).

## Checks with the actual two signs

[The unpadded replay](../experiments/erasing_a_neighbor_direction_with_the_public_source_verifier.py) uses six names. Every triple admits only the restrictions of one six-bit word and its complement. A single active affine row leaves five free bits. There are 2,087 activation names and 7,967 base clauses. Every nonconstant relative word violates a triple at each physical name, so positive unions of the actual forbidden projections supply both sides of every bit reading in this finite example. The replay applies the [two averages](../experiments/rotating_a_small_bias_family_of_oblique_clause_signs.py) at the six-name slope using the full set of 32 signs.

The test ordinary circuit has uniform label probabilities and attaches two unit work vectors of overlap $`1/2`$, with a relative phase of $`\pi/3`$, selected by a label bit. Its live verified probability is $`1/16`$. Both true labels, and both signs on masks where they agree and where they differ, are kept. Inverse checks use the entire 1,024-dimensional preparation including mark, index and work, with the two response coin outcomes and eight low masks at both polarities. For each chart all 32 translations enter the average and four enter the inverse checks. The actual two printed trials at two masks and both polarities have 256 candidate lifts per chart. Changing just the active affine constant kills both words and gives zero hits.

| Distance between solutions | Translations with every route present | Raw hit with erasure | Raw hit keeping direction |
|---:|---:|---:|---:|
| 5 | 28 | 0.004692683 | 0.000942931 |
| 3 | 28 | 0.004937354 | 0.001003934 |
| 2 | 0 | 0.001272505 | 0.001494053 |

At distance two there are two shared neighbors. The inner product of the two intended first-layer vectors is $`0.4`$. Erasure can hurt. At distance three the two covered first-layer center amplitudes have off-diagonal entry $`-0.024634315`$. The two singular values are $`0.289547425,0.338816055`$. The first-layer lower estimate for the smaller one gives $`0.222006315`$. These finite calculations retain interference terms between centers.

[The local inverse replay](../experiments/localizing_the_inverse_square_root_near_a_missing_free_word.py) starts at (4) and uses the same lifted input. It evaluates the exact ball inverse square root and the real erasure, compressing onto the accepted rows with the index clean. At distance five the least squared singular value rises from $`0.098368976`$ on the first layer to $`0.101236134`$ with two layers, against $`\gamma_5=0.102953121`$. At distance three the two-layer balls meet and the corresponding value falls to $`0.017238929`$. The off-zero index block has Frobenius norm $`1.084948964`$ for the two input columns. This norm is not a probability.

A separate check covers 198 pairs of restricted path products on seven bits. The largest entrywise ratio to the enlarged bound was $`0.245645`$ rounded up. For an isolated missing word we also evaluated the full inverse on the symmetric subspace. The cube adjacency between successive normalized layers has entries $`\sqrt{(j+1)(d-j)}`$ by counting edges. Exponentiating this tridiagonal matrix at $`-\beta/2`$ and dividing by $`(\cosh\beta)^{d/2}`$ gives $D$ on those layers. With $`d=n=512`$, the relative loss from $`\gamma_d`$ is about $`0.00928`$ at radius one, $`0.0000765`$ at two and $`0.000000366`$ at three. These are floating-point controls, without simulating the polynomial synthesis clock.

The signed archive replays matched. The two Lean files use Mathlib with Lean 4.19 at trust zero and report `propext`, `Classical.choice` and `Quot.sound`. They check the indicated estimates, leaving the uniform circuit transformations and probability law to the argument above. No new circuit having the required ordinary success on all positive instances is obtained here. In particular, granting $`P=\mathrm{BQP}`$ does not furnish that preparation.

## Final diagnostic · Which sign needs coherent control?

A natural question about (1) is whether the location of the missing point can be obtained just by running the compressed cube dynamics, without making the simulated logical computation depend on the formula. On a specific family, **the distinction between a sign and an uncontrolled phase decides this test**. This diagnostic deliberately restricts what the last program sees. The real public problem gives the entire formula. In particular the following lower bound on that program is not a QBIAS lower bound.

For every $n$-bit $w$, print every triple of sites and, in the same relative order, the seven clauses forbidding patterns other than the restriction of $w$. Index each by the triple and its nonzero three-bit difference from that restriction. The compiler gets the signed input. It has a single solution, easily recovered classically. On a forced seed $`w=b+Ru`$ for a unique free label $u$. Here use the full punctured cube as $W$. All invalid words violate some clause through **each** physical variable, because a triple can contain that variable and one where the word differs. Thus positive unions of violation spaces give both sides of each physical reading on $W$. Grouping by the actual forbidden value gives $`x_i`$, while grouping by the difference bit gives $`x_i+w_i`$. The latter grouping uses just the clause indices. Apply a left inverse to $`x+b`$ or $`x+w`$ respectively. In particular the product of signs and the two short-seed averages work in either labelling. Extra scalar signs cancel in the averages.

Extend the polar isometry by a zero column at $u$ and call the square matrix $`T_u`$. Put $`\Pi_u=T_u T_u^*`$, $`J_u=I-\Pi_u=|g_u\rangle\langle g_u|`$. This $`J_u`$ denotes a rank-one projector only in this diagnostic. The two clean phase gates for parity index $p$ are
```math
 A_{u,p}=J_u+T_u Z_p T_u^*,\qquad
 B_{u,p}=J_u+(-1)^{p\cdot u}T_u Z_p T_u^* .
```
Here $`Z_p`$ acts on the **full** logical cube. The gates result by exponentiating the two readable bit projections at time $`\pi`$, taking identity on the omitted physical direction. They use the actual controlled queries of (1) and can have any prescribed inverse-polynomial accuracy on clean work. The finite computation below uses the exact blocks.

### With relative control

A controlled comparison $`B_{u,p}A_{u,p}`$ between Hadamards on the control writes $`p\cdot u`$ everywhere on $`\Pi_u`$. Repeating for a basis of parities produces $u$ there, and zero on $`J_u`$, without mixing these subspaces. The exceptional weight on the uniform input is at most $`n^2 2^{-d}`$. This particular read uses $d$ auxiliary bits. In the public problem absolute values would already be available from the printed formula. To test the small-work construction even **without** the absolute readings, use the relative gates to run the logical computation in coordinates $`y+u`$. Flips commute with this translation and the orthogonal signs now read those coordinates. The desired label is zero. Use the independent translation and logical Hadamards of (4) to target zero, undoing the translation after moving to its first neighbor. In this application the omitted fraction is exactly $`2^{-d}`$. All nonzero offsets are present. The erasure test needs only to check whether a shifted relative label is zero, which takes controlled relative bits and a counter. Thus the comparison (1) reaches $`\mathbb E\gamma_d`$ up to the stated additive tolerance using logarithmic ancillary work. Even though $u$ is not given to this program, the **relative grouping of actual signed clauses** supplies the direction it needs. This is a positive example with ordinary classical elimination or inspection available.

### Keeping the same geometry but hiding the relative control

For the adverse test give a subsequent program the width, affine system, basis, mask and polarity. Allow arbitrary gates independent of the plant given that data. Grant ideal clean evolutions
```math
 \exp(-i t' T_u H T_u^*)
```
for any plant-independent Hermitian $H$ on the cube and work, extending $`T_u`$ by identity on work in the tensor product. The clock bounds the sum of $`|t'|\|H\|`$ and the number of calls by a polynomial. This grants controlled absolute signs, all compressed bit moves, reflection about the span and their inverses. Allow also coherent tests of equality to the actual word and either proposed sign, and **bare** $`B_{u,p}`$ calls with classically selected $p$. Here equality tests can check the physical word and its sign together. An isolated sign oracle returning the answer without a candidate word is not supplied. No coherent choice of making a relative call or of its index is included. There is no access to the individual signed clauses, their compilation or arbitrary unused columns of a synthesis unitary in this adverse test.

[The global phase argument of Araújo, Feix, Costa and Brukner](https://arxiv.org/pdf/1309.7976#page=2) distinguishes controlled from uncontrolled unknown operations. Here the ambiguity is **not** a global phase on the whole input. At a nonzero relative parity the two unitaries after the sign adjustment are distance two in operator norm. We have to charge the residual and the dependence of every compressed evolution on the missing word. We use the [query comparison of Bennett, Bernstein, Brassard and Vazirani, Theorem 3.3](https://arxiv.org/pdf/quant-ph/9701001#page=7) in the form of a direct hybrid.

Choose the plant uniformly. Conditioning on a fixed pre-mask seed, consistency, forcing and basis leaves $u$ uniform on $`K=2^d`$ labels. The mask remains fresh since a singleton forces every mask. For an operator family $`L_u`$ use
```math
 \mathcal N(L)=\sup_{\|\psi\|=1}
        \left(K^{-1}\sum_u\|L_u\psi\|^2\right)^{1/2}.
```
This norm is unchanged on adding arbitrary spectator registers. A fixed right factor or a uniformly bounded left factor costs at most its operator bound. Set $`Q_u=|u\rangle\langle u|`$, $`E_u=I-Q_u`$, $`M=D^2`$, $`M_u=E_u M E_u+Q_u`$. Then
```math
 \mathcal N(Q)=K^{-1/2},\quad
 M_u-M=-Q_u M-E_u M Q_u+Q_u,\quad
 \mathcal N(M_u-M)\le(2n^2+1)K^{-1/2}.
```
Both positive matrices have minimum eigenvalue at least $`n^{-2}`$. Integrate the resolvent identity in the scalar representation
```math
 \lambda^{-1/2}=\frac{2}{\pi}\int_0^\infty(\lambda+s^2)^{-1}\,ds .
```
The two resolvent norms cost at most $`(n^{-2}+s^2)^{-2}`$ together, with the fixed one on the right. Its integral including the factor $`2/\pi`$ is $`n^3/2`$. Since
```math
 T_u=D(M_u^{-1/2}-Q_u),
```
both $`\mathcal N(T-I)`$ and $`\mathcal N(T^*-I)`$ are at most $`3n^6/\sqrt K`$ using $`\|D\|\le n`$. For the adjoint use the same bound on the Hermitian inverse-root difference with $D$ on the right. The compressed Hamiltonian differs from $H$ on a fixed input by at most $`6n^6\|H\|/\sqrt K`$ in this norm. Integrating against the reference evolution gives this times $`|t'|`$ for the corresponding query.

For a bare relative call we can multiply its entire unitary by $`(-1)^{p\cdot u}`$ without changing any probabilities. Its difference from $`A_{u,p}`$ is then at most twice the projection $`J_u`$ in amplitude. The matrix with columns $`g_u`$ has norm at most $n$ by the same single-site singular values as $D$. Hence $`\mathcal N(J)\le n/\sqrt K`$. The absolute call has the evolution bound above. A verification call on a supplied candidate differs from constant failure by at most $`2/\sqrt K`$ in the same norm since each candidate can be right for at most one $u$.

Telescope against the plant-independent reference evolution. Even with classical choices, apply each comparison to the unnormalized reference branches, which are independent of $u$. Their squared norms sum to one, and a scalar phase on a measured branch has no observable effect. Equivalently use trace distance for classical records and average the one-call bounds by Cauchy–Schwarz. This gives an average final distance at most a polynomial times $`K^{-1/2}`$. The reference answer itself has signed bias at most $`K^{-1/2}`$ averaged over masks and plants. Indeed the public tags are distinct, so the mean square over uniform masks of the average of their signs is $`1/K`$. The polarity is independent.

Finally on a singleton source forcing at width $m$ costs $`2^{-m}`$, independent of the plant. Widths above $`n/2`$ have negligible conditional mass, with $`d\ge n/2`$ elsewhere. The signed score averaged over the plants is negligible, ruling out a positive inverse-polynomial guarantee on every one of them for this subsequent program. This lower bound survives giving the clean comparison gates polynomial accuracy if the cumulative error is chosen below the requested advantage. It cannot discard leakage through a physical implementation which exposes more than that interface. The extra information exists in the actual public problem.

[The control](../experiments/keeping_the_sign_when_controlling_a_tilted_clause_readout.py) uses six names, the same affine row as the previous replay, each of 32 possible plants in that bucket, and 32 parity indices. All 1,024 relative identities agree, including the scalar discrepancy on the omitted ray. The two metric averages agree as well. The observed norm $`\mathcal N(T-I)`$ is $`0.34318046`$, and the ray mass at the uniform state is $`0.11165844`$. The controlled comparisons recover the missing label with probability at least $`0.88834155`$ on every plant, with the full inverse checked. Even the bare product can change this small state, with minimum squared overlap $`0.60323667`$. The two printed examples have 2,087 names and 7,987 base clauses each, with 512 signed candidate lifts in total. These controls isolate the direction available to a controlled reading. For a general formula no simultaneous relative indexing by a single solution has been exhibited.

### Full width and inverse check for the control

One coherently indexed call to each clean family gives the same readout. Hadamards on the index before and after the product give amplitude operator
```math
 2^{-d}\sum_p(-1)^{p\cdot y}B_{u,p} A_{u,p}
 ={\bf1}_{y=0}J_u+{\bf1}_{y=u}\Pi_u.
```
These calls include the cost of computing the individual controlled bit operations for the selected parity. Verify the indexed candidate $`b+Ry`$ on the source and affine rows. If verified, apply its fresh answer sign. Otherwise use a fair coin for the phase, so the failure component has zero clean amplitude after undoing the coin. Undo the indexed comparison and preparation. On a forced input the amplitude at the original clean state, multiplied by the correct sign, is precisely the verified probability. The replay checks the inverse and both projected components on all 32 plants. This version reads the **work index**, outside the raw data restriction in (1).

Write $`q=2^{\lceil\log_2(n+2)\rceil}`$. Width $m$ has probability $`(q-4)/q^2+(4/q){\bf1}_{m=0}`$. For a fixed plant each of its first $m$ row tests passes independently with probability $`1/2`$, leaving uniform independent linear parts on success. Starting at $`d=n`$, each passing row keeps $d$ with probability $`2^{-d}`$ and otherwise reduces it by one. Translate the affine origin uniformly by a free word, making $u$ uniform at every dimension without changing the supplied rows. The uniform input projects onto $`J_u`$ with squared norm $`((1+\tanh\beta)/2)^d`$ by the product formula for $`g_u`$. The zero label also succeeds there. Thus at fixed $d$ the mean clean signed amplitude is
```math
 1-(1-2^{-d})\left(\frac{1+\tanh\beta}{2}\right)^d .
```
Averaging with the exact forced dimension masses gives $`0.920633`$ at $`n=6`$, where the forcing probability is $`1279/2048`$, and $`0.996771`$ at $`n=12`$. The larger checks at $`n=30,60`$ evaluate this formula only. All these values use ideal clean comparisons and the special relative indexing above.
