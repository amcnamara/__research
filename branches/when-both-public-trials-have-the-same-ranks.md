# When both public trials have the same ranks

December 15, 2026. Family 947, BIAS, r1855. Start with **any** small payload formula, which may have just one unknown word. There is a polynomial-size proper extension preserving every word uniquely with the following joint properties under [the binary public experiment](one-witness-from-the-average-over-forced-histories.md#one-activated-input).

* Almost all forced histories defeat the [rectangular multiplication reader](a-signed-public-answer-without-knowing-the-selector.md) at **every** fixed degree. Even the full profiles of dimensions at the indicated growing caps are independent of the random coefficients, right sides and requested answer outside a small exceptional set. This includes observations made after pinning many source bits.
* The original Boolean gate encoding admits the same statement for a specified **weighted** filtration. Under ordinary degrees, low-degree refutation still fails. A comparison of the complete ordinary rank profiles of the gate-expanded system is left open.
* Granting [Xiao, version one, Section 3 and Lemmas 4.1–4.2](https://arxiv.org/pdf/2612.22450v1#page=4), even a search for small bounded-depth Frege refutations with parity gates fails to separate the two signs on this family. This last result uses a second argument and a specified extra factor. The rank argument needs no such theorem.

The formula and both signed trials are public. These are failures of concrete strategies for obtaining a bit. They give **no** lower bound against an arbitrary reader of the source and seed. For example the compiler can be given an easy payload, and a reader can strip the added constraints.

## Degrees and scales

Use binary polynomial calculus at cap $D$ as in [the reader](a-signed-public-answer-without-knowing-the-selector.md#the-spaces-to-split). In particular a variable may multiply any relation of degree at most $`D-1`$. Work with squarefree representatives throughout. Write $`A_j`$ for the image of degree at most $j$ in the final closure, $`A_{-1}=0`$, and

```math
 G_j=A_j/A_{j-1},\qquad H(X)=\sum_{j=0}^D(\dim G_j)X^j.
```

Products are well defined through total degree $D$, by the closure rule. On the associated graded algebra $G$ the square of each variable vanishes. All series calculations below discard degrees above $D$.

Take a growing power of two $r$, use $`n=128r^2`$ source positions and the ordinary tag parameter $`t=\lceil\log_2(n+1)\rceil^2-1`$. Set

```math
 s=\lfloor\log_2(2t)\rfloor,\qquad
 B=\left\lfloor\frac r{s+2}\right\rfloor,\qquad
 L=\left\lfloor\frac B5\right\rfloor.
```

Thus $`L=\Theta(\sqrt n/\log\log n)`$. Take any proper payload on at most $`\lfloor L/2\rfloor`$ bits. This restriction can be met by increasing $r$ polynomially. Use distinct sets of names for all the factors.

### First factor, one per independent direction

Use $r$ independent copies of [the wrong switch](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md#the-wrong-switch), each with $`r+1`$ pigeons, $r$ holes and a left-degree-three boundary expander. Grant the linear binary polynomial calculus degree lower bound from [Mikša and Nordström, Theorem 4.9 and the paragraph that follows](https://arxiv.org/pdf/1505.01358#page=20). Only existence of the graphs is needed. The compiler takes the graphs as parameters. No graph finder or nonuniform advice is available to the reader. The graph claim concerns unsatisfiability under the wrong setting, throughout this note.

In one copy the switch $g$ is implied by every edge bit. Exclude pairs sharing a pigeon or a hole. With incident bits $`a,b,c`$ and private $y$ use

```math
 (\neg g\lor a\lor y),\quad(\neg y\lor b\lor c),\quad
 (\neg y\lor g),\quad(\neg y\lor\neg a).
```

Seven clauses on three private bits force them all zero. Pad binary clauses with one of those zero bits. Add an independent bit $w$ with $`w\Rightarrow g`$. The first $r$ public positions are exactly the $w$ bits, one per copy. The genuine assignment in each copy is all zero.

For every $`3\le D\le L`$, no degree-one relation in a copy has coefficient one at $w$. Otherwise substitute $`g=1`$, the three padding zeros and $`y=1+a`$ at each pigeon. Compare the substitutions $`w=0,1`$ and add the resulting proofs. The result derives one at cap $D$ from the graph axioms. The substitutions send each step to addition or multiplication by a constant, bit or complement within the cap. This contradicts the cited lower bound for large $r$.

### Remaining factor

Use the payload and fill remaining positions with uniquely determined names. One can just pin the extra bits to zero for the rank statement. For the proof-size statement below use the same budget of $n$ positions to include a second guarded contradiction and its conditional slack bits. In both cases the number $M$ of genuine words is exactly the payload count. The rest of the rank proof treats this entire factor as arbitrary.

## Two strictness arguments

Consider adding a binary equation $Q$ of degree $a$ with $`1\le a\le D`$ and leading symbol $`\theta\in G_a`$. Multiplication by $`\theta`$ squares to zero through the available degrees. Call it exact at multiplier degree $j$ when

```math
 \ker(\theta:G_j\longrightarrow G_{j+a})=\theta G_{j-a}
```

with negative spaces zero. Assume this for $`0\le j\le D-a`$. These are tests in the **old** space.

1. In the filtered quotient the new relations are precisely $`Q A_{D-a}`$, with the expected filtration. If a product $`Qp`$ drops degree, the top of $p$ at degree $j$ is $`\theta v`$. Lift $v$ to $`u\in A_{j-a}`$. Replace $p$ by $`p-Qu+u`$. This lowers its filtration without changing the product because $`Q^2u=Qu`$ within the cap. Iterate. In particular a product of degree at most $`D-1`$ can be multiplied again by any variable, so this span is closed even under renewed cancellations. It is generated by legal multiplications of the new equation. The graded quotient is exactly $`G/(\theta)`$, and its series is $`H/(1+X^a)`$. Indeed the rank from $j$ equals $`\dim G_j`$ minus the rank from $`j-a`$. This statement also covers a zero old quotient.
2. Inside $G$ one can test exactness using a finite descending filtration in each degree, preserved by multiplication by $`\theta`$. If a leading component is a cycle at its filtration index, write it as a boundary there, lift the preimage and subtract that boundary upstairs. Its image is unchanged and its index increases. Iterating proves exactness for actual cycles. For any image lying at index at least $i$, the same correction through indices below $i$ gives a preimage at index at least $i$. Thus the graded pieces of the quotient for this second filtration are just the corresponding quotients of the pieces. This also permits successive equations.

[Lean](../lean/PublicBitSubspaces.lean) checks these reductions in `strictImage` and `liftLayers`. For the first, extend the partial map linearly off the available multiplier space. The lemma uses idempotence only on multipliers of degree at most $`D-2a`$. The homology hypotheses still need to be proved.

## Separating the free directions

Allow up to $L$ arbitrary source pins, possibly inconsistent or chosen after seeing the trial. Move all touched copies, at most $L$, into the remaining factor. Compute the old quotient at cap $D$ with these pins but without the affine rows or answer.

For disjoint factors this filtered quotient is their tensor product truncated to total degree $D$. To see this, choose bases adapted to the final filtrations in the factors. A single factor relation of degree $j$ derived using the full cap can be multiplied **after derivation** by other variables through external degree $`D-j`$. This reduces every product to the proposed tensor basis. Conversely mapping monomials to products of the factor classes respects linear combinations and every allowed multiplication, since the reduction never raises a factor degree. It kills the axioms and hence all the relations. This proves independence too.

Pass to the associated graded. Each untouched copy splits linearly as

```math
 G^{(i)}=\langle 1,w_i\rangle\oplus J_i.
```

Here the first part is an exterior algebra on one letter and the second part is a positive-degree ideal. Project all other degree-one generators to zero and discard all higher degrees. This is well defined by the absence of a linear relation involving $`w_i`$, and products of two positive-degree generators map to zero.

Use the descending filtration by total degree $`\rho`$ spent in the $J_i$ factors and in the remaining factor. More explicitly, use homogeneous bases in the displayed splitting, charge the degree only on the second summands and in the remaining factor, and retain basis tensors of charge at least the filtration index. Multiplication cannot decrease the charge. Fix the occupied second summands, their basis terms and a term of the remaining factor at exact charge $`\rho`$. There are at most $`\rho`$ occupied copies. The other untouched positions give a full exterior algebra, shifted in degree by $`\rho`$ and cut off at total degree $D$. At this index multiplication by a symbol acts by retaining only its letters from these free positions. Every other generator either vanishes or raises the charge.

For the first $L$ affine rows require that every nonzero combination on the first $r$ positions have weight greater than $`2L`$. The failure probability is at most

```math
 (2^L-1)2^{-r}\sum_{j=0}^{2L}\binom rj=2^{-\Omega(r)}.
```

Thus after discarding pinned and occupied positions the rows stay independent in every relevant piece. Multiplication by a new nonzero linear form in an exterior algebra is exact, as seen by extending it to a basis. By the two strictness arguments, after any $`m\le L`$ rows, each piece remains exterior modulo the projected rows, and the series becomes

```math
 H_{\mathrm{rows}}=\frac{H}{(1+X)^m}.
```

The same calculation applies to any $m$ independent combinations of those rows with arbitrary right sides. It is uniform over the pin choices. If before adding the rows the quotient vanishes, no calculation is needed and all the profiles remain zero.

## Why the high-degree mask does not change the comparison

In this section the ambient tower field has degree $n$, with subfield $`K=\mathbb F_{2^r}`$ on the first $r$ bits. The product implementation uses a quadratic tower with the lower half as subfield at each step. Thus restricting the input to these bits restricts its powers to $K$. For an odd exponent $`j\lt2t`$, the degree of its output bits is at most the number of ones in $j$, by Frobenius linearity. The largest such weight is $s$. With probability $`1-2^{-r}`$, the mask on the coefficient of $`j_*=2^s-1`$ restricts to a nonzero functional on $K$. Require just this.

### Exterior depth of the symbol

Take the formal degree $s$ part of the restricted answer on all $r$ letters, now with squares zero. Its multiplication complex has no homology at degrees below $B$. Here is the argument.

Extend scalars to $K$, which preserves the rank tests. For the input $`X\in K`$ take the linear coordinates $`u_i=X^{2^i}`$ for $`0\le i\lt r`$. They are independent over $K$ since a nonzero linearized polynomial of degree at most $`2^{r-1}`$ cannot vanish on the entire field. This is an invertible change in the exterior algebra in characteristic two. Express the output functionals as absolute traces using the nondegenerate trace pairing. Each exponent of weight $s$ gives a sum of translates, cyclically in the $u_i$, of its support monomial. The scalar coefficients are the Frobenius conjugates of the trace coefficient. In passing from the Boolean powers to the top symbol, products of linear forms are precisely exterior products. Lower weights contribute nothing here.

All the supports fit into windows of length at most $`s+1`$. The exponent $`j_*`$ gives all runs of $s$ consecutive positions with nonzero coefficients. No other odd exponent of this weight can give such a run. Retain $B$ runs of length $s$ starting at multiples of $`s+2`$ around the cycle and kill the other letters. There are at least two omitted positions between consecutive runs, also at the wrap. A window crossing the gap cannot contribute $s$ retained letters. The new symbol is therefore the sum of $B$ disjoint volume monomials with nonzero coefficients.

In each run multiplication by its volume term pairs the unit with the top monomial and kills all nonempty proper submonomials. Split the tensor product according to this pair versus the middle summand in each run. If a pair occurs, the inverse from its top to its unit, zero on the unit, is a contracting homotopy there. Contributions from the other runs cancel twice in characteristic two. The all-middle part begins at degree $B$. Restoring omitted letters does not reduce this lower bound. Filter by degree in those letters and use the cycle correction in the second strictness argument. This proves the claimed depth.

### Price of one lost direction

In a full exterior algebra write $T$ for multiplication by this symbol, and $e$ for multiplication by a nonzero linear form. They commute. If $T$ has zero homology below degree $b$, it has zero homology modulo $e$ below $`b-1`$, for $`s\ge2`$.

Indeed, for a cycle represented by $u$ of degree $`i\lt b-1`$ modulo $e$, the element $`eu`$ is an actual cycle. Write $`eu=Tv`$. Then $v$ is a cycle modulo $e$ of strictly smaller degree $`i+1-s`$. Inductively write $`v=Tw+ez`$, taking negative pieces to be zero. Consequently $`e(u-Tz)=0`$, which makes $`u-Tz`$ a multiple of $e$. This is the required boundary in the quotient. The [Lean lemma](../lean/PublicBitSubspaces.lean) `killLetter` proves the induction for commuting graded maps with the stated exactness of $e$.

In each piece we have killed at most $`L+\rho+m`$ directions, including the rows. Its shift by $`\rho`$ gives total depth at least $`B-L-m\gt D`$ for $`D\le L`$. Use the full exterior calculation only at source and target degrees available under the cap. The two strictness arguments now give, for $`s\le D\le L`$, **both** final series

```math
 H_0=H_1=\frac{H}{(1+X)^m(1+X^s)}\pmod{X^{D+1}} .
```

Here the last equation is the actual mask parity plus the polarity and the prescribed answer, with all gate definitions substituted. Its leading action on a piece is exactly the symbol just analyzed. There is no independence assumption on individual monomials of a random polynomial.

### Why no direction survives splitting

Before adding the mask, suppose a common bit direction has highest degree $`j\lt D`$. Its leading class is killed by every degree-one generator because multiplication is equal to a scalar on the direction. At its first nonzero charge component, take a nonzero piece. An exterior algebra on at least $`r-L-\rho-m`$ letters has no common annihilator of all its letters below the top degree, by inspecting monomials. Here $`j-\rho`$ is too small. This rules out every direction, valid or spurious, for $`3\le D\le L`$.

After adding the mask the same conclusion holds for $`j\le D-s`$. In the piece modulo the mask symbol, take an exterior representative $p$. If every letter times $p$ is a multiple of the symbol, the symbol times $p$ is killed by every letter in the full exterior algebra. Its degree is still below the top, hence it vanishes. Exactness makes $p$ itself a multiple of the symbol. This is a contradiction. All equalities defining the multiples were available through degree $`j+1`$, and the final exactness is used at multiplier degree $`j-\rho`$.

## Cost of the actual public gates

The trial used here is the Boolean body underlying [the signed offsets](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py), with all the history and marker positions pinned. This uses the actual AND and XOR chains, including the field products. It concerns proofs on that formula, with no extra proof variables. No lower bound on proofs on a different matrix encoding is implicit.

Give source positions weight one and every other position weight $`W=s+1`$. At weighted cap $D$ charge the sum of the weights, allowing a multiplication by a variable of weight $a$ from weight at most $`D-a`$. For $`3W\le D\le L`$ the entire weighted profile is exactly the series above.

* Substitute the pinned history, marker and every canonical gate value. As functions of the source, all new names have binary degree at most $W$. Comparators are constants. The affine rows have degree at most one. In the first squaring all intermediate bits have degree at most two and the completed square is linear. Each subsequent product multiplies the previous odd power, of degree at most $s$, by this square, costing at most $`s+1`$ through its internal partial sums. The mask read and accumulation do not raise this bound.
* Substitution sends multiplication steps to allowed linear combinations of steps. The input violations go to zero, a source violation, an activated equation, the answer equation, or such a violation times a padding indicator. Thus no new relations arise on the projected classes.
* Conversely, the gate equations are available at weight at most $`3W`$ by adding their forbidden indicators. Sum over both values of each padding bit. A Boolean function vanishing on the valid local truth table is the sum of its failing singleton indicators. In particular the polynomial “output plus gate value” is available. Induction through the gates gives each variable equal to its canonical polynomial. In this induction replace arguments in a product one at a time, costing at most $`2W`$ for the product. Substituting in the remaining requirements gives the original source, active affine rows and the answer equation. For the two opposite implications binding the answer, pin the marker and take the surviving implication. Replacing any one variable in a monomial by its canonical polynomial never raises its assigned weight. This gives the inverse on every filtered piece, including pieces below the weight needed to derive the gate identities.

For ordinary unweighted cap $d$ with $`3\le d`$ and $`Wd\le L`$, proofs project at cap $`Wd`$. When the payload is satisfiable and there are no extra pins the old constant survives, so neither sign can be refuted. This remains true with the convention that only the multilinear result of a multiplication is charged, using $`W(d+1)`$ for the projection instead.

There is also a direct failure for unweighted splitting on **all** public variables at cap $d$ in either trial, for directions of degree $`k\le d/2`$. If $p$ is a nonzero such direction with joint label $v$, the bit equations imply $`p^2=p(v)p`$ by multiplying successively, since $`2k\le d`$. Thus $`p(v)=1`$. If $v$ verifies, the projected $p$ evaluates to one on the corresponding actual source word, hence stays nonzero. Its projected degree is at most $`kW\le dW-s`$, contradicting the no-direction result at cap $`dW`$. Spurious labels are rejected. This last argument does not identify every unweighted gate rank.

## A second check using proofs of small size

The following optional choice of the remaining factor keeps the same positive words and rank proof. It rules out a different way of obtaining a signed signal, by waiting for a short refutation in the system of [Xiao, Section 2.2](https://arxiv.org/pdf/2612.22450v1#page=3). The recent preprint is an external premise for this part. In particular its local evaluation is stronger than a bare degree lower bound.

Use the ternary-flow contradiction $`F_{b,3}`$ there with $`b=\lfloor c\sqrt r\rfloor`$, for an absolute constant $`c\gt0`$ small enough that all its variables, and one additional variable per clause, fit into $r$ positions. This uses the quadratic upper bound on its size parameter in Section 2. For characteristic two, grant Lemmas 4.1 and 4.2. They supply maps with a local evaluation through $`J=\lfloor b^{1/100}\rfloor`$, Boolean on a subspace of at least half the ambient dimension, annihilating all clause violations there. By Definition 3.1, polynomials of degree at most $J$ equal on Boolean inputs give equal evaluations there. The same holds for ordered products when the sum of degrees fits.

Use a new guard $g$ in the remaining factor. If it is zero impose just the payload and force all unused variables to zero. If one impose the flow contradiction and force the payload bits to zero. The first $r$ positions remain as before, the next $r$ hold the flow bits and their conditional gates. Put everything else so far, including the guard and all first-factor cells, in the first $`N=n/8`$ coordinates. This fits since each of the first $r$ cells uses $`4(r+1)+5`$ bits counting its extra direction. Any vacant positions there are fixed to zero. The last $`n-N`$ positions are free when $`g=1`$, zero otherwise.

To impose a width-three clause with literals $`a,b',c'`$ conditionally on a bit or literal $l$, set a private bit $`y=l(1+a)`$ and require $`\neg y\lor b'\lor c'`$. Narrower clauses can be guarded directly. Use the proper ternary truth tables and both signs of padding where needed. Auxiliary bits on the disabled side are zero, including those witnessing an inactive payload clause. On the false side all these extra names can be chosen as constants or literal complements of flow bits. For each guarded clause on this side, the resulting violations are either zero or multiples of its original violation by padding indicators.

### One affine line for each requested sign

Identify the whole $n$-bit vector with $`P=\mathbb F_{2^n}`$. The coordinate projection $`\pi`$ to the first $N$ positions is $K$-linear. Indeed each consecutive aligned block of $r$ bits is a copy of $K$ in the recursive basis. Let $`\tau`$ be the top quadratic generator, so $`\tau^2=\tau+\gamma`$ with $`\gamma\ne0`$ in the lower half-field. Let $e$ have one in the first bit of the second block and zero elsewhere. Let $a$ prescribe the constant first $N$ positions of the false side, with second block set to zero, setting the first-factor cells to their real zeros. All

```math
 \Lambda=\{\lambda\in P:\pi(\lambda)=e,\ \pi(\tau\lambda)=a\}
```

are nonzero, and $`|\Lambda|=2^{n-2N}`$. In fact if $`\lambda=u+\tau v`$ the two tests fix the projections of $u$ and $`\gamma v`$ independently. On the affine line

```math
 x_\lambda(y)=\lambda(\tau+y),\qquad y\in K,
```

the prescribed positions are exactly $`a+ey`$. Thus the entire flow block is writable and the remaining slack bits are affine in it. We ask that every active row vanish and the mask give the requested sign on the **whole line**. Only afterwards set the second block to the flow bits and their required affine extensions.

Fix all row constants, the constant coordinate of the mask, the polarity and the desired sign. For a fixed line, one affine row restriction has rank $`r+1`$, since $`\tau\notin K`$. Every constant restriction is attainable. For the mask, the nonconstant input coordinates range over the powers $`\lambda^j(\tau+y)^j`$, for odd $`j\lt 2t`$. The linear coefficient alone realizes either constant. The rank of the full restriction is independent of $`\lambda`$ by invertible coordinate scalings and at most

```math
 \sum_{j\ \mathrm{odd},\ j\lt2t}r(j+1)=rt(t+1)
```

by expanding each power over $K$. Therefore the success probability $p$ for any one line is at least $`2^{-m(r+1)-rt(t+1)}`$.

For two lines the coefficient tests on their random data are independent except possibly when, for one of those odd $j$,

```math
 \lambda^j V_j\cap\mu^j V_j\ne0,\qquad
 V_j=\mathrm{span}_{K}(1,\tau,\ldots,\tau^j).
```

Indeed the coefficient vectors of all equations for a line live in the direct sum of the indicated spaces, using separate degree-one copies for the rows. Zero intersection gives the sum of ranks. For fixed $`\lambda`$, the number of exceptional $`\mu`$ including the line itself is at most

```math
 C=\sum_{j\ \mathrm{odd},\ j\lt2t}j\,2^{2r(j+1)} .
```

Each ratio to the power $j$ is the ratio of two nonzero elements of $`V_j`$ and has at most $j$ preimages. The count of successes has mean $`|\Lambda|p`$ and variance at most $`|\Lambda|Cp`$. By the second moment bound, the chance of no such line is at most

```math
 \frac{C}{|\Lambda|p}=2^{-\Omega(n)}
 \qquad (m\le L).
```

Here $`rL=o(n)`$ and $`rt^2=o(n)`$. This argument uses the actual mask coefficients on complete field elements. It would not follow merely from short-list independence of tag readings. Take the union over both answers and all prefix lengths through $L$. One may even union over all right sides there. There is no claim for every matrix and mask.

### Transferring the evaluation

On a successful line, write the second block as the flow variables, their affine extensions and any filler zeros. The source positions are affine in the flow variables. Every public gate has Boolean degree at most $W$ after composition, by the calculation above. Substitute these multilinear polynomials in the given local evaluation, ordering products consistently. Every ordered product through $`\lfloor J/W\rfloor`$ respects the Boolean identities there. The active hash and answer requirements hold on the entire Boolean cube of the flow variables by the line test. The circuit gates, pins and inactive requirements hold identically. Each remaining violation vanishes on the evaluation subspace, since a nonzero such image is an original clause violation times possible padding factors. Order the violation on the right so it acts first. This uses the actual literal extension, including padding, and does not assume commutation on the ambient space.

For large $r$ the new evaluation covers every input triple. Apply [Proposition 3.2](https://arxiv.org/pdf/2612.22450v1#page=4) in characteristic two. At fixed depth $`d\ge1`$, a refutation of size $S$ of either trial would have to satisfy

```math
 \left\lfloor J/W\right\rfloor
 \lt 300\lceil4\ln(4S+4)\rceil^d .
```

This excludes every polynomial size in the public input length. In particular it excludes refuting the infeasible polarity on these forced histories, even after inspecting the entire supplied formula to choose the proof. It does not apply to systems with arbitrary extensions, to unbounded depth or to a reader free to use a completely different calculation.

## Returning to the correlated history law

The rank comparison holds with probability $`1-2^{-\Omega(r)}`$ for the random affine rows and mask, simultaneously over all indicated caps, source pins and signs. With the optional guard, the bound on refutations also holds on this event after adding its exceptional probability, without extra pins. For any satisfiable payload, the forced mass is at least $`3/(32q)`$. At widths above $L$ use only that $`M\le2^{L/2}`$ and that any particular word survives with probability $`2^{-m}`$. Consequently

```math
 \Pr(m\gt L,\ G)\le\frac Mq\sum_{m\gt L}2^{-m}
 \le\frac{2^{-L/2}}q.
```

Dividing by the forced mass also charges any change of measure from having conditioned on forcing. The union of the failures is $`2^{-\Omega(L)}`$ conditionally, including after additionally requiring either one of the forced values.

The actual splitting reader with coin fallback thus has at most $`2^{-\Omega(L)}`$ correlation here. A strategy using just the width, source and the listed rank profiles also has at most this order of correlation. On the comparison event the profiles are deterministic for fixed width and source, and the polarity is fair even given forcing. One can instead disclose the polarity, keeping the independent constant bit of the mask hidden, with the same conclusion. If one also uses the coefficients themselves to decide the bit, the symmetry argument no longer suffices. For instance any known genuine word when the payload is unique gives perfect conditional correlation. Likewise a proof-size bound for refuting wrong answers gives no lower bound on verifying or finding the right one.

## Verification

The [rank replay](../experiments/testing_the_rank_profile_of_a_signed_power_mask.py) uses six-name cells with different leading monomials in their eleven clauses. They have unique word zero and no linear consequence at cap three. This replaces the expander argument only at that cap. Three copies and a single affine row give the cumulative dimensions $`(1,18,154,801)`$. No direction survives even from degree two. For the checked quadratic and cubic projections of legal masks the profiles become $`(1,18,153,783)`$ and $`(1,18,154,800)`$, respectively, the same on a dead prefix and on each correct and incorrect answer. At a full cap a single cell is resolved. The same replay computes leading terms of actual masks at $`16`$ bits and on the first $`16`$ of $`24`$ bits, using the tower, then checks exterior ranks after successive restrictions. A separate sum of three disjoint cubics attains first homology degrees $`3,2,1,0`$ as directions are removed.

The [line replay](../experiments/a_false_arm_on_two_successive_tower_coordinates.py) uses $`16`$ bits and an illustrative contradiction on one free variable. It checks all $`4\,096`$ permitted lines against a reference, finding four rank exceptions for the row and one for the mask, including the reference in both counts. In $`47`$ of $`48`$ sampled coefficient trials all four combinations of the active constant and the requested sign have a line. The other row, coefficient vector $`924`$, is constantly one or nonconstant on each allowed line. The constant-one mask and first-name mask supply further failures. In the first passing example, with $`29\,551`$ Boolean names and $`114\,512`$ active clauses, switching the polarity exchanges the two lines for answers zero and one. The actual signed controls verify the genuine word. On each prescribed false branch setting the sole failed clause is one inherited from the contradictory pair. These small checks validate the embedding and gate interface, with no proof-size inference at that scale.

```sh
python3 -B experiments/testing_the_rank_profile_of_a_signed_power_mask.py
python3 -B experiments/a_false_arm_on_two_successive_tower_coordinates.py
```

The [four Lean declarations](../lean/PublicBitSubspaces.lean) were checked at trust zero with Lean 4.19. The tensor decomposition, field argument, mask law, complexity transfer and probability estimates are mathematical. These arguments do not resolve the public bit problem or either complexity class question.
