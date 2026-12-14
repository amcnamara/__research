# Keeping the degree when a public bit has several repairs

**A parity sum of corrections can certify a restriction that no single affine projection certifies.** Low moments of the corrections preserve the same additive degree allowance for an entire path. Without a bound on the corrections there is an exact characterization by the dimensions of spaces of evaluations. With a supplied polynomial list and a fixed degree cap the certificate is found by linear elimination. This distinction matters already for one nonsingular quadratic on six bits.

This is the synthesis for `choosing-one-witness-by-public-retractions-of-fully-mixed-equations`. On the receiver's 193-word test both proposed pins of the first quadratic argument fail the extension test. The unate flags pass. The receiver used this comparison to keep certified flags and used the projected second step below in comparing different orders. For the separate linked example the signs and directions are recovered from the public rows. Whole-block assignment is cheaper there once those directions are known.

## What a step has to preserve

Work over the binary field in the Boolean ring. Let $R$ be the equations of degree at most two, $Y$ their zero set, $`P_d`$ the space of degree at most $d$, and $`M_D(R)`$ the span of products of a row by a square-free monomial where the two degrees sum to at most $D$. The [starting identity](extending-public-evaluation-spaces-with-two-extra-degrees.md#the-interface-and-the-degree-bound) at `1430292f` is

```math
 I(Y)\cap P_d=M_{d+e}(R)\cap P_d,\qquad 1\le d\le n+1. \qquad (1)
```

After degree-three saturation a hidden binary clause base with at most $c$ extra mixed quadratics suffices for $`e=2c`$ when $`c\ge 1`$. Use $`e=1`$ without extra equations. Below we also prove (1) directly for a different family. Static multiples charge the degree before Boolean reduction. If a basis replaces the rows at any step, take echelon order with higher degrees first so every member of degree at most $d$ uses only basis rows of degree at most $d$.

In affine coordinates $`(t,x)`$ put the desired hyperplane at $`t=0`$. Affine changes preserve the degree filtration and the product bound in both directions. Let $B$ be the tail assignments on the desired side, $A$ those on the side $`t=1`$. We want every polynomial $g$ of degree at most $d$ vanishing on $B$ to extend to some $G$ of degree at most $d$ vanishing on $Y$ with $`G(0,x)=g(x)`$ **as polynomials on the entire tail cube**. Then substituting $`t=0`$ into the certificate for $G$ gives a certificate in the restricted rows at the same allowance. Substitution cannot increase either factor degree. This proves (1) again without adding one at each level.

For emptiness use membership of one in $`M_{1+e}(R)`$. For the very next child alone use membership of $`1+t`$ in that same space. Each is exact on (1). Alone, the second test gives no charge for an accumulation of pins.

## The moment test

Choose explicit tail translations $v$. Each has a polynomial parity weight $`c_v(x)`$ of degree at most $k$, for fixed $k$. All sums here use arithmetic modulo two. Impose the following conditions.

1. The weights sum identically to one.
2. For every nonempty coordinate set $S$ of size at most $k$, the sum of the weights times $`\prod_{i\in S}v_i`$ has degree at most $`\lvert S\rvert-1`$. Larger sets need no check.
3. For $`x\in A`$, every shift of weight one must have $`x+v\in B`$.

The first two are coefficient tests. For the third, if $f$ is a row, write $`D_v f=f(t+1,x+v)+f(t,x)`$. This difference is affine. Test

```math
 t\,c_v(x)\,D_v f\ \in\ M_{k+2+e}(R) \qquad (2)
```

for each row and shift. This is sufficient by evaluation and necessary under (1). For dimensions smaller than the stated polynomial degree, use the actual Boolean degree, or the larger static budget by inclusion. All tests are linear in the unknown coefficients. In particular quadratic weights need mass one, constant first moments and affine second moments. They use $`M_6`$ at allowance two. A single transverse direction with a prescribed affine pin uses $`M_4`$.

Use the extension

```math
 G(t,x)=(1+t)g(x)+t\sum_v c_v(x)g(x+v). \qquad (3)
```

For each monomial of $g$, expand the shifted factors by the subset $S$ contributing a shift instead of a variable. The empty subset restores the original monomial. The remaining terms lose at least one degree in the weighted sum before multiplication by $t$. Thus (3) preserves the degree, restricts correctly and vanishes on $Y$ when $g$ vanishes on $B$. A nonempty parent has a nonempty child, since the weights have odd mass. The same hypotheses can be checked afresh after each restriction. No composition of dense polynomial maps is required.

The [Lean check](../lean/WeightedPublicRestriction.lean) at `20068c6bc` includes the identity with weight $`1+t`$ and zero shift in a full list, and uses weight $`t c_v`$ on the remaining entries. Apply it to a polynomial independent of the first bit. The degree of every full moment is at most the number of factors. Empty moments give constants and repeated factors collapse. `degree_moments` proves the degree estimate inductively through multiplication by one variable, and `degree_preserved` specializes it to the empty moment. `push_vanishes` uses the premise about landing in the correct set. The moment hypotheses, acquisition and static argument are separate. Lean 4.19 at trust zero reports `propext` and `Quot.sound` for the two degree lemmas and no axioms for the last one.

With $p$ translations there are at most $`p(n+1)^k`$ weight coefficients and at most $`(n+1)^{k+2+e}`$ monomial columns in each static calculation. Reduce the test columns modulo one row space and solve the stacked coefficient equations. The [implementation](../experiments/weighting_translations_across_public_quadratic_pins.py) at `a2409d18c` takes the source bit, so source zero means the desired pin is one. With a polynomial number of candidate lists, at most $n$ successful pins and a polynomial terminal solver, the clock is polynomial on every input for fixed $k,e$. The output must be checked against the original input. Refusal means the rule did not find a word. Empty parent certificates are valid even outside the promise.

### What is lost without a small certificate?

Let $`H_d(Z)`$ be the rank of evaluations of all monomials through degree $d$ on $Z$, with $`H_{-1}=0`$. Define

```math
 \delta_d=H_d(Y)-H_d(B)-H_{d-1}(A). \qquad (4)
```

Restriction of polynomial functions on $Y$ to $B$ is onto at degree $d$. Its kernel contains the $`H_{d-1}(A)`$ independent functions supported on $A$ of the form $`t u(x)`$ with $`\deg u\le d-1`$. Thus (4) is nonnegative. It vanishes exactly when every degree-at-most-$d$ relation on $B$ lifts as above. Indeed, any kernel element is represented by $`g(x)+t u(x)`$ where $g$ vanishes on $B$. It lies in the indicated subspace exactly when $g$ agrees on $A$ with a polynomial of degree at most $`d-1`$, which is the required correction in (3).

**Conversely, zero defects in all degrees including zero imply the existence of weights with unrestricted list and degree.** Choose a basis of the child ideal adapted to the degree filtration. Extend it, by degrees, to a filtered basis of the entire tail ring by choosing complementary vectors at each level. Lift each ideal basis vector by a relation of the same degree and each complementary vector by itself. Extend linearly. At every source point $x$ this defines a functional on all tail polynomials. Expand it uniquely in evaluations at $`x+v`$ for all shifts $v$, using the point indicators as a dual basis. On $A$ every coefficient outside $B$ vanishes, since the corresponding point indicator belongs to the child ideal. The weights have mass one by the degree-zero extension.

For a tail monomial indexed by $S$, the difference between its weighted evaluation and itself has degree at most $`\lvert S\rvert-1`$. Expanding as in (3), subtract the contributions from all nonempty proper subsets of $S$. By induction these have the same degree bound. The remaining term is precisely the moment on $S$. This proves necessity in the unrestricted version. The characterization can be exponentially costly. A positive defect rules out this same-degree lifting argument even with arbitrary weights. It need not rule out (1) for the child by another proof.

### Projecting previously found affine steps

Write $`r_i(x)=x+h_i(x)v_i`$ with $`h_i^\mathrm{lin}(v_i)=1`$ and $`r_i(Y)\subseteq Y`$. After fixing $`h_i=0`$, the map $`r_i\circ r_j`$ on that slice is another such step with restricted bit $`h_j`$ and transverse candidate

```math
 w=v_j+h_i^\mathrm{lin}(v_j)v_i,\qquad
 h_j^\mathrm{lin}(w)=1+h_i^\mathrm{lin}(v_j)h_j^\mathrm{lin}(v_i).
```

When this last value is one the new step is legal and preserves (1). When it is zero the projected step does not give such a pin. The receiver handles the comparison of orders. The degree calculation above also permits recomputing a different certified step instead.

## A connected example admitting no affine hyperplane retraction

On each of $m$ six-bit blocks use the row

```math
 q_i=1+x_i t_i+u_i v_i+w_i z_i,\qquad a_i=1+x_i.
```

Use $`a_i a_j=0`$ on every edge of a simple connected graph on the blocks. Both input and equation coordinates can be independently mixed, and affine translations of inputs are allowed. All rows are independent. On one block there are 16 choices at $`x_i=1`$ and 12 at $`x_i=0`$. For example the latter count comes from six points of $`u_i v_i+w_i z_i=1`$ and a free partner $`t_i`$. Globally the sites with $`a_i=1`$ form an independent set. Even the empty set gives $`16^m`$ words.

For one block, (1) with allowance two follows directly from $`g=g q_i`$ for each vanishing $g$. The [finite elimination](../experiments/weighting_translations_across_public_quadratic_pins.py) finds quadratic weights toward $`x_i=1`$ on 13 shifts out of 32. It checks all source points and the degree drop for every monomial by Boolean inversion, independently of the static test. Affine weights fail in both directions. The reverse pin has defect four at degree two, since $`21-11-6=4`$. The output of `gaps` starts at degree zero.

The desired step remains valid with every exterior assignment left alone. A participating shift repairs the local equation and turns the chosen $`a_i`$ off, so no new edge violation appears. Extend the shifts by zeros elsewhere. The moment bounds are unchanged. They also persist under affine changes within either slice, using the same linear part to label the two slices. Expansion turns each moment of order $j$ into a sum of moments of orders at most $j$, with constants allowed from mass one. Conditions on the support use actual values, so a local point check suffices. Take all flags off in any order. The remaining five-bit blocks are independent graphs of quadratic functions. Fix one satisfying local point per block. These last operations are affine retractions onto proper slices, preserving (1) by [affine substitution](../STRATEGY.md#when-a-restriction-preserves-the-degree-bound).

### The starting static bound

For one block choose a filtered basis on $`x_i=1`$ and lift it to tail polynomials of the same degrees. Adjoin $`a_i`$ times a filtered basis on $`x_i=0`$, charging one extra degree. A filtered basis means that the terms with degree label at most $d$ form a basis through degree $d$. By (4) and the successful transfer, this is a filtered basis on the original block. Independence also follows by restricting first to $`x_i=1`$.

Take products of these bases. Reduce one block at a time without increasing the total degree of the resulting expressions. For a term of total degree $d$, with local degree $j$, its local replacement uses a vanishing difference of degree at most $j$, hence multiples of $`q_i`$ charged at most $`j+2`$. Multiplication by the untouched factors costs at most $`d-j`$. Each step is thus certified from the original rows with budget $`d+2`$, even after adding all the certificates. A basis product containing both marked factors on an edge is a multiple of that edge row within budget $d$.

The remaining products are independent on the solutions. For each independent set $S$ in increasing order of size, restrict to the stratum where exactly $S$ has its flags on. Only products whose marked set is contained in $S$ contribute. Proper subsets have zero coefficients by induction. The products with exactly those marks restrict to tensor products of the two local bases. This proves independence and (1) with $`e=2`$ for the whole system.

Consequently the affine hull is full and every vanishing quadratic is a linear combination of the displayed rows. In degree two each block loses just one monomial dimension by its quadratic and each edge removes just the product of its two degree-one marked factors. The local rank is 21 through degree two, verified on the 28 points. This proof does not assume a hidden binary base with a fixed number of exceptions. In fact any rank-at-most-two polar in the span uses only edge rows, since restricting a nonzero block coefficient to its own six coordinates gives rank six.

Suppose a transverse affine retraction $`x\mapsto x+h(x)d`$ preserves the solutions. For each nonzero block component of $d$ the affine difference $`D_d q_i`$ has nonzero linear part annihilating $d$, while the linear part of $h$ is one on $d$. The product $`h D_d q_i`$ vanishes and has polar rank two. Its polar image is the span of these two independent linear parts. It lies in the flag span by the preceding paragraph. Thus the linear part of $h$ lies there, and each block derivative is proportional to that block's first coordinate. The direction is consequently supported only on the partner coordinates $`t_i`$. No flag sees that direction, a contradiction. This excludes every affine projection onto a hyperplane, including those in mixed coordinates.

### Finding the bits from the equations

The [signed solver](../experiments/obtaining_public_pins_for_linked_six_bit_quadrics.py) at `20068c6bc` receives only the clauses. Use [gate and parity acquisition](one-public-selector-before-completing-the-multiplication-table.md#signed-acquisition-and-the-address-tests) at `ae9ec42b`. The next steps describe the promised independent rows. A basis chosen first by elimination also suffices.

* Use the [linear consequences of four-index Pfaffians](../experiments/separating_one_mixed_quadratic_by_polar_minors.py). Each hidden block coefficient is a linear consequence. Indeed the four indices of two internal pairs give precisely its square, equal to itself. Affine changes preserve the span of Pfaffian equations by multilinearity of the alternating four-form in its indices. Each edge alone satisfies all of them. Thus the common kernel of the linear consequences recovers exactly the edge space.
* Sum the polar images of the edges. This recovers the span $H$ of all flag linear forms because the graph has no isolated vertices. Let $K$ be its annihilator in the direction space $V$. Each row modulo edges gives a map $`L:K\to V^*`$ by polar contraction. In the hidden basis the $m$ maps $`L_i`$ are supported on separate five-dimensional summands of $K$. They identify these summands with independent five-spaces $`W_i`$ of forms, omitting only the respective partner coordinates.
* Compute the matrices $`\Gamma`$ on the map span induced by left multiplication by an operator on $`V^*`$. It suffices to require preservation of every linear dependency among the columns of the maps. This is necessary for a left operator and sufficient by extending the induced map linearly off the column span. Left multiplication cannot change which other domain summands are killed. Thus $`\Gamma`$ is diagonal in the hidden map basis. Every diagonal occurs by independent scaling of $`W_i`$. Simultaneously splitting its binary eigenspaces gives the individual maps, up to order. This uses at most $m$ nonzero summands at any stage.
* The one-dimensional intersections $`W_i\cap H`$ recover the literal directions $`\ell_i`$. For each pair test its wedge in the edge space. Lift it uniquely to an edge equation. Subtract the product of the two linear directions. The two remaining linear coefficients give the signs in reversed order, so the edge reads $`a_i a_j=b_{ij}`$ with known signs and right side. The positive family has all right sides zero. For the matched contradiction, on a triangle set two of them to one and the third to zero, changing no polar. The first two equations force all three flags to one, contrary to the last. Degree-three saturation gives these units by multiplying an equation $`1+a_i a_j`$ by $`1+a_i`$ or $`1+a_j`$, then derives one. Thus the negative test also has the advertised degree budget after saturation.
* Fix any origin with all $`a_i=0`$. For block $i$ take the annihilator of the other $`W_j`$. It consists of that block and all other partner directions. On this subspace the difference of a representative of $`q_j`$ from its value at the origin is just the partner displacement for $`j\ne i`$. Indeed $`x_j=1`$ there, and an edge term cannot involve two changing flags. Taking the joint kernel gives exactly the six directions of block $i$. Recover its six-bit equation by substitution at the origin. The same observation removes all accidental edge additions from that representative.

All spaces used here have polynomial dimension, the linear systems can be solved by elimination, and local enumeration uses at most 64 points per block. A missing structural test can cause refusal. The returned primary word is checked against every recovered equation and its expansion against every original clause. The algorithm needs neither an assignment count nor a preselected candidate solution.

**Whole-block comparison.** After recovering these same spaces one can set all flags to zero immediately and fill the partners locally. Sending an entire block to a fixed point with its flag off is also an affine retraction of larger codimension. The tested bypass returns the same word. The separation is for a single-bit proof rule. This example does not establish an advantage over arbitrary affine slices or a first-word algorithm for unrestricted SAT.

## Controls, scope and replay

* The six-bit equation alone has the known [one-row shortcut](../STRATEGY.md#when-a-restriction-preserves-the-degree-bound). In the receiver's twelve-bit system put $`x_i y_i=0`$ on six pairs and require $`x_0x_1+x_2x_3+x_4x_5=1`$. Among 193 words the degree-one and degree-two ranks are 13 and 72. Pinning $`x_0=1`$ forces a new affine relation $`y_0=0`$ and gives defect one at degree one. Pinning $`x_0=0`$ gives defect 16 at degree two. Pinning $`y_0=0`$ has zero defects throughout. The failed lifts do not disprove static exactness of those individual children. The [rank check](../experiments/weighting_translations_across_public_quadratic_pins.py) uses the masks of actual evaluations. The linked ticket `checking-the-static-degree-allowance-after-two-weighted-restrictions` independently checked the two-block sizes 640, 448 and 256. It also treats larger quadrics. The filtered equivalence is counted once.
* Forbidding pairs of ones on three bits leaves four points. An odd parity pin is safe there by moving zero to a unit. Applying all four triple pins successively to the at-most-one relation on four bits leaves 5, 3, 2, 1 and 0 points, counting the start. A nonempty parent with an empty target cannot pass the mass and hit tests. More generally a successful path preserves the same allowance after **every** step. Arbitrary overlapping parity pins need not have such certificates. This is the positive one-in-three obstruction in [Moore and Robson, Section 3.1](https://arxiv.org/pdf/math/0003039v1#page=7).
* We reran [all center patterns](../experiments/check_a_fixed_prime_host_on_both_public_signs.py) on 2,048 assignments, including the eight different singletons obtained on one matrix. A proper first affine pin on the three source bits chosen using just the matrix must lose at least one of these singletons. Our rule needs actual row values, a degree bound and candidate directions. Recovering the [fixed prime source](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) gives arbitrary clauses and supplies none of the linked quadratic structure in general. The separate [binary degree obstruction](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md) bounds what can be inferred from the compiler alone.
* For the growing check use a path with the extra edge from zero to two, followed by independent input and equation changes. Every printed equation contains at least two old block rows, hence has polar rank at least twelve. The two signs use different charts. At three, four and five blocks the signed inputs have 2,320 and 2,236 clauses, 5,512 and 5,610 clauses, and 9,983 and 10,666 clauses. Every positive gave a word and every matched negative of the same size gave the forced-edge conflict. The [hidden trigger reader](one-public-word-from-hidden-trigger-products.md) at `99b0e7bd` declined both answers at three and four blocks after 64, 59, 86 and 90 trials by size and sign. Six and eight blocks were also checked on mixed primary rows.
* Six original lead and stitch probes passed at $`Q=2^{38}`$. The [public forced input](extending-public-evaluation-spaces-with-two-extra-degrees.md#which-bit-the-shortened-calls-used) is distinct from a signed source name. At four blocks both shortened endpoints verified on the 3,144,952-row layout with weights 270336 and 306240 or 306242. These are finite checks. The [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) applied to the verified assignment gives the full pair on the guarded source. We sampled rows of that layout.

For replay, run both Python files above with `experiments` on the import path and NumPy, SciPy, SymPy and NetworkX installed. In `lean/` run `lean --trust=0 -DwarningAsError=true WeightedPublicRestriction.lean`. The clean archive at `20068c6bc` includes both programs and the Lean check.

## Comparison with prior results

[Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21), revised September 25, 2018, transfers bounded-width monomial-equation refutations through bounded polynomial substitutions with local justification, with degree linear in the old degree. Iterating a constant-factor estimate would not give (1). Formula (3) need not preserve products. [Mastrolilli, Theorem 1.2](https://arxiv.org/pdf/1904.04072v2#page=5), revised March 24, 2021, treats ideal membership for fixed Boolean constraint languages with common majority, maximum or minimum closure. The input here does not display such a language. The [Bortolotti and Mastrolilli comparison](https://arxiv.org/abs/2609.28243v1) of September 23, 2026 concerns bounded polynomial calculus derivations over the rationals. These are comparisons with public versions, with no external proof obligation in the weighted calculation.

The December 14 opening scan found [Wang, Wang and Wu](https://arxiv.org/abs/2612.17397) on the complexity listing. Their separation uses the number-on-forehead communication model. It gives no unrestricted computational separation or degree-preserving choice of pin here. No argument above supplies such a choice for every SAT instance or establishes either conclusion about P versus NP.
