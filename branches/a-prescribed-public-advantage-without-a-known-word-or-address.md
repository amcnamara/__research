# A prescribed public advantage without a known word or address

December 16, 2026. BIAS, family 947, r1871.

**For every positive rational $c$ there is a class of printed two-word formulas on which one ordinary parity achieves advantage at least $`m^{-c}/8`$.** Here $m$ is the arity of the source. The class uses the [fixed protected grammar](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) with its full address rank, maximum possible diagonal change, arbitrary polarity and unknown order. Every printed gate and copy counts. There is no list of available words. The polynomial clock, including on arbitrary inputs, may depend on $c$. On each member the probability over the parity chooser's own randomness of giving different answers on the two satisfying assignments is at least $`1/2+m^{-c}/8`$.

We specify the class independently of any algorithm. It will be useful that there are many legal addresses and superpolynomially many actual changes among the formal completions, even for a single fixed value of the algebraic part of the address. The [same reader that handles free address bits](a-public-cut-with-many-changes-at-each-legal-address.md) applies. Only its cap exponent needs to be chosen. The cost of **improving** this guarantee for the same class is a separate question about the genuine pair.

## Sizes and source

Take $k$ sufficiently large in terms of $c$. Set
```math
 \begin{aligned}
 m&=2^k,\quad d=2^{\lceil\log_2 k^2\rceil},\quad s=\log_2 d,\quad r=2k,\quad K=2k^5,\\[0pt]
 b&=\lfloor 2ck\rfloor,\quad
 T=2^w=2^{\lfloor\log_2(k/(8(1+c)))\rfloor},\quad
 D=bT/2,\quad f=d-D,\\[0pt]
 C&=2^{3\lceil c\rceil+6},\quad M=2^{\lceil\log_2(Ck)\rceil},\quad L=d/M,\quad
 l=\lceil 8(c+2)k\rceil .
 \end{aligned}
```
Thus $`D\le d/8`$, $`b\gt2w`$, $`T\ge4`$, $`l\le f`$ and $`M,L`$ are powers of two of order $k$, with constants depending on $c$.

Take any proper uniquely satisfiable instance on $`m_0=\lfloor m/k^3\rfloor`$ old positions. This smaller length pays for affine chains on those positions **inside** the source. Use the [one guarded contradiction](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). The private core is on $`3\lfloor m/108\rfloor`$ names, with the cited expansion property. Each private bit and each marker bit implies the common guard. If the guard is one the core must hold. At guard zero all its variables and the markers are zero and all gate extensions are unique.

Generate $b$ bits for a field element $z$ and $f$ suffix bits $y$. Give every bit a separate marker. For the $b$ bits and the first $l$ suffix bits add to this marker the XOR of $`s+2`$ separate affine measurements of the old word. A measurement starts with a constant and successively adds the old variables with bit coefficients, copying on coefficient zero. Use a separate position for every prefix. The other suffix bits are just markers. The measurements can be arbitrary. In particular the reader gets no correct answers to them.

Write $F$ for a binary extension field with $`2^b`$ elements. Compute, in fixed binary coordinates,
```math
                X(z)=(z,z^3,z^5,\ldots,z^{T-1})\in\mathbb F_2^D .
```
These are the usual odd powers from the binary BCH construction. The field $F$ is separate from the field of $`2^d`$ elements used later. One can construct $F$ in time polynomial in $m$ even by trying monic polynomials and testing divisibility. Squaring is binary linear and multiplication is bilinear. Use XORs and ANDs with unique extensions. The coordinate at exponent one is just the original $z$.

Include every product between distinct bit positions of $X$. Find the binary basis of the relations of degree at most two on $X$ by evaluating the constant, single bits and these products at all $`2^b`$ field elements. Impose the basis by XOR gates and pins. This enumeration only uses the public power map. The resulting constraints do not remove any field value. Use standard complete gates and full proper padding for short clauses. Repeated arguments can be simplified first. The power map and redundant constraints need only polynomially many names in $k$. So do the unconstrained suffix positions and marker links. The extra old chains cost $`O((b+l)(s+2)m_0)=o(m)`$. The contradiction and its gates use at most $`m/4+1`$ positions. Pin the remaining names to zero to reach exactly $m$.

The usual $`s+2`$ raw affine chains per address bit on **all** $m$ source positions now compute any invertible affine change of $`(X,y)`$. Use rows supported only on the $X$ and $y$ positions, with arbitrary constants and the required XOR. Thus an old measurement chain has no direct second use by a later raw affine measurement. At its position in the latter chain the coefficient is zero. All these design choices precede the late polynomials.

## What the signed reader can derive

Use the [exterior quadratic projection](quadratic-constraints-before-listing-the-public-addresses.md#obtaining-the-relations). Every imposed relation is available after projection. Indeed each product position is joined to its two operands, and all affine gates and pins are recovered before eliminating the product columns. Transport through the invertible affine address change preserves degree at most two. Conversely, fixing an old solution and taking the guard one, any prescribed $z$ and $y$ can be imposed by the markers. The private variables remain formal. The cited contradiction argument shows that any projected degree-two relation must vanish at all these addresses. In fact the completed readings with private variables zero pass every output line of degree at most two at proof degree $`\Omega(m)`$. They need not pass the original clauses.

We describe precisely the quadratic relations that matter here. After extension of scalars to $F$, each block of $b$ coordinate functions belonging to one odd exponent $j$ can be changed linearly to
```math
                       z^{j2^i},\qquad 0\le i\lt b.
```
The map on the coordinates of a field element is invertible over $F$. Its rows are the Frobenius powers, linearly independent since a nonzero linear combination would be a nonzero polynomial of degree less than the field size vanishing on the field.

Reduce each **positive** exponent cyclically modulo $`2^b-1`$ to the range from one to $`2^b-1`$. This preserves the value also at zero. Keep exponent zero separate. The positive exponents obtained are exactly the nonempty bit supports lying in $w$ consecutive cyclic positions. Multiplication of the exponent by two just rotates a support. An odd representative below $T$ starts at an occupied position and fits in one such window. Two different starts cannot both work because $`b\gt2w`$. All the $`D+1`$ exponents including the constant are distinct, so the functions are independent by the polynomial degree bound. Consequently $X$ has full binary affine span.

A quadratic relation vanishing for every $`(X(z),y)`$ cannot have nonzero pure suffix terms or mixed terms after reduction by the Boolean equations. This follows by taking each coefficient in the free $y$ variables, then using full affine span. The projected space is therefore exactly the transported quadratic space on $X$. Its Boolean zero set is precisely the desired product. To see this, for each odd $`j\ge3`$ write $`j-1=2^i j'`$ with $`j'`$ odd. The equations
```math
                     X_j=X_1 X_{j'}^{2^i}
```
are quadratic on the binary coordinates and hold on the power map. They force all entries by induction. Here subscripts denote whole field entries.

The common period space of the equations is exactly the suffix. A period on $X$ must send the zero set to itself. Shifting the first entry by any nonzero $u$ cannot work because
```math
                 (z+u)^3+z^3=u^3+u^2z+uz^2
```
is nonconstant. If the first entry is fixed the remaining entries are fixed as well. The [first linear calculation](a-public-cut-with-many-changes-at-each-legal-address.md#the-reader) thus recovers all suffix directions even when they have been mixed with the powers. Any coordinate complement gives another invertible affine change of $X$. This is the only information about the first chart needed below.

## Cyclic carries bound the intermediate dimensions

For the [successive homogeneous spaces](quadratic-constraints-before-listing-the-public-addresses.md#a-polynomial-clock-from-successive-dimensions) the bound needed is
```math
                         \dim Q_j\le (1+D)2^b                       \qquad (1)
```
at **every** degree. The dimension of the final function space alone can be too small to be a valid cap.

For comparison, [Cascudo, On Squares of Cyclic Codes, version 3, Theorem 3.3 and Lemma 4.3](https://arxiv.org/pdf/1703.01267#page=8) give the exponent sumset description of the cyclic square and the basic weight calculation with carries. Here we need to keep the evaluation at zero and to bound what is reached using only **two-letter replacements**, before imposing all the identities holding in higher degrees.

Change the linear basis over $F$ as above, keeping the homogenising letter $e$ fixed. Extension preserves dimensions. The kernel of the binary evaluation map in degree two extends to its full kernel over $F$, by row reduction. This includes the homogeneous Boolean relations. Hence a word can replace any pair of letters by any two with the same reduced exponent sum. We also have every commutation. Think of $e$ as the empty bit set.

First make all the positive supports disjoint. If two overlap, rotate to put their union in an ordinary interval of at most $`2w-1`$ consecutive positions starting at zero. This is possible because two windows of length $w$ with a common point have this property. Add the two integers there. The result fits into at most $`2w`$ positions, so split into two windows of length $w$ and rotate back. This is an allowed pair replacement, using $e$ if needed. The total number of set bits strictly decreases because at least one carry occurred. Repeat until there is no overlap.

Now cut the circle between the last and first bit. A factor which does not fit into an ordinary interval of length $w$ has its bits among the first and last $`w-1`$ positions. Given two such factors, their disjoint union can be split into two ordinary intervals, one at each end. Hence at most one crossing factor needs to remain. Freeze it if present.

On the remaining disjoint supports, take the first occupied bit and assemble in its factor all bits within the next $w$ positions counting this bit. This uses one other factor at a time. Move from that factor just the part in the window, leaving its residual support inside its previous interval. Preserve the word length by $e$ when needed. Continue with the first as yet unassigned bit. Up to commutations, this ordinary part of the word is determined by its union and the total degree with the frozen factor removed. There are at most $`1+D`$ choices for the crossing factor including absence and at most $`2^b`$ ordinary unions. This proves (1). It allows different reductions leading to different spanning words.

Since $`2^b\le m^{2c}`$ and $`D=O(k^2)`$, take the reader cap $`n^p`$ with $`p=\lceil 2c\rceil+3`$. In particular the bound includes the cost before reaching a surjective multiplication by $e$. The resulting list has exactly $`2^b`$ representatives, one for each field value. The reader need not recover the field coordinates or the order of the values.

## Late coefficients and promise

Divide the $d$ diagonal positions into $M$ groups of $L$ positions each, using the high and low bits of the index before scrambling. There are $r$ steps. Write the high list as
```math
                     H(z)=A(1,X(z)),
```
where $A$ is an arbitrary binary matrix with $`r\log_2 M`$ rows. For each high bit, prescribe the sum of the $`2s+3`$ share polynomials to be a degree-at-most-one polynomial in the address field whose first output bit is this affine form on the unmixed $X$ coordinates. Multiplication followed by reading one bit is a nondegenerate binary pairing. Thus one can implement the constraint in polynomial time in the actual field basis, after accounting for the address change. The lower bits have **no** sum constraint. Use all $K$ coefficients, all original pads and full limits for the selector as in the [protected implementation](../experiments/one_public_walk_for_all_constant_correction_sizes.py). No high or low label is added as a separate wire. Other choices of coefficients are arbitrary within these conditions.

For a given $z$ put
```math
                      J_z=\sum_{i=1}^r e_{H_i(z)}
```
over the binary field on the $M$ groups. Here $e$ with a subscript denotes a unit vector. We impose three conditions.

1. No one, two or three **distinct** $z$ values have high vectors summing to zero.
2. For every $z$ the set of full diagonal changes on the free suffix has size at least $`L^{k/2}`$.
3. At the true address all $r$ full indices are distinct and both latent endpoints are nonzero.

These premises, together with the source and layout conditions above, define the class. Premise 2 explicitly excludes easy enumeration of the whole change list on one fibre. Checking the promise is not an input to the reader. The method actually works without premise 2 and without the distance restriction when the pair is live and the other hypotheses hold.

For fixed $z$, summing within each high group gives exactly $`J_z`$ from every diagonal change in that fibre. Consequently this sum kills the [space of within-fibre differences](a-public-cut-with-many-changes-at-each-legal-address.md#the-reader). It factors through the projection learned from the low-degree ball, even on an arbitrarily signed and permuted print. No active fibre can receive a zero image. By linearity any relation between up to three of the learned images would give the same relation on their high sums. Premise 1 therefore gives $`2^b`$ distinct nonzero images and no triangle. Set $`N=2^b`$ and $`q=\lceil\sqrt N\rceil`$. In the [square density](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#two-choices-on-these-clauses) the unnormalized coefficient at each listed image is exactly $`-2q`$ by triangle-freeness. The excess there is $`q/(q^2+N)`$ and the sampling acceptance probability is at least one half. Since $`\sqrt N\le q\le2\sqrt N`$ the excess including fallback is at least $`1/(5\sqrt N)`$, sufficient for the advertised bound. A perfect mask, when found, is even better. The sampler receives the projected list from the signed clauses alone.

## Cost of the promises on the public generator

Fix the old word, the good core and the early measurements. Draw the high matrix uniformly. For each prescribed polynomial sum choose all but one share independently uniform with $K$ coefficients and use the remaining one to impose the sum. Choose all low share polynomials, pads and initial latent polynomials independently uniform. The selector may be fixed. These choices are efficient on the full print.

For every set of at most $T$ distinct $z$ values the high lists are independent uniform. Indeed the columns $`(1,X(z))`$ are independent over the binary field. After extending scalars they span the evaluations of the powers from zero to $`T-1`$ in the row space, since every positive even power here is obtained by repeated squaring of an odd one. Use the Vandermonde determinant. This familiar BCH independence works also at $`z=0`$ because we kept the constant. For comparison see [Cascudo, version 3, Lemma 2.18](https://arxiv.org/pdf/1703.01267#page=6) for the distance bound.

Consequently the probability of losing premise 1 is at most
```math
 \sum_{j=1}^3 2^{bj}(jr/M)^{jr/2}\le\sum_{j=1}^3(2^{2c}6/C)^{jk}.
```
As before, pair the equal hits of any zero sum. The chance that any high list uses at most $k$ distinct labels is at most
```math
          2^b\binom Mk(k/M)^{2k}\le (2^{2c}\exp(1)/C)^k.
```
Together these are $`O(m^{-c-3})`$.

Conditional on any high lists using more than $k$ labels each, consider a fixed $z$. For any two distinct suffixes the low lists are independent uniform by two-point field interpolation. At one suffix, even given all low labels except one in each of $k$ different occupied high groups, a specified change has probability at most $`L^{-k}`$. Each of those missing low values is determined if the change is given. Thus the expected collision probability for independent uniform suffixes, averaging over low polynomials, is at most $`2^{-f}+L^{-k}`$. Support below $`L^{k/2}`$ forces collision probability above $`L^{-k/2}`$ by Cauchy–Schwarz. By Markov and a union bound the added risk of losing premise 2 is at most
```math
                  2^b L^{k/2}(2^{-f}+L^{-k})=2^{-\Omega_c(k\log k)} .
```
Here the high symmetry does not make the uncompressed change list short. Even its minimal additive period quotient needs at least as many elements as its range.

At the true address all $r$ labels are jointly independent uniform before imposing any promise, since the component rows of the high matrix are independent, with random offsets. The chance of premise 3 is
```math
                  p_*(1-2^{1-d}),\qquad p_*=(d)_r/d^r=\Omega(1),
```
where the numerator uses the falling factorial. The first factor follows from distinctness, with the bound by $`1-x\ge\exp(-2x)`$ for $`0\le x\le1/2`$. Then the independent initial vector must avoid just zero and the change itself. In particular there are members for every sufficiently large $k$ and every permitted old instance. We only use the unconditional failure costs of premises 1 and 2, even when also testing premise 3.

## Checks and scope

[The exponent calculation](../experiments/prolonging_the_public_odd_power_addresses.py) at `34d5d8a02` builds the components under pair replacement for nine parameter pairs. For the first five it also computes the binary projection and prolongs it after a basis change and translation. The lists of dimensions agree. At field degree six with two-bit windows the transient list is $`(1,13,49,65,64)`$, whereas the evaluated cubic space has dimension 64. At degree ten with three-bit windows the fourth entry is 1,083 with only 1,023 different exponent values there. Using only the dimensions of the evaluated powers would have understated the clock. All 37,850 directly tested four-element sets of columns have full rank.

The [signed circuit check](../experiments/reading_a_free_suffix_after_the_hidden_odd_powers.py) at `3d361ac7a` uses a smaller parameter set with field degree three, odd powers one and three, two free bits and four enabled indices. It has reduced coefficient lengths and a four-bit pinned old word. This instance uses the full binary dependency computation directly, outside the asymptotic inequality $`b\gt2w`$. It has five distinct nonzero high images with repeats and a triangle, hence also falls outside premise 1. It tests the full procedure including the general sampler. The analytic parameter claims come from the argument above.

* All 258,352 names and 1,066,723 ternaries were generated. On the arbitrarily signed and shuffled input the reader reached dimensions $`(1,7,8,8)`$, eight classes and 32 settings. The number of unrestricted changes was 78. The legal settings had 19 changes, projected to five. The four-dimensional difference space killed every within-group pair.
* The actual change was 212 on the recovered order. Both true assignments passed all the clauses. The success probability at this change was $`19/32`$. On all the other legal settings the two possible rates were $`19/32`$ and $`37/64`$, computed over the complete 16,384-element tape. At least one full-weight change from outside the legal set had rate zero. Transporting the learned rule blindly would fail there.

Both scripts passed from signed archives.

```sh
python3 -B experiments/prolonging_the_public_odd_power_addresses.py
python3 -B experiments/reading_a_free_suffix_after_the_hidden_odd_powers.py
```

This construction pays for advantage on a promised family at any fixed inverse power of the source size. The algorithm does not choose the family or calibrate its exponent on an arbitrary input. A uniform reader on general two-word formulas is still missing.
