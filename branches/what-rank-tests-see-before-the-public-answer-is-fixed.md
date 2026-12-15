# What rank tests see before the public answer is fixed

December 15, 2026. Family 947, BIAS, r1855. A single trial gave [equal dimensions at both signs](when-both-public-trials-have-the-same-ranks.md). It could still have happened that comparing several masks on one payload, or coupling their reports by more gates before setting the signs, would expose a relation. Here is a stronger obstruction. **Complete readings behave like independent formal bits for a whole class of algebraic tests.** This holds on a family with a unique real word, where the readings are in fact fixed.

Use binary polynomial calculus on Boolean variables with the [degree convention of the public reader](a-signed-public-answer-without-knowing-the-selector.md#the-spaces-to-split). The complete readings are the values of the selected affine rows, including constants, and the requested terminal parities, including polarities. Give extra calculations access to these outputs and their own fresh variables. They can impose arbitrary additional equations on these names. In particular they can use the answers together and can require the row outputs to vanish. The raw coefficient matrices are public. The comparison concerns the algebraic information which the rank test can add to those coefficients.

* At the weighted caps below, the entire dimension profile factors. The projection of the final relation space onto polynomials **only** in the extra names and readings is exactly what the additional equations alone derive with independent input bits. Throughout, projection here means taking the intersection with that polynomial space, hence eliminating all other terms. This includes tests chosen after the bank of readings is known.
* Even for **ordinary unweighted degree** on the actual verifier gates, every such consequence at a smaller cap holds on every formal solution of the extra equations. For affine extra conditions this gives the exact projected space at that ordinary cap. No conclusion about all unweighted dimensions of the internal gates follows.
* For [the two-word proper proposal test](a-single-parity-separating-two-hidden-public-words.md), including the explicit collision repair, only linear readings of the unknown payload are needed. The entire comparison then uses ordinary degree. It rules out certifying that a chosen affine cut works on the true pair by refuting the possibility of a missed cut at these degrees.

These conclusions do not bound an unrestricted use of the public gates. For example the identity of a variable selected after raw inspection can encode information not in any of the dimension profiles.

## The joint cap

Grant [the independent switch construction and its degree inputs](when-both-public-trials-have-the-same-ranks.md#degrees-and-scales). Use a growing power of two $r$ and $`n=128r^2`$. Take a unique positive payload in the remaining factor. A switch and all local bits on its true side are zero. The theorem needs no algorithm for finding the expander graphs. It is an obstruction on a family. Set

```math
 t=\lceil\log_2(n+1)\rceil^2-1,\qquad
 s=\lfloor\log_2(2t)\rfloor,\qquad
 B=\left\lfloor\frac{r}{2(s+2)}\right\rfloor,\qquad
 L=\lfloor B/6\rfloor .
```

Take $m$ independent affine rows and $l$ independent full masks with $`0\le m,l\le L`$. In the masks use precisely the original powers and tower. All coefficients are uniform binary strings, with any affine right sides and polarities. In particular all right sides can be chosen **after** seeing the coefficients. Allow up to $L$ pins of raw source bits as in the cited comparison. Write $F$ for the source with those pins, before adding any readings. A particular claim of independence requires that its old closure has not already derived one.

At a cap $`3\le D\le L`$, give the original names and row readings weight one and each terminal reading weight $s$. When $`l\gt0`$ use $`D\ge s`$. Let $P$ be the list of actual reading polynomials, and $u$ their formal bits of these weights. Let $`\Xi(u,y)`$ be any further equations of weighted degree at most $D$ on $u$ and new variables $y$ of specified positive integer weights. Include the equations $`u=P`$ in the combined calculation. Impose any desired row and answer tests in $\Xi$. We give the physical gate costs below.

For a system $S$ let $`H_S(X)`$ count the **increments** of the filtered quotient, in all degrees through $D$, using one final closure at that cap. Except with probability $`2^{-\Omega(r)}`$ over the coefficients, simultaneously,

```math
 H_{\rm combined}(X)=
 \frac{H_F(X)}{(1+X)^m(1+X^s)^l}\,H_\Xi(X)
 \pmod {X^{D+1}} .
```

Here $`H_\Xi`$ uses independent Boolean inputs $u$ and no source variables. The displayed identity covers the case $`H_F=0`$ too. When $`H_F\ne0`$, every relation through the cap using only $u,y$ in the combined closure already belongs to the closure for $\Xi$. This includes all orders of tests on a single bank. Even a dependent XOR of several complete masks can be calculated on these additional variables. Counting a repeated mask as an independent input would be wrong.

For the exterior-algebra comparison see [Kämpf and Römer, version two, page 8](https://arxiv.org/pdf/0803.0064v2#page=8), which uses the Hilbert series factor of a regular linear form. Here multiplication is exact only in a specified range. The higher-degree forms need to work **in succession**. Testing every binary combination one at a time is insufficient, as the last control shows. We prove the successive and filtered statements directly.

## Several symbols at once

In a graded algebra call a square-zero multiplication by $A$ of degree $a$ exact below $b$ if its kernel at each degree $`i\lt b`$ is precisely its image from degree $`i-a`$. Use zero in negative degrees. In a sequence the test for each symbol is on the quotient by the preceding ones. Computations on a space truncated at $D$ only require a test when the target degree is available.

### Disjoint parts of the tower

Work first on the $r$ slack directions before projecting away any of them. Extend scalars to the subfield $`K=\mathbb F_{2^r}`$. Use the [cyclic description of the leading symbols](when-both-public-trials-have-the-same-ranks.md#exterior-depth-of-the-symbol). The coordinates $`v_i=X^{2^i}`$ on the subfield are independent over $K$ by the polynomial root bound. On the square-zero algebra the part of degree $s$ of each mask is a sum of monomials on cyclic shifts of the binary supports of odd exponents of weight $s$. The coefficients are the corresponding conjugates of the trace coefficients. Every support fits in a window of length $`s+1`$. A run of $s$ consecutive positions comes only from the exponent $`2^s-1`$. The $l$ trace coefficients $`\beta_i`$ for this exponent are independent uniform elements of $K$ because restriction to the subfield is surjective on linear functionals.

Retain $B$ runs of length $s$ with starts $`d_j=j(s+2)`$ for $`0\le j\lt B`$, all in the first half of the cycle. Set the other letters to zero for now. The gaps prevent a term of weight $s$ from using two different runs. The new symbols are linear combinations of the disjoint volume monomials, with matrix

```math
 M_{ij}=\beta_i^{2^{d_j}} .
```

With the claimed probability **any** $l$ columns have rank $l$. In the determinant polynomial every permutation has a distinct monomial since the exponents are distinct. Its total degree is less than $`2^{r/2}`$. The polynomial zero bound and the union bound over at most $`2^B`$ choices give failure at most $`2^{B-r/2}`$. There is nothing to test if $l=0$.

In each run split the monomial basis into the unit and volume on one side and the nonempty proper submonomials on the other. A volume kills every member of the second summand. Fix those middle choices. On every remaining run the unit and volume give an exterior letter of degree $s$. Whenever at least $l$ runs remain, a linear basis change among their volumes makes the symbols distinct exterior letters. They are exact in sequence. A summand with too few runs starts at degree at least $`B-l+1`$. Hence the sequence is exact below $`B-l+1`$.

Restore the omitted letters by descending filtration in their degree. The associated pieces use exactly the restricted calculation, with a nonnegative shift. Use [the layer correction](when-both-public-trials-have-the-same-ranks.md#two-strictness-arguments) for each symbol. More explicitly, a multiple with leading filtration terms canceled can be lifted from the required layer by subtracting boundaries in earlier layers from the multiplier. The associated quotient therefore agrees with the quotient of the associated layers, through target degrees $`j+s`$ for $`j\lt B-l+1`$. This is enough to pass to the next symbol of the **same** degree. The argument thus proves successive exactness in the whole exterior algebra. Field extension does not change any of the matrix ranks.

### A single linear direction costs one depth unit for the whole sequence

Suppose a degree-one letter $e$ and a symbol $A$ of degree $a$ commute, square to zero, and are each exact below $b$ in the same graded space, with $`a\ge2`$. Then $e$ stays exact below $b$ modulo $A$, and $A$ is exact below $`b-1`$ modulo $e$.

For the first statement let $`eu=Av`$ with $u$ of degree $`i\lt b`$. Then $`A(ev)=0`$ and $`\deg(ev)=i+2-a\le i`$, so $`ev=Aw`$. Apply the same statement inductively to $v$ at degree $`i+1-a\lt i`$. This gives $`v=Ay+ez`$, hence $`e(u-Az)=0`$. Exactness of $e$ gives the result. For the second, if $`Au=ev`$ at $`i\lt b-1`$, then $`A(eu)=0`$, so $`eu=Aw`$. The first statement now gives $`u\in (e,A)`$.

Thus the induction invariant for pushing $e$ through each symbol is the **original** depth $b$ for $e$. On quotienting by $e$ first, the remaining sequence has depth at least $`b-1`$ throughout. Repeat this for independent linear directions, each time starting in an exterior algebra. [Lean](../lean/CoupledPublicReadings.lean) checks `keepLetter` and `loseOne` at this exact range. These are the local steps of the induction.

### Returning to the genuine payload

Use [the filtration by occupied factors](when-both-public-trials-have-the-same-ranks.md#separating-the-free-directions). In charge $\rho$ the piece has an exterior algebra shifted by $\rho$, with at most $`L+\rho`$ of the $r$ letters missing, including those affected by the pins. As before, demand that every nonzero combination of the $m$ linear parts have weight greater than $`2L`$ on the slack positions. The failure probability is at most

```math
 (2^m-1)2^{-r}\sum_{j=0}^{2L}\binom{r}{j}=2^{-\Omega(r)} .
```

The rows are then independent linear directions in every needed piece. Quotient first by them. For the terminal symbols the shifted depth remaining there is at least

```math
 \rho+B-l+1-(L+\rho+m)=B-l+1-L-m\gt L .
```

This calculation can be made before truncating each exterior algebra to the piece's available degrees. Layer correction now proves exactness of the row symbols followed by all the terminal symbols through the required degrees in the actual associated graded algebra of $F$. It proves the same for each prefix of the sequence.

## Why arbitrary further equations are allowed

For a positive-weight squarefree monomial use the sum of the weights of its variables. Denote the filtered quotient of the source through the cap by $A$. Products of classes with total filtration degree at most $D$ are well defined because every relation of degree $i$ in the **final** closure can be multiplied by any monomial of weight at most $`D-i`$. This uses the actual rule allowing a multiplication after a cancellation.

Write $`w_j`$ for the weights of the readings. In the associated graded space take the quotient by all their symbols. At each step exactness gives the old series divided by $`1+X^{w_j}`$. Indeed the multiplication rank at degree $i$ is the dimension there minus the rank from $`i-w_j`$. Lift a homogeneous basis of the final quotient to polynomials $`g_\alpha`$ of the corresponding degrees $`d_\alpha`$ in $A$. Take the unit as the first lift if it survives. Then the following is a filtered basis of $A$.

```math
 \left\{g_\alpha\prod_{j\in J} P_j:
        d_\alpha+\sum_{j\in J}w_j\le D\right\}.
```

In the graded space these products span by reduction modulo the symbols and induction on degree, since the symbols have positive degree and square to zero. Their formal count is exactly the graded dimension in each degree by the series calculation. The leading terms are therefore independent. Returning to the filtered space preserves the basis. Multiplication by a reading within the cap in this basis is Boolean multiplication in the $J$ index, since $`P_j^2=P_j`$.

Let $C$ be the filtered quotient at the **same cap** from the independent side calculation $\Xi$. The combined quotient is the following direct sum of vector spaces, with the indicated shifts of its filtration.

```math
 \bigoplus_\alpha g_\alpha C_{\le D-d_\alpha}.
```

Here is a verification of both directions of this assertion.

1. Span follows by reducing every source polynomial in the preceding basis, using $`P_j=u_j`$ and reducing the side factors in $C$. A side relation of degree $i$ proved using the whole cap can still be multiplied by a representative of $`g_\alpha`$ if $`i+d_\alpha\le D`$. The same reasoning applies when the old source relations are multiplied by side variables.
2. Conversely map each product of a source monomial and a side monomial to the displayed sum by this expansion. It does not increase filtration degree. It kills source axioms, side axioms and $`P_j+u_j`$. Side multiplications commute with the map in their available range. For a source bit $x$, expand $`xg_\alpha`$ in the source basis. Each term $`g_\gamma P_J`$ has $`d_\gamma+\sum_{j\in J}w_j\le d_\alpha+1`$. Thus on a side coefficient with room for this multiplication the operation is the corresponding sum of multiplications by $`u_J`$ in $C$, routed to the components $\gamma$. These are well defined on classes, including after cancellations. They agree with the original expansion on source monomials by associativity in the allowed degrees and the Boolean multiplication rule for $J$. Hence the kernel of the map is closed under every legal multiplication. It contains the final closure. The map realizes every basis vector of the displayed sum with the required degree.

This proves the profile identity, and the unit summand proves the claim on consequences involving only the side variables. The comparison includes the actions of all multiplications by side variables through the cap. Access to the actual raw-variable expansion of $`g_\alpha`$ is a different observation.

## Public gates and ordinary degree

Use the Boolean body of the signed trials at the [actual positions](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py). Share the original source positions across trials and keep other gate positions distinct. The tests that the activated rows vanish and that the answer equals the marker are part of $\Xi$. In comparing the values before those tests one may expose their wires first. All history constants are pinned. Each trial can have its own marker. A prescribed answer pins that marker.

Give the final output wires of the selected rows weight one and the final parity wires weight $s$. All other internal gates and fixed positions can be given weight $`W=s+1`$. For $`D\ge3W`$ use [the physical substitution and lifting argument](when-both-public-trials-have-the-same-ranks.md#cost-of-the-actual-public-gates). To recall the cost, the completed square is linear, all partial sums producing it have degree at most two, and a subsequent odd power is multiplied by that square. Each partial result therefore has degree at most $W$, and completed mask outputs have degree at most $s$. The activated-row values are affine. The comparator bits are constants. Each gate equation follows within $`3W`$ by adding the wrong readings of its truth table. Substituting earlier expressions into that equation meets the same cap. Both signs of the padding remove an unused position. Replace any internal wire by its expression after deriving the equation, paying just the degree of the expression for subsequent products. The reverse map by substitution takes legal derivations to legal ones. Keep the formal final outputs, or substitute them too using $`u=P`$. This proves the weighted comparison for the trial gates.

There is also a consequence on the ordinary verifier at **unweighted cap** $`3\le d\le\lfloor L/W\rfloor`$. Use extra bits of weight at most $W$ and extra requirements of ordinary degree at most $d$. Any proof at this ordinary cap is a weighted proof at $`D=Wd`$. Therefore every relation proved on the readings and side bits holds on every formal Boolean assignment satisfying $\Xi$, whenever the old source quotient survives. The proof is allowed to use the actual mixed products of the field gates.

In particular if the extra requirements are affine, the entire projection at ordinary cap $d$ is exactly the part of their vanishing ideal of degree at most $d$. The upper inclusion was just proved. For the lower one, after pinning the history, extract the row requirements and marker equalities at cap three. Linear combinations give echelon form. Replacing pivot variables by affine expressions in a multilinear polynomial never increases degree. Every replacement uses a multiple of an affine equation with multiplier of degree at most $`d-1`$. A resulting polynomial vanishing on the free Boolean cube is zero. The inconsistent case derives one directly. This argument includes affine requirements on any additional names, with XOR auxiliaries regarded as individual affine equations.

If only linear readings are used, their XOR chains, unit constraints and padding give the exact profile and side equality at ordinary cap $`D\ge3`$ by the same elimination with weight one throughout. This applies to the two-word construction, including the AND gates for collision repair. They are ordinary **side gates** and need not be eliminated as functions of the payload. For $`2k\le L`$ take the $2k$ complete row readings as the inputs to that side. Suppose the proposed cut induces direction $c$ on its tag. For $`k\ge2`$ choose a nonzero difference orthogonal to $c$. Formal values of the two lists of readings with this difference give a legal missed cut. One can test this by building the two choices on the same common register, using the two tags prescribed by the readings and repair. Refuting an equal-output test on them cannot succeed through the stated cap. For two copies of a common deterministic affine chain the copies can be identified by its equations. This remains true if the cut is selected after examining the coefficients.

## Probability and access on the original signed law

With a unique real word, forcing is just survival of the activated rows. Conditional on width and forcing, the linear parts of the rows are still independent uniform and their constants are determined by the word. The full masks and polarities are independent uniform. Thus the preceding probability estimates apply. For $h$ fresh histories independently conditioned on forcing, write $`m_i`$ for their widths. At each such draw

```math
 \mathbb E[(3/2)^{m_i}\mid G]\le2 .
```

Indeed width zero has prior mass $`(5-4/q)/q`$ and every other width has mass at most $`1/q`$, where $`q=2^{\lceil\log_2(n+2)\rceil}`$. The unnormalized numerator is at most $`(5+\sum_{j\ge1}(3/4)^j)/q=8/q`$, and the denominator is at least $`4/q`$. For $`1\le h\le L/4`$ the probability of total width above $L$ is at most $`2^h(2/3)^L`$. Thus, with probability $`1-2^{-\Omega(L)}`$, the result applies to the whole bank of these $h$ masks and all their activated rows. This is a comparison under the conditioned law. No sampling procedure for that law is given to the actual reader.

On that event all the stipulated profile or projected-relation replies can be simulated from the old profile and the formal extra calculations. For example grant a predictor the source, the width controls, polarities, independent coins and any adaptive sequence of such tests on one bank, with the matrices and masks entering only **through** the tests. It has at most $`2^{-\Omega(L)}`$ signed correlation on a designated answer. Replace every reply by its formal value. Even with the polarity visible, the designated answer is a fair bit in the replacement experiment since the tag has a one in its first position. The two runs agree up to the exceptional event. The same coupling handles stopped procedures. For an expected polynomial bound on the forced population one may truncate first and pay the probability of a timeout in the comparison. Do not hide such a cost in an assumed oracle for the profiles.

On the actual public interface with raw coefficients available the simulation statement still holds, including on adaptive queries using those coefficients. It leaves open what a computation can read from the raw data. Independent fresh masks, or XORs imposed on the existing readings, do not justify replacing the bank by arbitrary probes that change the underlying polynomials. The proof gives no simulation of arbitrary individual inner-gate projections, pivots or sparsity patterns.

## Finite checks

[The proper pair calculation](../experiments/reading_complete_parities_on_a_shared_public_source.py) uses two translated copies of the twelve-bit control, each comprising two six-position cells. At degree three the cumulative dimensions before attaching anything are $`(1,13,79,277)`$. Four matched affine readings leave $`(1,9,37,71)`$ after fixing all of them. On the full $25$-position proper pair the profile is $`(1,16,113,456)`$. The joint calculation and the calculation on independent inputs agree in $288$ tests, including every dependency among $`108\,864`$ tested side columns. Changing just the matching preserves rank four and all row weights. It gives either zero or $`(1,9,37,73)`$ after fixing all four. Ordinary coefficient rank alone would be insufficient.

[The shared-mask calculation](../experiments/check_many_power_readings_before_assigning_their_bits.py) uses two masks supported on the first three powers and a shared affine row. It checks $64$ requested trial assignments on $`17\,937`$ names with $`69\,957`$ active clauses and tests $`1\,280`$ side columns at weighted cap three **after** substituting the readings. The latter comparison does not run a cap-three proof on the expanded nonlinear gates. Four further full masks at field degree $16$ give combined leading multiplication ranks $`(4,64,480)`$ at source degrees zero through two and $`(4,52,312)`$ after three linear losses. There are also $272$ minor checks in field degree $64$. These small computations test the operations, outside the asymptotic constants.

The need to check succession already appears at field degree four. Use just cubic-power coefficient masks $4$ and $1$ in that field. At multiplier degree one each of the two quadratic leading symbols and their sum has rank four into the four-dimensional degree-three space. After imposing the first, the second has zero rank there. The two at once have rank four rather than eight. Testing only individual nonzero binary combinations would miss this.

The two local Lean lemmas used Lean 4.19 at trust zero with `propext` and `Quot.sound`. All other arguments above are mathematical. The signed archive passed

```sh
python3 -B experiments/check_many_power_readings_before_assigning_their_bits.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CoupledPublicReadings.lean)
```

The test closes a proposed algebraic way to obtain the signed advantage. **BIAS remains open** for an unrestricted reader of the public input.
