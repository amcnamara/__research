# Charging a quadratic square with changing address labels

December 17, 2026. BIAS, family 947, r1879.

On some genuine signed pairs the following two claims are expensive to prove using sums of squares.

* A cut sampler beats the simultaneous upper bound by an inverse polynomial on the actual pair.
* A bounded planted test separates the genuine and uniform measurements in signed expectation by an inverse polynomial on the old input.

Even if the claims are true, each proof needs stretched exponential coefficient cost when every individual square uses at most $`n^{2-\epsilon}`$ quadratic terms, for any fixed $`0\lt\epsilon\le1`$. This allows a quadratic term to be restricted to an arbitrary affine space. There is no bound on the number of squares, no common dictionary, and no degree cap on the quadratic signs when expanded as **real** polynomials. It is the phase exponent over the binary field that has degree at most two.

## The two tests

Use the [lifted old formula](approximating-the-real-pair-with-quadratic-signs.md#the-lifted-old-formula) of `6c8eb3021`, with constants specified below. Here $`c=1`$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$. On the two printed copies with complete inequality tests let $p$ be the mean separation indicator of any fixed distribution of the [allowed corrected parities](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), chosen after seeing the signed print. On the old cube instead take $`p=D,-D`$ or $`D^2`$ for the [averaged planted gap](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge). The score may use the entire compilation, all observations and internal randomness without the unknown word. In the square of the mean the two experiments use independent draws.

Let $`V_i`$ be the actual clause violation indicators of the respective system. Consider an identity on the whole relevant cube

```math
 p-\beta=R+\sum_i V_i u_i+\sum_j F_j^2 .
```

An atom is $`{\bf1}_{E}(-1)^q`$ for a binary affine space $E$ and binary quadratic $q$. Write $`A(G)`$ for the sum of absolute real coefficients in the supplied atomic representation. Take $`S=\lceil n^{2-\epsilon}\rceil`$, $`w=\lceil n^{\epsilon/4}\rceil`$. Require at most $S$ atoms in each $`F_j`$, with unrestricted multipliers $`u_i`$. For some $`a\gt0`$ and all sufficiently large instances in the construction,

```math
 \beta\le b+e^{-an}\left(1+\|R\|_2+\sum_i A(u_i)\right)
               +2^{-w/4}\sum_j A(F_j)^2 .
 \qquad (1)
```

Here the residual norm uses counting measure. For the pair $`b=1/2+C_h\sqrt{k}/m`$, with the constant of the [simultaneous estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate). For the old problem $`b=0`$. Only the proof is being tested. A direct reader can still verify the real words. In the version with known inactive completion and no extra payload, a generator using just the first affine reading of that completion scores one on the old comparison. The estimate places no lower bound on its running time.

The [unrestricted list argument](approximating-the-real-pair-with-quadratic-signs.md#passing-from-balls-to-arbitrary-squares) pays $`O(\log^2 n/n^2)`$ instead of $`2^{-w/4}`$. We use more than local matrix positivity. The extra operation is to measure common signed permutations on a supply of private coins, before exposing lower substitutions. Each outcome has a **multiplicity** that depends on the as yet unexposed inputs. A polynomial in the running total of these multiplicities suffices for all the steps.

## What we retain from the lift

Use $`N=\Theta(n)`$ logical ternary variables, with the proportionality constant sufficiently small. Grant the local signed functional, the affine pullback on the free fillers, the single-print choice, and the violation and counting norm estimates of [the lifted construction](approximating-the-real-pair-with-quadratic-signs.md#choosing-the-constants-and-the-mixture). Use one extra outer majority layer. We specify the order of tests because a projection chosen after seeing the lower variables would invalidate the argument.

At each fixed proposed address, pull back both printed copies, every alias and the inequality gates to the outer raw bits and the free fillers. The maps are affine. Do the same on the old cube without address conditioning. Distance between phase exponents means rank of the difference of their alternating polar matrices there. Empty atoms vanish. The signed functional $L$ uses the opposite switch from the unique old completion, integrates all private coins, applies the logical signed table $`L_0`$, and averages the substitutions and proposed parameters. Use the good-event indicator from the single-print proof as an unnormalized weight until the end. It costs at most a factor two to normalize. It depends on the substitution maps and public choices, never the values of the private coins or logical bits.

Expose the statuses and constants of the outer substitution only. Write $x$ for its $d$ private coins including the remaining free fillers, $z$ for the raw input bits just below that layer. Use uniform mean on $x$ for vector inner products. Write $`\ell`$ for all remaining expectations on $z$, including the possible good-event indicator and the final application of $`L_0`$. Thus $`0\le\ell(1)\le1`$ and $`|\ell(f)|\le U\|f\|_\infty`$, with $`\log U`$ arbitrarily small compared with $N$ by choice of the logical support fraction.

Here and below a negligible error means $`e^{-\Omega(N)}`$, also after factors and sums of size $`e^{o(N)}`$. The following facts specify the constants and the effects of the extra layer.

1. Put $`R_0=N/8`$. Except on a set of negligible probability, every pair on the given list at distance at least $`R_0`$ retains coin rank at least $`\gamma R_0`$, by the [first rank test](approximating-the-real-pair-with-quadratic-signs.md#two-consequences-for-any-fixed-questions) with constant $`\gamma\gt0`$. Discard atoms of raw affine codimension above $`\gamma R_0/16`$. Indeed a positive fraction of independent pivot positions of the equations become private coins except with negligible probability, by the same disjoint-neighborhood argument for linear masks. Thus a discarded atom has exponentially small mean absolute value over $x$ for every $z$. Apply these tests separately per square normalized to $`A(F)=1`$. Choose the support fraction so the probabilities and these small means remain negligible even multiplied by $U$. They also absorb $`U2^{-\gamma R_0/4}`$. This choice precedes the choice of the number of lower layers.

2. For any list of terms with phase exponents within distance $`3R_0`$ of one centre, the $`\ell`$-mean of the squared norm of any combination with coefficient mass $`e^{o(N)}`$ is nonnegative up to negligible error. Each term may be translated on $x$, twisted by arbitrary affine characters in $`x,z`$, or restricted to flats. Even averages of such operations are allowed, determined before the lower substitutions. Indeed fix $x$ and remove the common centre phase. The polar rank of each remaining phase in $z$ is at most $`3R_0`$. Translation changes only an affine twist. Expand flat indicators in affine characters with coefficient mass one.

   For clarity, the [common positive matrix proof](approximating-the-real-pair-with-quadratic-signs.md#why-nearby-quadratic-signs-have-a-common-positive-matrix) on the lower layers works on lists of size $`\exp(c_0 N)`$ for small $`c_0\gt0`$. It tests pairwise sums of affine Fourier supports, here of dimension at most $`6R_0`$, with fixed exponentially small error probabilities. The repeated contractions beat $U$ on preliminary failure. After successful contraction each entry is bounded by $`2^{\lambda N}`$ before the final weight test, whose failure probability beats this factor exponentially. Choose $`c_0`$ after these rates. Multiplication by any indicator of the substitution maps preserves the successful positive matrix and cannot increase the exceptional cost. To remove the list bound, normalize absolute mass to one, sample $`\lfloor\exp(c_0 N)\rfloor`$ independent signed terms and apply the list estimate to their average. The diagonal contributes at most the reciprocal list length since each sign squares to one. This gives the assertion for arbitrary finite combinations. The estimates are uniform for each fixed $x$, so averaging over it has no further cost.

3. Between two terms at distance at least $`R_0`$ the $`\ell`$-inner product is negligible even for these translations and twists with total mass $`e^{o(N)}`$. The polar on $x$ is unchanged by the operations. For every $z$ each inner product after the flat expansions has absolute value at most $`2^{-\gamma R_0/2}`$ by quadratic cancellation.

Consequently we may use sums of squares on each such ball of indices. For a pair outside the ball use the third fact and positivity on singletons. In particular for any two individual vectors and any common allowed linear operation $T$ built from the translations and twists, we can use

```math
 2|\ell\langle Tu,Tv\rangle|\le
   b'\ell\|Tu\|^2+(b')^{-1}\ell\|Tv\|^2+\text{negligible error}
 \qquad (2)
```

for $`b'`$ and its reciprocal bounded by $`e^{o(N)}`$. Within one ball the vectors may themselves be sums. This is just the squared norm test with the two signs. We use real vectors throughout.

## Grouping without knowing the labels

Use [Sinha and Lovitz, version 1, Lemmas 3.2–3.4](https://arxiv.org/pdf/2610.06819v1#page=11) as the stabilizer comparison. Their code for a cluster fixes a common eigenvalue of every group element. Here even if the permutations and modulations agree, their eigenvalues can be different functions of $z$. The full projector for one such choice need not fix the other terms. We keep their dimension argument for **unsigned** groups. The averaging, multiplicity and terminal tests below address the missing premise. These are decompositions of real functions in a proof, with no physical oracle.

A real Pauli on the coins is a translation followed by multiplication by a sign character, up to an overall sign. An unsigned Pauli specifies only the translation and character vectors. A commuting subspace of symmetric Paulis has a lift to an ordinary group of signed matrices by fixing arbitrary signs on independent generators. It has at most $d$ independent generators, by the nondegenerate commutator pairing of the two binary vectors. The projector for a specified choice of eigenvalues is the average with those signs. It has rank $`2^{d-u}`$ for $u$ independent generators since nonidentity elements have trace zero.

At any outcome history the surviving term vectors have the form $`v_i`$, their original coefficient times the original vector acted on by every previous outcome projector. They have unsigned stabilizer spaces $`W_i`$ of dimension $d$ and eigenvalues which are signs of affine functions of $z$. Both claims are required only where the vector is nonzero. Use the following fixed extensions to all $z$.

* Initially the unrestricted sign has the translations corrected by its quadratic derivatives. The coin character is fixed and the remaining sign is affine in $z$. The flat restriction is a sequence of eigenvalue projections of diagonal signs with prescribed affine labels.
* On measuring an unsigned generator already in the space, keep the old space and its eigenvalues, since incompatibility just gives zero. Otherwise keep the codimension-one commuting part and adjoin the generator with the prescribed sign. Indeed a maximal isotropic space is its own commutator orthogonal. The retained operators and the adjoined generator stabilize the resulting nonzero vector with the specified eigenvalues. Products preserve affinity. Each measurement loses at most one dimension of intersection with the initial space.

All unsigned choices can therefore be made independently of $z$. Initially, before flat restrictions, the intersection of two spaces has codimension in either equal to the coin polar distance. Each flat costs at most $`\gamma R_0/16`$ dimensions. Thus even after $`o(N)`$ more measurements, pairs at raw distance at least $`R_0`$ satisfy

```math
 \dim(W_i\cap W_j)\le d-\gamma R_0/2 .
 \qquad (3)
```

Set $`r=\lceil\sqrt S\rceil`$, $`\eta=(2S)^{-10}`$. Start with singleton clusters and take $`H_I=\bigcap_{i\in I}W_i`$ for each current cluster. Merge two clusters if

```math
 2^{d-\dim H_I-\dim H_J+\dim(H_I\cap H_J)}\gt\eta^2 .
 \qquad (4)
```

The left side bounds the trace of the product of the corresponding eigenprojectors for **any** two sign choices, by expanding both averages. Signs on the intersection may cancel the trace. The codimension $`d-\dim H_I`$ is at most $`2(|I|-1)\log_2(1/\eta)`$ by induction on merges. Stop on first reaching a cluster of size at least $r$, or when no merge remains. Each resulting cluster has fewer than $`2r`$ terms and codimension $`o(N)`$. By (3) its raw diameter is less than $`R_0`$.

## A polynomial for all the previous measurements together

Put $`j=\lceil10w\sqrt S\rceil`$. With $`T_j`$ the Chebyshev polynomial of the first kind, put

```math
 A(t)=T_j((S+1-2t)/(S-1)),\qquad
 H(t)=\frac{\int_t^S A(u)^2\,du}{\int_0^S A(u)^2\,du}.
```

On $`[0,S]`$ this polynomial decreases from one to zero. On $`[1,S]`$ its value is at most $`\nu=8S e^{-20w}`$. Indeed $`|A|\le1`$ there and on $`[0,1/2]`$ the argument of $`T_j`$ is at least $`1+1/(S-1)`$, whose inverse hyperbolic cosine is at least $`1/\sqrt S`$. The denominator is at least $`e^{20w}/8`$.

Each test will use a count $M$ of hits, a sum of commuting projections, possibly repeated. The previous total $B$ is a sum of scalar indicators. The total number of summands in $`B+M`$ is at most $S$. We use the following inequalities inside squared norm tests. All have explicit positive expansions. For $`0\le a\le b\le S`$ in this commuting algebra use

```math
 H(a)-H(b)=(b-a)\frac{\int_0^1 A(a+t(b-a))^2\,dt}{\int_0^S A(u)^2\,du}.
```

The intervals up to $S$ are witnessed by sums of projections or their complements. For example $`H(B)`$, $`1-H(B)`$ and $`1-H(B)^2`$ all have positive expansions. Products of commuting projections are themselves projections. On the range of one of the summands of $M$ we may use $`B+M\ge1`$, so that $`\nu^2-H(B+M)^2`$ also has such an expansion there. For the decrement

```math
 D_B=H(B)^2-H(B+M)^2=M G_B
```

the integral and the sum $`H(B)+H(B+M)`$ give a positive expansion for $`G_B`$. We may charge $`D_B\le M`$, because

```math
 M-D_B=M(1-D_B)+M(M-1)G_B .
 \qquad (5)
```

Here $`1-D_B=1-H(B)^2+H(B+M)^2`$, and $`M(M-1)`$ sums the products of distinct **indices**, even if the actual projections coincide.

All uses of positivity mean applying the local signed test to these squares, up to negligible error. The operations have admissible mass. Group projectors are averages of translations and character twists, including affine signs of $z$. A measurement of $w$ generators uses at most $`2^w`$ outcomes, and the number of levels is at most $`S/r`$. Indicators that specified eigenvalues agree are products of affine tests, with linear character mass at most one. Each polynomial expression above, including its positive expansion, costs at most $`\exp(O(j\log(2S)))`$ in total absolute mass or sum of squared masses of the roots. To see this, use the recurrence for $`T_j`$, expand products of $`O(j)`$ sums of at most $`O(S)`$ operations, and use the uniform integral formula. Its denominator is at least one. Bounds on coefficients are uniform over the integral parameters. We need only boundedly many such polynomials per expression. We recompute one polynomial on the total $B$ and do **not** multiply the preceding polynomials. Both $`j\log(2S)`$ and $`w S/r`$ are $`o(N)`$. Thus even after summing over histories and polynomially many indices these costs absorb only a negligible error. A uniform random choice of group elements is always averaged, never charged by the size of the group.

## Removing a large cluster

Use the potential at a node

```math
 \ell\left\|H(B)\sum_i v_i\right\|^2,\qquad B=0\text{ initially}.
```

Draw $w$ independent uniform elements of a lifted group for the large cluster $I$. Measure these commuting signs jointly. Always sum over all outcomes $y$ with their unnormalized vectors $`u_i=P_y v_i`$. Repeated generators or impossible outcomes cause no problem. For each $`a\in I`$, let $`e_a`$ be the indicator that its affine eigenvalues match this outcome. Put $`M=\sum_{a\in I} e_a`$. In the child drop every index of $I$, add $M$ to $B$, and retain the $`u_i`$ for the other indices. In particular a zero vector is never used to select a surviving group. Along any path the counted indices are disjoint. Recompute the unsigned grouping on each remaining list.

At each depth the sum of all individual energies $`\ell\|v_i\|^2`$, averaged over choices and summed over outcomes, is at most one up to negligible error. Initially this follows from normalization and flat projections. At every measurement orthogonal projections sum to the identity, and dropped energies are individually nonnegative up to negligible error. This also holds for children before dropping. It is essential here that the $`v_i`$ do not themselves include $`H(B)`$.

By orthogonality the parent potential minus the expected sum of child potentials consists of two differences. We bound them summed over one depth.

1. First change the weight, keeping every index. The difference for an outcome is $`\ell D_B\|\sum_i u_i\|^2`$. Fix one centre $`a_0\in I`$. Retain as near all indices at raw distance less than $`R_0`$ from it. Their total contribution including all internal cross terms is nonnegative up to negligible error, by the local test and (5).

   Every remaining index $i$ has tiny energy with this weight **after averaging the measurement**. For $`a\in I`$, let $`P_a`$ project onto the full specified eigenspace of $`H_I`$ matching $a$. Then

```math
 \mathbb E\sum_y e_a P_y=2^{-w}\mathrm{Id}+(1-2^{-w})P_a .
 \qquad (6)
```

Indeed on every other joint character, each uniform element agrees with the prescribed sign with probability one half. For fixed $z$ and nonzero $`v_i`$, the rank-one projector onto its ray is given by the signed group for $`W_i`$. By the trace computation in (4), applied to $`W_i`$ and $`H_I`$, and (3) for $`i,a_0`$,

```math
 \|P_a v_i\|^2\le 2^{\dim(W_i\cap H_I)-\dim H_I}\|v_i\|^2
             \le 2^{-\gamma R_0/4}.
```

This survives the cost $U$. By (5) and (6) the sum of all such distant $`D_B`$-weighted energies at this depth is at most $`S2^{-w}`$ plus negligible error. Total weighted energy of all individual terms is at most one since $`D_B\le1`$. For every cross term involving a distant index use (2) with factor $`2^{w/2}`$ on the distant energy and reciprocal on the other. This is legitimate even if the two indices are close to one another. Including the multiplicities from summing pairs costs at most $`O(S^2 2^{-w/2})`$ in total, plus negligible error.

2. Now drop the indices of $I$ with the new weight. We have $`e_a u_a=u_a`$ for each discarded term. Hence its energy with weight $`H(B+M)^2`$ is at most $`\nu^2`$ times its original outcome energy up to negligible error. This follows from the interval test on the range of $`e_a`$. Use (2) on all affected cross terms with the same factors as before. The total possible loss is at most $`O(S^2 2^{-w/2})`$ plus negligible error.

## Closing the small clusters

At a terminal node no cluster has reached $r$. Write $`u_i=H(B)v_i`$, $`u_I=\sum_{i\in I}u_i`$ and

```math
 M_I=\sum_{a\in I}P_a,\qquad f(t)=\frac{1-H(t)}t,\qquad
 v_{Ia}=P_a f(M_I)u_I .
```

Use the polynomial extension at zero. The projectors in $`M_I`$ commute, because they use the same unsigned space. Their characters may coincide only on some assignments of $z$. We have the exact decomposition

```math
 u_I=\sum_{a\in I}v_{Ia}+\sum_{i\in I}H(M_I)u_i .
```

Since $`P_i u_i=u_i`$, the individual energies of the second sum are at most $`\nu^2\ell\|u_i\|^2`$ up to negligible error. For the first sum,

```math
 \ell\|v_{Ia}\|^2\le\ell\|M_I v_{Ia}\|^2
   =\ell\|P_a(1-H(M_I))u_I\|^2\le\ell\|u_I\|^2
 \qquad (7)
```

up to negligible error. Indeed $`M_I\ge1`$ on the range of $`P_a`$, and the second estimate uses $`0\le H(M_I)\le1`$. All operations use a single ball for this estimate.

We give the relative off-diagonal comparison explicitly because a true Hilbert space bound on an arbitrary function of $z$ would not suffice. For different clusters $`I,J`$ and projectors $`P=P_a,Q=P_b`$ in them put $`T=PQP`$. Then $`T^2=\lambda T`$ for a scalar independent of $z$. In the group average for $Q$ each element either commutes with the group of $P$, or anticommutes with a generator and is killed between two copies of $P$. A commuting element acts as identity on the range of $Q$. Expanding the first copy of $Q$ in the square gives the identity, with $`\lambda`$ the commuting fraction. If $T$ is identically zero we may use $`\lambda=0`$. Otherwise at one nonzero specialization $`\lambda\le\mathrm{tr}(PQ)\le\eta^2`$ by termination of (4). With $`s=\eta^2`$,

```math
 s(s\mathrm{Id}-T)=(s\mathrm{Id}-T)^2+(s-\lambda)T .
 \qquad (8)
```

Thus the local signed test gives $`\ell\|Qv_{Ia}\|^2\le\eta^2\ell\|v_{Ia}\|^2`$ up to negligible error. Here $`Pv_{Ia}=v_{Ia}`$, and the last term of (8) is a squared norm using $`QP`$. The factor $`1/s`$ is polynomial.

If there is any close pair between two clusters, both clusters lie in one ball of radius $`3R_0`$. Use (2) on $`Qv_{Ia},v_{Jb}`$ with factor $`1/\eta`$ on the first term. Their inner product is the desired inner product of $`v_{Ia},v_{Jb}`$. Equations (7) and (8) bound twice its absolute signed mean by

```math
 \eta\left(\ell\|u_I\|^2+\ell\|u_J\|^2\right)
```

up to negligible error. With no close pair, all expanded cross terms are already negligible by the coin rank test. Summing over indices costs at most $`S^2\eta`$ times the total cluster energies, which are individually nonnegative up to negligible error. This is absorbed by the diagonal. The cross terms involving the second sums cost at most $`O(S^3 2^{-w/2})`$ plus negligible error across terminal nodes at a given depth, by (2) and the individual energy bound. Here $`\ell\|u_I\|^2\le S\sum_{i\in I}\ell\|u_i\|^2`$ up to negligible error by the same local test.

There are at most $`1+S`$ depths. Combining all losses and the discarded outer events gives $`L(F^2)\ge-2^{-w/4}`$ for normalized mass one. The argument applies under the original averaging and good-event conditioning, since we used the unnormalized indicator throughout. Rescale and sum over any finite number of squares. Apply the inherited estimates on the violations, the residual and $p$. This proves (1).

## Checks and limits

[Four Lean lemmas](../lean/CountingChangingAddressLabels.lean) at `e2bc24139` check the ordered-pair identity and (5), the compression identity under the group hypotheses, and (8). Lean 4.19 with trust zero reported only standard axioms. The signed functional and the analytic bounds are mathematical arguments here.

[The exact test](../experiments/filtering_a_quadratic_list_on_the_other_genuine_branch.py) at `f8301d115` uses the small switched graph with six extra free bits on the active branch. Each five-bit aggregate has two preimages per formal edge word. The genuine inactive completion gives address eight and score one against mean zero. With `--print` the two true extensions passed all 2,242,265 signed clauses on 552,240 names. This is the reduced generator.

The seven-term test uses integer amplitudes through two stages with all 64 histories over four latent values. Freezing the first labels to their values at zero misses five first-stage outcomes. The exact integral cutoff with degree-nine input has $`H(1)=53464027482/996284768903789`$. The filtered second removal has energy below $`8.47\cdot10^{-9}`$. The test includes both zero and nonzero compressions, all ordered pairs of two first-group draws for (6), and a negative singleton of signed mass $`-1/64`$. Its two latent bits have an honest marginal. This finite control tests the operations only. It has no large-list positivity premise.

Unrestricted dictionaries in **each** square, large coefficients of short bit length and proofs outside the identity remain open. In particular a direct search for the two genuine solutions need not provide any such certificate. No separation of complexity classes follows.
