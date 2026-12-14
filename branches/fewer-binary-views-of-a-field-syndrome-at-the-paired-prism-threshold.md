# Fewer binary views of a field syndrome at the paired prism threshold

The [incident-line field decoder](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md) at ea7e754f survives a check with correlated erasures. At order twenty its asymptotic exponent beats the [paired deficit](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md) by more than $0.00006108926$. This is a guarantee on verification of uniform reached pairs. Producing their law from the public input remains open.

The same sufficient radius needs only $`\ell=\log_2 Q`$ calls to the binary list decoder per field argument per table. The [basis variant](../experiments/basis_only_field_lists_at_the_prism_anchors.py) also tests compatibility on just those $`\ell`$ forms. It uses a longer list of masks to calculate an anchor budget without invoking the list decoder on them. Accidental proposals outside the guarantee can differ. The original syndrome verifier still has the final say.

## Checking the constituent list size

Here $Q$ is a power of four, $`Q\ge64L`$, and the message on one axis is a binary coefficient vector of length $L$. Its field polynomial evaluated at all $Q$ points and projected by all $Q$ binary forms has relative distance at least $b=63/128$. This follows by counting nonroots and then detecting each nonzero value on half the forms.

For a hard received word the Walsh coefficients at each argument, normalized by $1/Q$, have squared sum one. A correlation $c$ gives multiplicity $`u=\max(0,\lfloor256c\rfloor-1)`$. Then $`u(u+1)\le256^2 c^2`$ and $`u\ge256c-2`$, including negative $c$. Thus at most $32768Q$ Hasse conditions are imposed. With weights $(1,Q/64)$ the number of monomials up to weight $33Q$ is

```math
\sum_{j=0}^{2112}(33Q+1-jQ/64)>34848Q.
```

A true polynomial at distance at most $0.43$ has total multiplicity at least $33.84Q$ from mean correlation at least $0.14$. After substitution the degree is at most $33Q$ and these are root multiplicities even in characteristic two. Hence the substituted polynomial vanishes identically. Treating the interpolant as a polynomial in the second variable over the rational function field bounds the list by $2112$.

The [scalar code](../experiments/deterministic_tensor_lists_for_affine_prism_votes.py) can use a smaller scale if it first certifies enough terms below that scale's strict cost bound. Its [interpolation routine](../experiments/weak_literal_advice.py) takes the smallest degree beating the equation count, so the same second-degree bound holds. The power-series tree also has bounded width. Divide out the common power of $X$ and specialize at $X=0$. A root $c$ of multiplicity $u$ in the resulting univariate polynomial contributes a nonzero term $X^uY^u$ after substituting $c+XY$. The new order in $X$ is therefore at most $u$. At that order every term has degree at most $u$ in $Y$. The sum of the specialized degrees of the children is at most the parent's degree. Repeated roots do not cause exponential branching. At the last coefficient the routine checks the constant term in $Y$ as a polynomial in $X$.

For $r=d-1$, let $`R_j=(27/64+(r-j)/(256r))b^{j-1}`$. In [Gopalan, Guruswami and Raghavendra, Theorem 2.1](https://arxiv.org/pdf/0811.4395#page=4), the common alphabet here has size two. The constituent radii at induction step $j$ are $`R_1,R_{j-1}`$ on columns and rows. The theorem's minimum of the two cross products is at least $`R_j+b^{j-1}/(256r)`$ for $`j>1`$.

Here is an explicit uniform-in-$`Q`$ list bound to check the application. Put $`K_1=2112`$. At step $j$, set $`y=1-R_j/R_{j-1}>1-b`$, $`a=b^{j-1}-R_j/R_1>0`$. Take an integer $s$ with $`K_1((1-b)/y)^s\lt a/4`$. Sample $s$ independent row positions and list slots padded to $`K_{j-1}`$. For any fixed target in range, all guesses hit listed true rows with probability at least $`(y/K_{j-1})^s`$. Conditioned on this event the positions are independent uniform on the listed truths, since the target has exactly one slot at each. Thus the expected number of surviving false column entries per column is below $a/4$, averaged over all columns. With probability above one half this average is below $a/2$. Retain only singleton columns and erase all others. A column missing the truth costs one plus at most twice its surviving false count, and a column having the truth costs at most twice that count. Every reconstructed row therefore has cost strictly below $`b^{j-1}`$, counting errors twice and erasures once. Unique product decoding returns that target. A trial has at most one result, proving the uniform bound $`K_j=\lceil 2(K_{j-1}/y)^s\rceil`$.

Filling all erasures by each constant in turn gives a final bound $`K=2K_r`$ for binary cost at most $`2R_r`$. One completion has hard distance at most $`R_r`$, by averaging. These constants are large. They are independent of the number of field positions at fixed order.

## Binary basis for listing and a short code for counting

Keep the parent's field table with $r$ binary axes followed by argument $z$. If cost is below $`(31/32)2R_r`$, more than $Q/32$ positions have field cost at most $`2R_r`$. At each $z$ form all products of the $`\ell`$ binary basis lists and recombine the bits. Keep just the columns whose **field** cost is at most $`2R_r`$. This enumerates every encoded column of that cost, since every projection is binary linear and cannot increase it. Conversely, every projection of every retained column is a binary codeword within cost. This converse uses the binary code's linearity over the basis bits. The number of retained columns is at most $`K^\ell`$, polynomial at fixed $d$.

Let $`A_z`$ denote a true raw column, with remaining indices $i,I$. Given an anchor $`A_w`$, the projected comparison for candidate $V$ is

```math
\sum_i h(V(i,I))w^i=\sum_j h(z^j)A_w(j,I).
```

Both sides are binary linear in $h$, so checking a basis gives every comparison. Symmetry swaps the first and last slots for the true column. No projection is moved through a field product. Encoding the $I$ slots by the injective binary maps preserves all equalities even with field entries. A wrong projected column fails at all but $L-1$ arguments by taking one nonzero coordinate polynomial. Checking only the raw unprojected field equality can lose this conclusion about individual projections.

To compute a short budget certificate, make a multiset of $`8\ell`$ forms with minimum detection count $`D>2\ell`$ over nonzero symbols. Begin with the $`\ell`$ basis forms. For each nonzero $x$ let $`u_x`$ count detections so far. A uniform next form multiplies the potential $`\sum_{x\ne0}2^{-u_x}`$ in expectation by $3/4$. Take a minimizing form at each step. The initial potential is $`(3/2)^\ell-1`$, so the final one is bounded above by

```math
Q(3/4)^{8\ell}<2^{-2\ell}.
```

The last inequality follows from $`8(3/4)^8<1`$. At step $n$ use integer weights $`2^{n-u_x}`$, zero weight at zero. Minimizing their Walsh coefficient maximizes the detected weight. Integer transforms take $`O(Q\ell^2)`$ additions and subtractions on $`O(\ell)`$-bit numbers in total.

For each pair of a position and a mask occurrence in this multiset, count the **distinct** projections of retained columns. Let $`M\le8\ell QK`$ be the sum. This stage computes projections directly on the retained vectors. It has no need for another list decoding. Put $g=Q/32$. With $s$ uniform true anchors from the listed truths, the expected count of false projected entries surviving the comparisons is at most $M((L-1)/g)^s$. A constant $s$ makes this strictly below $D(g-L+1)$, since $`L\le Q/64`$ and $`D>2\ell`$. If $`s\ge L`$, take just $L$ distinct true positions, which kill every false projected entry. For a shorter successful tuple with repeats, extend the set of distinct guesses to the same length from the listed truths. Adding true guesses preserves success.

Every position retaining even one false full column consumes at least $D$ surviving false projected entries, by looking at one nonzero coordinate of its difference. Thus some trial leaves fewer than $g-L+1$ such positions. The [position charge and recovery lemmas](../lean/PrismFieldAnchors.lean) apply with this detection price and root cap $L-1$. In the simultaneous field score, each position counts at most once. A false candidate gets at most $L-1$ matches at positions containing only truth, plus fewer than $g-L+1$ others. Truth gets at least $g$ even when false entries coexist. The good trial therefore yields exactly the listed truths, and interpolation recovers the whole table. The implementation passes $`\lceil QM/(2D)\rceil`$ to the existing anchor budget in place of its scalar list sum. Its stopping test gives the required strict inequality, or the zero-error cap at $L$. Rounding adds less than $2/Q$ after rescaling by $2/Q$ and keeps the depth bounded.

The original all-forms procedure is covered by the same reasoning, taking $D=Q/2$ and $M$ bounded by the sum of the actual scalar list sizes. It need not filter on field cost. Both implementations still enumerate combinations at the guessed positions, still use the [physical verifier](../experiments/decode_affine_prism_by_all_incident_lines.py), and still pay for every margin in both threshold sweeps. Each proposed table is re-encoded, the lift is checked against the homogeneous equations, and its translate against the supplied syndrome and the short-word bound. A wrong interpolation cannot force a different verified bit under protection. This comparison prices calls to the binary list decoder. It gives no monotonicity claim for total runtime or for incidental successful proposals.

## Rate and reproducible checks

With $m=649$ at $d=20$, set $`\delta=(31/16)R_{19}`$, $`a=(m-1)\delta`$, $`\tau=\sqrt{a^2+2a}-a`$ and $`\lambda=(1-\tau)m\delta/2`$. This uses the limiting [incident vote and chain cost](decoding-all-incident-lines-of-the-affine-syndrome-prism.md). The finite field factor $(Q-m+1)/Q$ tends to one. The normalized pair shift for the deficit upper bound uses $`\eta=m/2^d`$.

The [independent check](../experiments/check_correlated_erasures_at_the_paired_prism_threshold.py) encloses the square root by integer arithmetic. Differentiate the two-ball exponent $F(1/8,x)$ from the paired count, use $F(1/8,0)=0$, then integrate the log series. For $`0\lt x<1/4`$ this gives

```math
(\ln 2)F(1/8,x)=x\left[
\frac{\ln 2+\ln(8/7)}2+
\sum_{j\ge1}\frac{((4x)^j+(4x/7)^j)/2-x^j}{j(j+1)}
\right].
```

All terms are positive. Truncate after 22 terms with bracket tail at most $`(4x)^{23}/(1-4x)`$. For the two logarithms use the odd series of twice the inverse hyperbolic tangent at $1/3$ and $1/15$ with geometric remainders. Rational bounds give

```math
 F(1/8,\lambda)>0.00043052963,\qquad
 F(1/8,\eta)<0.00036944037 .
```

The inequality is also strict in this direction at orders 14, 15 and 26, and reverses at order 44 for the stated bounds. On a uniform reached pair each endpoint is uniform on the overlap because translation by the shift permutes it. Restricting the decline bound on distinct addresses to this overlap loses at most its entropy deficit. A union bound then costs one bit regardless of dependence. In the order-twenty limit the fraction of pairs where either end declines is at most $`2^{-0.00006108926N+o(N)}`$. The claim uses the parent's promise and the previously established overlap and physical vote estimates. It supplies no sampler for the overlap.

Run the independent check and [basis test](../experiments/check_basis_lists_at_the_field_prism_anchors.py) with Python 3 and NumPy. Both signed archives passed.

* At f13998f6, three correlated columns in the four-element field each pay nine erasures and two errors. The fourth is an incorrect full codeword. At a required three listed positions, the actual lists have sizes 16, 16, 16 and 7. Of 220 comparisons, 21 accidental field agreements fail after projection, while 20 false candidates counted with their matching arguments survive an individual projected comparison. Across 1,104 trials the candidate set is exactly all eight symmetric binary tensors, including the true one. This uses the finite position premise. It does not assert the growing radius for the small field. A separate singular polynomial with a repeated pair of roots sharing three leading coefficients and an inseparable factor returned precisely its two polynomial roots.
* At c760f196, all 4,096 comparisons at this width agree on basis and full tests. Of 100 columns checked against direct enumeration, 12 shed six extra candidates each under the field-cost filter. On the unshortened $Q=64,L=1,d=2$ field table, 210,877 of 262,144 entries were erased in coincident rows on 61 arguments. The basis reader called binary lists 384 times versus the original loop's 4,096, leaving three columns, three trials and the unique true interpolation. This replay begins at the field table. No new multi-million-row physical run is claimed.
