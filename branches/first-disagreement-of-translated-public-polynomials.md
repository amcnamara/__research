# First disagreement of translated public polynomials

December 16, 2026. Family 947, BIAS, r1871. The address space can have large rank because some coordinates change **both** public words without changing which diagonal cells differ. For the [protected walk](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) we can remove **all** such translation directions deterministically in polynomial time. The input may consist of just the signed proper clauses and the total arity. We need no supplied address, no orientation, no source word and no list of periods.

The tool used here has a general finite-field consequence. It gives a deterministic polynomial bit algorithm for the small-characteristic question in [Bläser, P. Dutta, S. Dutta and Jindal, Section 5, page 25](https://arxiv.org/pdf/2610.27168#page=25) **for every explicitly presented finite field**. The inputs are sparse polynomial lists, exponents in binary, and the identities are formal. There is no promise that the field is larger than the degree. This result concerns an intermediate operation. It does not give a general chooser of a cut, decide a general circuit identity, or settle a complexity class. Priority has not been established.

## The translation operation

Let $p$ be prime, $`F=\mathbb F_{p^e}`$ given over the prime field in a polynomial basis by a supplied irreducible monic polynomial of degree $e$. Assume the presentation is valid. Give two equally long vectors of polynomials $f$ and $g$ in $n$ variables over $F$ as lists of coefficients and exponent vectors. **Compute the entire set**
```math
                 \{a\in F^n:f(X+a)=g(X)\}
```
as the empty set or a representative with a basis of directions over $`\mathbb F_p`$. The deterministic bit cost is polynomial in $n$, the list lengths, $`e\log p`$ and $`\log(2+D)`$, where $D$ is the maximum exponent. This includes supplying one shift when one exists. Ordinary reduced polynomial arithmetic suffices for field operations. No enumeration of the elements or factoring in the supplied field is used.

Grant the characteristic-zero and large-characteristic sparse algorithms in [Bläser et al., Section 1](https://arxiv.org/pdf/2610.27168#page=2), and the shift versus identity-testing framework of [Dvir, Oliveira and Shpilka](https://arxiv.org/pdf/1401.3714#page=2). Over the field with two elements the difference of two distinct powers of $X$ can vanish on the entire field. Replacing formal identities by comparisons at those two values fails. Moreover the permissible translations may form a space only over the prime subfield. For example over $`\mathbb F_4`$ the periods of $`X^2+X`$ are exactly zero and one. We therefore solve over the **additive** coordinates of the field and work with formal coefficients, including at very high degrees.

## From one coefficient to an affine cut

Order monomials lexicographically, with earlier polynomial components taking precedence. A key consists of component and exponent vector. Write $`T_u f=f(X+u)`$. Translation of a vector supported at or below a key $j$ preserves that condition and leaves its coefficient at $j$ unchanged. This follows by expanding each monomial. It holds in every characteristic, including for a change by an arbitrary sum of directions.

Maintain an affine space of candidate shifts with representative $a$ and additive basis $S$, initially all of $`F^n`$. Put
```math
  E(v)=T_{a+v}f-g,\qquad q(v)=E(v)-E(0),\qquad
  q(v+w)=q(v)+T_v q(w).
```
Find the leading nonzero coefficient of $`E(0)`$ and of each $`E(v)`$ for $`v\in S`$. This is the only polynomial comparison needed. An oracle reporting just equality would not implement this step.

* If all these tests vanish identically, the displayed identity propagates zero along repeated sums of basis directions. Return the whole affine space.
* Otherwise choose the largest key $j$ reported anywhere. Then every $`q(v)`$ on the span is supported at or below $j$. Its coefficient at $j$ is **additive** by the same identity, hence prime-field linear. Pick one prime-field coordinate of that coefficient of $E$ which is nonzero in at least one test. A test reporting a smaller key, or zero, contributes zero at $j$. The coordinate for $`E(v)`$ is affine in $v$, completely determined by these trials.
* Every solution satisfies the single equation setting this coordinate to zero. A nonzero constant excludes the entire candidate space. Otherwise restrict to the affine hyperplane and repeat.

All solutions remain, each nonterminal step lowers the dimension, and there are at most $`ne+1`$ rounds. This argument needs no derivative to be evaluated at the unknown shift.

## Leading nonzero coefficient at a supplied shift

It suffices to treat one polynomial component. Let $s$ be the combined number of terms, including those on the negative side. Skip an empty component. The difference is a sum of $s$ products of univariate shifted powers. Unshifted terms have shift zero.

### Digits remove the characteristic restriction

Expand each exponent $u$ in base $p$. For one variable replace
```math
   (X+a)^u
     =\prod_j (X^{p^j}+a^{p^j})^{u_j}
   \quad\text{by}\quad
     \prod_j (Y_j+a^{p^j})^{u_j},
       \qquad 0\le u_j\lt p .
```
Use the same digit variables across all terms, separately for each original variable. All expanded exponents of each digit variable are strictly below $p$. Hence replacing $`Y_j`$ by $`X^{p^j}`$ creates **no collisions** between monomials. Read digit variables from most significant to least within each original variable. This preserves lexicographic order. The number of layers is $`O(n\log(2+D))`$. Digit shifts can be computed by repeated powering by $p$. No formal monomials have yet been expanded.

### A short list of degrees even for large primes

In one layer the columns are
```math
           f_i(Y)=(Y+b_i)^{u_i},\quad 0\le u_i\lt p,\quad
           1\le i\le s.
```
Allow distinct shifts, including zero. Put $`B=\binom s2`$. In any nonzero combination of these columns the leading degree is at most the maximum input exponent and at least the **minimum** input exponent minus $B$. This is a one-root version of the [Wronskian gap method of Chattopadhyay, Grenet, Koiran, Portier and Strozecki, Theorem 5.2](https://arxiv.org/pdf/1311.5694#page=28). The degree restriction for that step now holds **within each digit**.

Here is the degree proof to include arbitrary shifts. Take an independent sublist representing the combination. Drop zero coefficients, leaving $r$ columns. Their Wronskian is nonzero. Indeed a constant invertible change of columns gives distinct leading degrees below $p$. The coefficient at the sum of these degrees minus $`\binom r2`$ is then a nonzero product of leading coefficients and a Vandermonde determinant of the distinct degrees, since the falling factorials are monic of successive degrees. The original determinant differs by a nonzero scalar.

In column $i$ the first $r$ derivative orders, starting at zero, have common factor $`(Y+b_i)^{\max(0,u_i-r+1)}`$. The determinant has degree at least $`\sum_i u_i-r(r-1)`$. Replacing column $i$ by the combination of degree $v$ preserves the degree of the determinant since the coefficient on this column is nonzero. Its new degree is at most $`\sum_i u_i-u_i+v-\binom r2`$, using derivative orders in each term of the determinant. Thus $`v\ge u_i-\binom r2`$ for every retained column. This proves the bound. It need not hold relative to an arbitrarily large input exponent whose contributions cancel completely.

Sort all $s$ exponents. Split at gaps **strictly greater** than $B$. For a cluster with minimum $l$ and maximum $u$, retain only degrees
```math
               \max(0,l-B)\le j\le u
```
of its columns, zeroing everything below this interval. These intervals are disjoint. Any combination either vanishes within a cluster, in which case its restriction also vanishes, or keeps the same leading coefficient and degree there. The highest surviving cluster dominates every lower one. Thus the truncated columns preserve the leading pair, or vanishing, for **every** combination, including coefficients in a rational function field over $F$.

There are at most $`sB+1`$ entries per column to inspect. Only small drops $w$ from the exponent are needed, using $`\binom{u_i}{w}b_i^w`$. Compute the binomial by a product of at most $`sB`$ factors with exact integer division or prime-field arithmetic. A list of potential leading degrees alone could require computing a binomial arbitrarily far below the top of a different column. Truncation by whole clusters avoids that cost.

### Recovering the leading pair of the whole vector

For the first digit, view all later variables as providing coefficients. By the previous argument the greatest surviving digit and its **entire polynomial coefficient** are unchanged by truncation. Then apply the same argument to the next digit of this coefficient. Induction shows that performing the truncation in all layers preserves the lexicographically greatest monomial with its coefficient. If there was no monomial none is introduced.

For completeness the test need not build this truncated product either. Write $`v_{ij}\in F^s`$ for the row of retained coefficients of degree $j$ at layer $i$, across all columns. A coefficient of the truncated sum is the dot product of the signed term weights with a coordinatewise product of one row per layer. Compute the span of suffix products right to left. After the last layer start with the span of the all-ones vector. At a layer multiply each of its rows coordinatewise by each of the at most $s$ current basis elements and reduce the list to a basis. This uses the [matrix product span rule of Forbes and Shpilka, Lemma 3.2](https://arxiv.org/pdf/1209.2408#page=14) on diagonal matrices. It is the ordinary explicit branching program test after truncation.

From left to right maintain the signed weights multiplied by the rows already chosen. Try the next rows by decreasing digit, accepting the first whose update is not orthogonal to the whole following suffix basis. Nonorthogonality is equivalent to some nonzero completion. If the initial weights annihilate the full span, this component is zero. Otherwise all subsequent choices exist and at the end the sum of the updated weights is the desired coefficient. Concatenate the digits in each original variable and restore the component label. Each basis has dimension at most $s$, each layer has polynomially many retained rows, and the arithmetic has polynomial bit cost as claimed.

This proof uses the actual sparse descriptions. It does not handle access only through evaluations of a composed difference, or finite-field identities interpreted as equality of point functions. An infinite field of positive characteristic with no supplied finite additive basis need not have the finite-dimensional enumeration of directions used here.

## What is available on a printed pair

Read the [physical boundary and a section of its address space](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses). Use the local affine restrictions, or further certified affine constraints on the exterior containing the true point. The dimension $r$ of the resulting address space is at most $`d=2^{\lceil\log_2 k^2\rceil}`$ for $`m=2^k`$ source names. The signed arity is polynomial in $m$. At each point of a section compute the XOR $Z$ of the two diagonal readings. If there is a single completion of the late gates the formal pair repeats, giving zero. Its order is immaterial, including under arbitrary sign flips.

By [the degree bound on every position](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#testing-every-correction-on-a-small-section), each component of $Z$ has binary multilinear degree at most $`D_0=O(\log^2 k)`$. Evaluate on all section coefficient strings of weight at most $`D_0`$. The coefficient indexed by a subset is the sum of the values on all its subsets, by binary subset inversion. The number of probes and the time for this expansion are at most $`2^{O(\log^3 k)}`$ times the polynomial cost per propagation. These are explicit sparse inputs. On binary multilinear polynomials translation by a bit vector preserves multilinearity, so equality as functions is now equivalent to formal equality.

Apply the algorithm with $`f=g=Z`$. It returns exactly the space of address translations preserving $Z$ everywhere. Any other linear compression through which $Z$ factors must have its kernel inside this period space. Thus the quotient obtained this way has **least possible dimension among linear compressions**. It can be much smaller than the rank of the full address, or than the dimension needed to preserve both endpoints. It is a quotient of the chosen affine relaxation. It need not preserve periods that hold only at real solutions of the source.

If the quotient has dimension $b$, sample a uniform lift from a fixed linear section of the quotient. The true diagonal difference is sampled with probability at least $`2^{-b}`$, irrespective of the remaining exterior coordinates. At a nonzero sample $z$, draw uniformly a parity of the physical diagonal cells having inner product one with $z$. This needs a pivot of $z$ and independent bits on the other coordinates. At zero draw a uniform parity. Distinct nonzero vectors over the binary field are independent. Hence any nonmatching sample gives separation one half on the actual pair, whose diagonal difference is nonzero. This gives excess at least $`2^{-b-1}`$. The same probability bound follows by uniform sampling of the full address. The quotient certifies when this succeeds and lets us list all possible diagonal changes when $b$ is logarithmic.

The distinction from the general question matters. Although this does not require seeing a repeated full chord, the diagonal difference itself can have no nonzero translation at all. The [two-list obstruction](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md) still concerns an honest large family. Translation alone does not settle BIAS.

## Controls and scope

* [The sparse shift test](../experiments/translations_of_a_sparse_public_difference.py) and [its direct expansion control](../experiments/checking_translations_of_a_sparse_public_difference.py) are signed at `e01be2c1a`. The tests compare every pair of two-input Boolean functions and 2,669 further leading entries over fields of sizes 2, 3, 4, 9, 25 and 19. The latter use 170 systems, some with two components. All the shift sets match the independently enumerated ones. Over the field of order four a polynomial vanishing on every field element but formally nonzero is rejected against zero. The periods of the quadratic test comprise only the prime subfield.
* At the prime $`2^{61}-1`$ an upper cluster cancels and leaves the leading degree six. The test retains 23 rows despite a maximum digit exponent $`2^{61}-3`$. Another comparison gives a unique shift with a 305-bit exponent. A characteristic-two comparison in degree above $`2^{153}`$ uses a field of order eight. None enumerates the large expansion.
* [The prime-field step](../lean/TheFirstChangingCoefficientOfAPublicTranslation.lean) at `5a41a77bd` checks `FirstTranslation.coefficient` and `FirstTranslation.done` with Lean 4.19 at trust zero. Both use `propext`, `Classical.choice` and `Quot.sound`. They assume a linear action with the indicated invariant subspace and fixed coefficient and establish the affine cut and stopping tests on the entire prime-field span. The instantiation, Wronskian, complexity bounds and circuit application are handwritten. The programs and declarations replayed from a signed archive.

```sh
python3 -B experiments/checking_translations_of_a_sparse_public_difference.py
R=$(pwd)
cd ../math
lake env lean --trust=0 -DwarningAsError=true "$R/lean/TheFirstChangingCoefficientOfAPublicTranslation.lean"
```
