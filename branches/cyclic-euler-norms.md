# The local Euler coefficient as a sparse binary circulant

Iteration 21. From a Boolean formula construct an explicitly sparse binary polynomial $f$ and the factored odd squarefree integer $L$. Multiplication by $f$ modulo $X^L-1$ is a binary circulant of succinct order $L$. Its nullity equals a known multiplier times the number of satisfying words, so its nullity gives the norm-four Euler coefficient from a single integer calculation. A polynomial list of Frobenius shifts of this **one** polynomial also gives an idempotent which is the identity precisely on negative instances. This produces an explicit factored candidate for a negative certificate. One remaining operation, verification of its cyclic modular product, would decide SAT. Expanding its inverse is exponentially expensive even for a contradictory conjunction of unary clauses. These assertions concern the local coefficient; the circulant does not represent the other Euler factors or the individual signs of the original base changes. [Norm-four coefficient and positive local factor](quadratic-cyclotomic-quotient.md)

## CE-CYCLE. Equal multiplicities in a single cyclic group

Use a width-three CNF $F$ on $`n\ge1`$ bits. General circuits first receive uniquely determined gate bits and an output pin, preserving their number of satisfying words. To compare to the original norm-four coefficient keep its literal length and code dimension as separate known scaling parameters. Let $`p_1,\ldots,p_n`$ be the first distinct primes $`7\bmod 8`$. For a primitive $`p_i`$-th root $z$ over the algebraic closure of $`\mathbb F_2`$, use the bit
```math
 B_i(z)=\sum_{a\in Q_i}z^a,\qquad Q_i=\{u^2\bmod p_i:u\ne0\}.
```
Doubling permutes $`Q_i`$ because $2$ is a quadratic residue modulo these primes. Thus $`B_i^2=B_i`$. The values on the two quadratic cosets of primitive roots sum to one, since their sums together give $`\sum_{a=1}^{p_i-1}z^a=1`$. Each bit occurs equally often, $`(p_i-1)/2`$ times. The inactive value $z=1$ is recognized by $`E_i(z)=\sum_{a=0}^{p_i-1}z^a`$. These masks are explicit over the binary field, without evaluating any primitive root. Sieving until $n$ such primes are found takes polynomial time since the fixed-progression prime number theorem gives $`p_n=O(n\log(2n))`$. [Prime number theorem for fixed progressions, Kedlaya, Theorem 5](https://kskedlaya.org/18.785/dirichlet.pdf)

Take a list $`v_0,\ldots,v_{m-1}`$ of the $n$ inactive-coordinate indicators and one violation indicator per clause. A positive literal on $i$ has violation bit $`1+B_i`$ and a negative literal has violation bit $`B_i`$; multiply the at most three violation bits of its clause. A clause with no literals has violation bit one. Every $`v_i`$ is binary on the whole group of roots. To prevent cancellation choose an odd prime $r$ outside the $`p_i`$ with $`d=\mathop{\mathrm{ord}}\nolimits_r(2)\ge m`$. Such an $r$ can be found deterministically with $`r,d=\mathop{\mathrm{poly}}\nolimits(|F|)`$. All excluded primes of order less than $m$ divide $`\prod_{j=1}^{m-1}(2^j-1)`$; the sum of their logarithms is $O(m^2)$. The previously used primes exclude only $`O(n\log(2n))`$ more log mass. The ordinary prime number theorem, or the lower Chebyshev bound for the logarithmic sum of primes, supplies another prime below $`O(m^2+n\log(2n)+1)`$. Sieve and test the powers of two modulo each candidate. Neither primitive-root conjectures nor construction of a prime $`1\bmod\prod_i p_i`$ enter.

Put $`L=r\prod_i p_i`$, $`y=X^{L/r}`$, $`z_i=X^{L/p_i}`$ and $`E_r(y)=\sum_{a=0}^{r-1}y^a`$. In $`\mathbb F_2[X]/(X^L-1)`$ form
```math
   f=E_r(y)+(1+E_r(y))\sum_{i=0}^{m-1} y^i v_i(z_1,\ldots,z_n).
```
Exponents are reduced modulo $L$ and repeated terms cancel. All factors defining an individual $`v_i`$ have polynomially many taps and at most three are multiplied; the tag adds only a further polynomial factor. The expanded tap list is therefore polynomial in the original input. Its addresses need $`O(\log L)`$ bits. CRT identifies $`\mu_L`$ with the product of the indicated local groups by these power projections.

At $y=1$ the value is one. Otherwise $y$ has minimal polynomial of degree $d$ over $`\mathbb F_2`$, so the binary sum of $`1,y,\ldots,y^{m-1}`$ weighted by violations vanishes precisely when every violation vanishes. Consequently
```math
 Z=\deg\gcd(f,X^L-1)
  =(r-1)\prod_i\frac{p_i-1}{2}\,\#F = C\,\#F .
```
The polynomial $X^L-1$ is separable, and all its roots are accounted for. The roots in a single satisfying fiber need not lie in a field of polynomial extension degree; the proof works over the algebraic closure. This is a fixed binary coefficient field and a smooth, fully factored cyclic order. It uses a different encoding of the geometric points from the original cyclotomic scheme.

Let $`A_f`$ be multiplication by $f$ in the monomial basis. Diagonalizing over the algebraic closure, or using elementary polynomial gcds, gives $`\dim\ker A_f=Z`$. Thus the original norm-four coefficient equals $`2^{n_0+c} Z/C`$, with $`n_0`$ the original number of paired bits and $c$ the supplied base-code dimension. The reciprocal norm-four factor is $`(15/16)^{2^{n_0+c} Z/C}`$. Its fixed-precision separation needs just the zero/nonzero nullity test. This deduction is unconditional. The order $L$ itself can be superpolynomial, so dense diagonalization or writing down $`A_f`$ incurs a cost the compiler does not incur.

A recent preprint of Qiu, Cao, Huang, Feng and Gao proves hardness for output-sensitive sparse gcd under a randomized reduction with additional small-output promises, and also studies roots-of-unity detection. Their construction uses a chosen prime field and random compression. The fixed-characteristic, equal-multiplicity and single-tag calculations above are direct; they give no small-gcd guarantee on the positive inputs. Established sparse field encodings also use the binary extension to pack Boolean output coordinates; here powers of a CRT root serve as the tags inside a binary polynomial. [Qiu et al., June 2026, §§2–3](https://arxiv.org/html/2606.12144v1) · [Cheng, Hill and Wan, Theorem 4.2](https://msp.org/obs/2013/1-1/obs-v1-n1-p12-p.pdf)

One implication applies to an exact deterministic algorithm claimed to run in polynomial time in sparse input size plus sparse output size on **all** inputs. Every negative instance has gcd exactly one. Run such an algorithm only to its polynomial bound for this output size. A timeout or a nonconstant output certifies a positive input; an output of one certifies a negative input. This would yield P = NP. This timeout argument does not assume a promise algorithm returns correct answers on instances violating its promise.

## CE-NORM. A short factored inverse candidate on every negative input

Every $`f(\xi)`$ for $`\xi\in\mu_L`$ lies in the small subfield $`\mathbb F_{2^d}`$, including values on invalid tuples: the masks are binary, and the tag alone determines the extension. Define the cyclic product
```math
 P(X)=\prod_{j=0}^{d-1} f(X^{2^j})\pmod{X^L-1}.
```
It takes value zero on the common roots and one everywhere else, because it evaluates to $`f(\xi)^{2^d-1}`$. Separability gives $P^2=P$ in the ring. In particular $`I-P(A_X)`$, where $`A_X`$ is the cyclic shift, is the spectral projector of rank $Z$. Every sparse factor in the displayed product is available by permuting addresses of the *same* taps. The factor list has polynomial total size and is computed in deterministic polynomial time. For $`\#F=0`$, omitting $j=0$ leaves a factored inverse for $f$ which requires no search. For $`\#F>0`$ no inverse exists.

**Conditional criterion for arbitrary SAT.** A deterministic polynomial-time test for equality to one of this product modulo the supplied binomial on all compiled inputs would give P = NP. A polynomially bounded certificate system with deterministic polynomial-time verification accepting exactly those compiled descriptions for which this product is one would give NP = coNP. Conversely, these class collapses give the corresponding procedure or certificates on the typed presentations with their supplied compiler source. Sufficiency applies even to an algorithm given only the numeric tap list, modulus and number of shifts. The test is modular identity. Formal identity before reduction, ordinary random evaluation outside $`\mu_L`$, and independent checking of the sparse factors do not give the stated verdict.

Root sampling illustrates the precision lost in replacing this verification by generic evaluations. Uniformly on $`\mu_L`$ the fraction detecting $`P\ne1`$ is
```math
      \frac ZL=\left(1-\frac1r\right)
        \prod_i\left(1-\frac1{p_i}\right)\frac{\#F}{2^n}.
```
For a single satisfying word this is at most $`2^{-n}`$. The uniform product-space experiment is interpreted here over geometric roots; even exact sampled evaluations do not restore the constant gap of the **normalized** Euler factor. This observation is about that sampling rule, not a lower bound for formula-aware algorithms.

## CE-INVERSE. Exponential separation even on unary clauses

Consider the unsatisfiable formula $`(s)\wedge(\neg s)\wedge\bigwedge_{i=1}^k(\neg x_i)`$. Here all nontrivial checks are unary and each bit occurs at most twice. On the CRT slice choose one fixed primitive tag $`y=\gamma`$, one primitive root representing $s=0$, and for every $`x_i`$ two fixed primitive roots giving bit zero or one. Inactive flags vanish. With the indices of the distinct violation checks, the restriction of $f$ has the form
```math
       c+\sum_{i=1}^k a_i x_i,
```
where $`c,a_1,\ldots,a_k`$ are distinct members of $`1,\gamma,\ldots,\gamma^{m-1}`$ and linearly independent over the binary field. Its inverse on this entire slice is the reciprocal of that scalar.

Partition the $k$ bits into two sets of sizes $u,v$. Row words index distinct partial sums $x$ and column words index distinct sums $y$. The inverse table is the rectangular Cauchy matrix $1/(c+x+y)$. All denominators are nonzero. Any square submatrix on equally many rows and columns is nonsingular by the Cauchy determinant formula: its numerator is the product of the nonzero within-row-list and within-column-list pairwise differences. Equivalently a linear dependence between $j$ columns gives a rational function with at most $j-1$ numerator degree vanishing at $j$ distinct row sums; clearing denominators and inspecting each pole then forces all coefficients zero. Its rank is exactly $`2^{\min(u,v)}`$.

Any single cyclic monomial evaluated on the chosen CRT slice is a product of one-variable functions. Indeed the inverse CRT map writes $X$ as a fixed product of powers of the individual local roots, since each cofactor is invertible modulo the order of its own group. Thus one monomial has matrix rank at most one for every partition. Every expanded inverse, with arbitrary exponent representatives and even arbitrary scalar coefficients in the algebraic closure, requires at least $`2^{\lfloor k/2\rfloor}`$ monomials. The bound also applies to the inverse coefficient in a sparse Bézout identity $U f+V(X^L-1)=1$ since $U$ restricts to that inverse. Every exact sum of functions separated across the same two shores needs at least that many summands. A tree tensor presentation with one leaf per such bit and internal degree at most three has an edge with at least $k/3$ leaves on each side, so its bond dimension there must be at least $`2^{k/3}`$. The tag and fixed bit may be specialized before this argument.

In particular a short expanded inverse would be a genuinely checkable negative certificate: multiply two supplied sparse lists, reduce and compare the polynomial coefficients. The family above rules that certificate out on its own even though its formula has a two-clause refutation and its inverse has the short Frobenius-factor description in CE-NORM. The remaining general proof obligation concerns verifying compressed cyclic multiplication, not locating the factorization. More generally for affine tagged violations any negative instance has $c$ outside the summed column image. On a chosen split with partial image ranks $u,v$, the reciprocal evaluation matrix has rank $`2^{\min(u,v)}`$ after repeated rows and columns are merged, by the identical Cauchy argument. Gaussian elimination on the original affine checks still decides these cases.

## Reproduction

The [checker](../experiments/cyclic_euler_norms.py) constructs the actual cyclic tap lists for 69 examples through genuine three-literal clauses, computes dense binary gcds independently, checks 15 complete circulant matrices by elimination, verifies 13 full Frobenius products against their zero sets, and checks all 28 split ranks of the reciprocal examples on two through eight varying bits over the degree-eighteen tag field. Small dense arithmetic in the checker tests the identities and does not implement a general succinct modular identity algorithm.
