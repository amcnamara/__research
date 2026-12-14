# Identity, trace and coefficients in the actual cyclotomic padding

Let $`p_i`$ be the successive primes congruent to seven modulo eight and $`d_i=\mathop{\mathrm{ord}}\nolimits_{p_i}(2)`$. PA-PRIMES compares the *proof systems* with one irreducible degree-$`d_i`$ auxiliary equation per site and with one equation per maximal prime power in $`D=\mathop{\mathrm{lcm}}\nolimits_i d_i`$. Their quotient algebras differ. The former contains relative embedding choices whenever factors have a common subfield. The latter is the single field of size $2^D$. These differences have computational consequences for arbitrary circuits on the actual sequence. Neither quotient identity test is needed for ordinary randomized PIT on the displayed padded IPS identities. [Padding and its proof-system equivalences](cyclotomic-ips-padding.md)

## FT-PHASE. Hard zero testing with one irreducible field per site

Write $`R=\bigotimes_i E_i`$ over $`\mathbb F_2`$, where $`E_i=\mathbb F_2[Z_i]/D_i(Z_i)`$ for any chosen irreducible factor $`D_i`$ of $`\Phi_{p_i}`$. It is coNP-hard to decide whether a division-free binary circuit is zero in $R$, even if its output is an idempotent. Computing its regular trace, the binary trace of multiplication by the circuit value, is $`\oplus\mathrm P`$-hard on this same family. On the restricted idempotent formulas constructed below the zero problem is coNP-complete.

A positive density of indices have $`3\mid d_i`$. For a proof use the fixed Galois field $`\mathbb Q(\zeta_{24},\sqrt[3]{2})`$ and the Frobenius conjugacy class at the unramified prime 7. Its cyclotomic restriction gives $`p\equiv7\bmod24`$. Modulo 7 the nonzero cubes are $`\pm1`$, so $X^3-2$ is irreducible there. Every prime in the chosen class thus has $`p\equiv1\bmod3`$ and 2 a noncube, whence $`3\mid\mathop{\mathrm{ord}}\nolimits_p(2)`$. Chebotarev in this single fixed field and the prime number theorem give positive limiting proportion in the prescribed sequence. Trial order tests locate $k$ such sites within $O(k)$ entries. This uses the Frobenius class at **7**; the earlier CD-FIBER proof used 31 and multiple irreducible factors *within* one coordinate. [Chebotarev density theorem](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf) · [Earlier full-fiber trace](cyclic-quotient-descent.md)

Use the first site as reference and $k$ other useful sites. In each field find a root of $U^3+U+1$; call them $`\alpha`$ and $`\beta_i`$. To construct the root deterministically, solve $x^8=x$ over $`\mathbb F_2`$ in the polynomial basis, then try its eight values. Thus each is an explicit binary polynomial of individual degree $`\lt d_i`$. Put
```math
 I_{i,j}=1+(\beta_i+\alpha^{2^j})^7,\qquad j=0,1,2.
```
The finite étale tensor splits over an algebraic closure as a product indexed by the separate choices of the roots of all $`D_i`$. On any such tuple exactly one $`I_{i,j}`$ equals one, labeling the embedding of the local $`\mathbb F_8`$ relative to the reference. Conditional on the reference, every vector of labels occurs. These binary-valued functions are idempotents already in $R$.

Arithmetize the CNF truth function $F$ on $`I_{i,1}`$, and multiply by $`\prod_i(I_{i,0}+I_{i,1})`$. At each surviving tuple the labels zero and one encode a Boolean input. The polynomial-size circuit is nonzero exactly when $F$ is satisfiable. On this restricted syntax the labels form a polynomial witness to nonzero. For any specific Boolean word the number of geometric tuples realizing it is
```math
 d_{\rm ref}\prod_{i\ {\rm selected}}(d_i/3)
       \prod_{j\ {\rm unused}}d_j .
```
Every factor is odd, since $2$ is a square modulo $`p\equiv7\bmod8`$ and $(p-1)/2$ is odd. The regular trace is the sum of the values on these tuples by scalar extension of the diagonal multiplication representation. It therefore gives $`\#F\bmod2`$. A single normalized field admits only the idempotents zero and one, so the phase construction uses a genuine feature of the original tensor algebra.

## FT-ORDERS. Many independent axes on the prescribed prime list

For large $X$, at least $`\Omega(X/\log X)`$ primes $`p\le X`$, $`p\equiv7\bmod8`$, have a prime $`q>X^{11/20}`$ dividing $`\mathop{\mathrm{ord}}\nolimits_p(2)`$. There are $`\Omega(X^{11/20}/\log X)`$ **distinct** such $q$. Consequently
```math
 \log\mathop{\mathrm{lcm}}\nolimits_{p\le X,\;p\equiv7\ (8)}\mathop{\mathrm{ord}}\nolimits_p(2)
        =\Omega(X^{11/20}).
```
This strengthens the compositum dimension estimate used in CD-RANK, and gives polynomially many separately usable normalized axes. The proof is a fixed-progression version of the logarithmic shifted-prime divisor argument. [Bombieri, On the large sieve](https://doi.org/10.1112/S0025579300005313) · [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708)

Indeed $`\sum_{p\le X,\;p\equiv7(8)}\log(p-1)=(1+o(1))X/4`$. Expand $`\log(p-1)=\sum_{q^a\mid p-1}\log q`$ with $q$ prime. The first power of $2$ costs $`O(X/\log X)`$ and no higher power of two occurs. All terms with $`a\ge2`$ together cost $o(X)$. For $`q^a\le\sqrt X`$ the Brun–Titchmarsh bound on the class $`1\bmod q^a`$, even dropping the condition mod eight, costs $`O(X/\log X)\sum_{a\ge2,q}\log q/\varphi(q^a)=O(X/\log X)`$. For larger $q^a$ the number of multiples of $q^a$ up to $X$ is at most $X/q^a$; summability of $`\sum_{a\ge2,q}\log q/q^a`$ makes the tail $o(X)$.

For odd primes $q$ set $`a_q=7\bmod8`$, $`a_q=1\bmod q`$ by CRT. Choose $`Q=\sqrt X/[8(\log X)^B]`$ with $B$ sufficiently large. The Bombieri–Vinogradov theorem for reduced residue classes, in its prime-counting form with total error $`O(X/(\log X)^3)`$, applies to the distinct moduli $8q$ up to $8Q$. Weighting by $`\log q`$ and using $`\sum_{q\le u}\log q/(q-1)=\log u+O(1)`$, the $`q\le Q`$ first-power contribution is at most $(1/2+o(1))X/4$. For $`Q\lt q\le X^\theta`$, $`\theta=11/20`$, Brun–Titchmarsh bounds the contribution by
```math
 \frac X4\sum_{Q\lt q\le X^\theta}
        \frac{2\log q}{(q-1)\log(X/(8q))}
 =\frac X4\left(2\log\frac{1/2}{1-\theta}+o(1)\right)
```
as an upper bound, with partial summation for the equality on the right. The midrange constant is $`2\log(10/9)<0.211`$. A positive fraction of the original sum remains from $`q>X^\theta`$. Each $p$ contributes at most $`\log X`$ to that sum.

For any such $p$ where its large $q$ fails to divide $`d_p`$, one has $`d_p\le(p-1)/q\lt X^{1-\theta}`$. All these exceptional $p$ divide $`\prod_{j\le X^{1-\theta}}(2^j-1)`$, whose logarithm is $`O(X^{2(1-\theta)})=O(X^{0.9})`$. Discarding them still leaves $`\Omega(X/\log X)`$ primes. A given $q$ accounts for at most $`X/q\lt X^{1-\theta}`$ of them, proving the distinct-factor bound. Moreover $`q^2>X`$, so every such $q$ is itself the maximal $q$-power occurring in this prefix. Enumerating primes, trial factoring their orders and selecting independent coordinates takes polynomial time in $X$. To obtain $k$ coordinates one may double $X$ until $k$ are present; even $X=O((k+1)^2)$ suffices asymptotically. No conjecture about primitive roots or varying-field Chebotarev is needed.

## FT-BIT. A hard coordinate inside one normalized field

Let $K$ be the tensor of one polynomial-basis field of degree $`e_j`$ for each distinct maximal prime power $`e_j\mid D`$. These degrees are mutually coprime, so $K$ is a field of degree $D$. Even the **all-zero power-basis coordinate** of a division-free circuit in $K$ is $`\oplus\mathrm P`$-hard. The same holds for the ordinary absolute field trace to $`\mathbb F_2`$. The hard outputs below are all nonzero, hence all have binary norm one. These two readouts have a different complexity requirement from testing equality of the whole field element.

Start with a bounded-width CNF where each variable occurs at most three times. Arbitrary formulas reduce parsimoniously to this form by unique gate extensions followed by one bit per literal occurrence with a cycle of successive implications enforcing equality. One can take nonempty clauses, and a trivially false exceptional input can be sent to $`x\wedge\neg x`$. Arithmetize clause truth as one plus the product of the affine indicators for all its literals being false. Their product $A$ is a polynomial of individual degrees at most three. Every clause polynomial is formally nonzero, and so is their product, including for logically contradictory inputs.

Use FT-ORDERS to select one normalized axis of degree $`q>6`$ for each variable. Write $`t_i`$ for its residue generator. The powers $`1,t_i,t_i^2,t_i^3`$ are independent. On each axis prescribe a binary linear functional $`\mu_i`$ by
```math
                 \mu_i(1)=0,\qquad
                 \mu_i(t_i)=\mu_i(t_i^2)=\mu_i(t_i^3)=1
```
and extend it arbitrarily to the full power basis. On the indicated degree range this is evaluation at zero plus evaluation at one. Therefore
```math
    (\bigotimes_i\mu_i)A(t_1,\ldots,t_k)
                 =\sum_{b\in\{0,1\}^k}F(b)=\#F\bmod2 .
```
Each desired field equation can be constructed within its local polynomial dimension as in PA-PRIMES, by finding the degree-$`q`$ subfield of any applicable original site and taking the minimal polynomial of a generator. The reductions also work with any supplied irreducible polynomial of the stated degree. All unselected axes are left constant.

Let $`b_i`$ be the functional extracting the constant coordinate in the local power basis, or instead its absolute trace. In either case it is nonzero. The map $`u\mapsto[x\mapsto b_i(ux)]`$ is an isomorphism from the field onto its binary dual: if $`u\ne0`$ then multiplication by $u$ is onto. Solve a local linear system to find $`u_i\ne0`$ giving $`\mu_i`$. Output the circuit $`(\prod_i u_i)A(t_1,\ldots,t_k)`$. The constant-coordinate functional on the full tensor is the product of the local coordinate functionals. The field trace on the tensor is likewise their product for local traces, by the trace of tensor products of multiplication matrices and linearity. On unused axes both functionals take one to one because all degrees are odd. This proves both reductions, with binary constants and polynomial local synthesis. The element $`A(t_1,\ldots,t_k)`$ is nonzero by the independent tensor power basis and its per-axis degree bound. The factors $`u_i`$ are invertible. Thus a black box testing the single output for zero, or returning its binary norm, has the same answer on every instance of this construction.

There is also a version without any modular reduction of the output polynomial. Multiply $A$ by $`\prod_i(1+t_i+t_i^2)`$ and read the coefficient of $`\prod_i t_i^3`$. Each local power with degree one, two or three maps to one, and the power of degree zero maps to zero under this shifted coefficient. Every output degree is at most five at every site, strictly below the selected local degree. Thus a single basis coefficient can be hard even when ordinary polynomial PIT suffices for whole-field equality on the same syntax.

## FT-FROB. A randomized equality test with unbounded Frobenius reuse

For either quotient algebra, a reduced representative of individual degree less than its corresponding univariate modulus is unique. When the circuit's syntactic individual degrees are below those bounds, ordinary randomized multivariate PIT applies directly. There is also a positive test for circuits allowing arbitrary DAG reuse and arbitrarily many explicitly printed squaring gates, provided the inputs to every *other multiplication* have disjoint auxiliary-variable supports. Additions are unrestricted. This condition is polynomially recognizable.

Construct a circuit for the reduced representative. For each demanded pair $(v,k)$ compute the reduced representative of the value at gate $v$ raised to $2^k$. For a squaring gate demand $`(\mathop{\mathrm{child}}\nolimits,k+1)`$, at an addition keep $k$ at both children, and at a disjoint-support product multiply the results with the same $k$. At a leaf $`Z_i`$ compute $`Z_i^{2^k}\bmod D_i`$ (or the normalized local equation) by $k$ dense univariate modular squarings. Constants are fixed. Starting at $`(\mathop{\mathrm{out}}\nolimits,0)`$ gives $`k\le s`$ for $s$ input gates, so memoization creates at most $O(s^2)$ pairs. Distinct supports at the nonsquare products maintain all individual degree bounds; sums preserve them too. The result is one ordinary polynomial circuit of polynomial size for the actual reduced representative. Its total degree is bounded by the sum of the local degrees. Evaluate at independent random points in a binary extension with more than twice that sum elements for error at most $1/2$, then repeat as needed. This is evaluation of a constructed *polynomial representative*. Literal rational specialization of a defining irreducible polynomial, or mapping the whole normalized field into an extension of smaller degree, cannot preserve its field equations.

For unrestricted circuits, a single reduced coordinate or zero testing is in deterministic polynomial space. Recursively evaluate any required output coefficient, enumerating pairs of input basis indices at products and using products of the explicit local structure constants. Each recursion frame holds polynomially many bits for indices, a gate identifier and accumulators; depth is at most the gate count. Loop over all output indices for equality. This prices storage, not polynomial time. The coNP lower bound in FT-PHASE applies to the original tensor of possibly overlapping fields. The parity lower bound in FT-BIT applies to a linear readout from one normalized field. The complexity of unrestricted **whole-element zero testing in the normalized field** stays open here. A polynomial algorithm for that task alone would not yet construct binary source IPS certificates or descend arbitrary coefficient circuits.

The finite checker tested 432 relative-embedding assignments on the cubic subfields associated with the actual primes 7, 79 and 103, and 82 constant-coordinate and absolute-trace outputs in the normalized tensor of degrees 5, 7 and 11. Every tested field output was nonzero. At the prefix through 10,000 it found 308 site primes, 128 distinct order factors above the stated cutoff, and a 1,474-bit lcm. These numerical checks illustrate the construction; the asymptotic prime estimate uses the two sieve theorems above. [Checker](../experiments/cyclotomic_field_tests.py)
