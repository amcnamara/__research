# Boolean descent and primitive-fiber traces for the original CE quotient

Iteration 25. Write $B=X^L+1$, $H=1+f^{2^d-1}$ and let a supplied division-free binary circuit $Q$ satisfy the ordinary identity $BQ=H$ for the actual CE input. An explicit reverse simulation into Boolean circuit IPS has cost polynomial in the *degree* $D=\operatorname{ord}_L(2)$, the source size and the quotient circuit size. The original first-prime conductor necessarily has superpolynomial $D$. A linear trace supported on one active fiber also incurs a large rank, even without multiplication preservation. A first-derivative identity nevertheless gives the full-fiber trace of the genuine quotient by a short binary circuit on the Boolean word. For arbitrary small cyclic circuits the identical trace on one *fixed word* is parity-SAT hard. These facts distinguish proof descent from evaluating an actual quotient on geometric points. [CE input](cyclic-euler-norms.md) · [IPS-to-quotient direction](cyclic-ideal-certificates.md) · [A different cyclic compiler with polynomial-degree splitting field](field-quotient-equivalence.md)

## CD-SECTION. Exact Boolean IPS over the compositum and its binary cost

Let $K=\mathbb F_{2^D}$. Choose a primitive tag $\gamma$ of order $r$. For each variable choose two primitive roots $\alpha_{i,0},\alpha_{i,1}$ of order $p_i$ on which the binary CE residue mask reads zero and one, respectively. Write $c_q=(L/q)^{-1}\bmod q$. The formal section on ordinary Boolean indeterminates is
\[
 T(u)=\gamma^{c_r}\prod_i \big[\alpha_{i,0}^{c_{p_i}}(1+u_i)+\alpha_{i,1}^{c_{p_i}}u_i\big].
\]
On each Boolean word $T^L=1$, $T^{L/r}=\gamma$, and $T^{L/p_i}=\alpha_{i,u_i}$. These equalities have short ideal witnesses in the Boolean axioms $h_i=u_i^2+u_i$. Here are details to absorb all formal reductions, beyond the pointwise equations.

For a one-variable affine interpolation $J(a,b)=a+(a+b)u$ one has
\[
 J(a,b)J(c,e)=J(ac,be)+(a+b)(c+e)(u^2+u).
\]
Repeated squaring and multiplication therefore compute a shared circuit for $J(a,b)^s$ written as $J(a^s,b^s)+h U$, in $O(\log(2+s))$ gates; for products one can keep both original values and a divided difference. Telescope across the factors of $T$ to obtain the discrepancies of $T^L,T^{L/r},T^{L/p_i}$ from their indicated constant or single-variable interpolant, as sums $\sum_i h_i U_i$. This costs polynomial in the printed input. Substitution of these equalities into each explicit one-variable CE mask is again ordinary telescoping. Evaluate the remaining polynomial on $J(\alpha_{i,0},\alpha_{i,1})$ by the same interpolation rule: $E_i$ gives zero and the Boolean residue mask gives $u_i$ modulo the corresponding Boolean axiom, with explicit multipliers. The tag inactive mask gives zero exactly at $\gamma$.

The expanded reduced taps in $f$ may differ from the original expression by powers of $X^L$. Every bounded-width CE clause and tag term has a polynomial expansion. The difference of a term from its reduced exponent is $B$ times a monomial times a geometric sum with a logarithmic-size circuit. Thus this remaining difference after substitution is covered by the already constructed multipliers of $B(T)$. In particular we have division-free circuits $C_B(u,b)$ and $C_f(u,b,y)$ vanishing at zero placeholders and specializing respectively to $B(T)$ and $f(T)$ on $b_i=h_i$, $y_j$ the original clause violations. For the latter, the surviving term before the Boolean corrections is the tagged sum of the original clause violations, with their actual tag indices. This construction charges all exponent and coefficient operations.

Consequently
\[
 C_f(u,b,y)^{2^d-1}+C_B(u,b)Q(T(u))
\]
is an IPS refutation over $K$. At zero placeholders the result vanishes, and substitution of the original axioms yields the formal constant one by the supplied ordinary identity. In the case $Q$ uses only base-field constants, simulating the gates in a binary basis containing one and taking the coefficient of one gives a binary IPS of size $\operatorname{poly}(D,|F|,|Q|)$. The coefficient construction extends to supplied extensions with their representation charged.

Everything can be constructed within that bound even if polynomial-degree compositum presentations use different factored primes. Starting over $\mathbb F_2$, factor each $1+X+\cdots+X^{q-1}$ over the current field and adjoin one irreducible factor's root. The degree of the resulting field is exactly the successive least common multiple of the local orders. A deterministic splitting procedure for the squarefree input is to find the binary fixed space $a^2=a$ in the quotient by linear algebra over $\mathbb F_2$. The CRT identifies this space with the binary idempotents on the factors; a solution outside $\{0,1\}$ splits the polynomial by gcd. Use a quadratic nonresidue exponent to swap the two primitive classes and evaluate the mask to label them. Each intermediate dimension is bounded by the final $D$ times the maximum individual prime during factorization. No uniform polynomial in $\log D$ follows.

## CD-RANK. A superpolynomial compositum for the actual prime choice

Let $P=p_n=O(n\log(2n))$ be the largest of the first $n$ primes $7\bmod 8$. For each exact order $a\mid D$, the number of these primes of order $a$ is at most $a$, since their product divides $2^a-1$, and at most $P/a$, since each equals one modulo $a$. Therefore
\[
       n\le \tau(D)\sqrt P,\qquad
       \log D\ge\left(\frac1{2\log 2}-o(1)\right)
                   \log n\log\log n .
\]
For the last deduction split the prime factors of $D$ at $(\log D)^{1-\epsilon}$ for fixed $\epsilon>0$. The small primes contribute $o(\log D/\log\log D)$ to $\log\tau(D)$ using the crude count by the cutoff and at most $O(\log\log D)$ per prime. For the large primes use $a+1\le2^a$ for their exponents, whose sum is at most $\log D/[(1-\epsilon)\log\log D]$. Let $\epsilon$ decrease to zero and combine with $\log\tau(D)\ge(1/2-o(1))\log n$; already $\log D=\Omega(\log n)$, so $\log\log D\ge (1-o(1))\log\log n$. The lower bound uses the actual CE prefix and allows the tag to increase $D$.

Suppose a nonzero finite-dimensional binary algebra contains an element $T$ with $T^L=1$ and $E_q(T^{L/q})=0$ for every $q\mid L$ prime, including the tag. This requires dimension at least $D$. Indeed the commutative generated algebra $\mathbb F_2[T]$ is a squarefree quotient of $X^L-1$. Each eigenvalue is primitive of order $L$ by the inactive tests, so every occurring irreducible factor has degree $D$. For a $k\times k$ matrix with the same identities its minimal polynomial gives the stronger $k\ge D$. This includes attempts to use nilpotents, products of small fields, and matrix-valued sections specialized at a single Boolean assignment.

Even a linear functional can require large realization. Let $\lambda$ be a binary linear functional on $R=\mathbb F_2[X]/B$ whose scalar extension is supported on a fully active Boolean fiber, and suppose $\lambda\ne0$. In evaluation coordinates write $\lambda(a)=\sum_\xi w_\xi a(\xi)$. Its $L\times L$ Hankel matrix $(\lambda(X^{i+j}))_{0\le i,j<L}$ factors as a Vandermonde matrix times $\operatorname{diag}(w)$ times its transpose. Rank is exactly the number of nonzero weights. The support is stable under binary Frobenius, all its geometric points are primitive of order $L$, and each orbit has size $D$. Hence rank is at least $D$, sharp by tracing one orbit. Any weighted linear state realization $\lambda(X^k)=a^TM^k b$ needs at least that many states. The standard full-fiber functional weighting by the nonzero tag $y$ has exact rank $(r-1)\prod_i(p_i-1)/2$, with the product taken over the individual ratios. This is $\exp(\Theta(n\log n))$ for the actual CE primes and a polynomial-size tag in $n$ (or include the displayed tag factor for arbitrarily many repeated clauses). This prices linear realizations; moments of individual monomials remain cheap.

## CD-TRACE. The genuine quotient has an inexpensive fiber trace

At every cyclic root $\xi$ of a negative instance one has
\[
    Q(\xi)=H'(\xi)/B'(\xi)=\xi f'(\xi)/f(\xi).
\]
Indeed $B'(\xi)=\xi^{-1}$ and $f(\xi)^{2^d-1}=1$. The derivative is of the actual reduced ordinary tap list: after an odd wrap modulo $L$, exponent parity can change. The right side gives a short cyclic representative $Xf'(X) f(X)^{2^d-2}$, without the supplied ordinary quotient. At any root with $f(\xi)\ne0$ the same formula is the first-order formal quotient value of the locally divisible numerator, even on a positive instance.

Let $\lambda_u$ be the sum over all fully active roots with Boolean word $u$, weighted by the nontrivial tag coordinate $y$. For a local coordinate define
\[
 S_{i,b}(k)=\sum_{z\in\mu_{p_i}\setminus\{1\}:B_i(z)=b} z^k .
\]
This is binary by Frobenius and it can be computed as the coefficient at $-k\bmod p_i$ in $(1+E_i)(1+b+B_i)$ modulo $z^{p_i}-1$. Thus dependence on $b$ is affine. At an active tag the denominator $f$ is the explicit violation sum $w_u(y)=\sum_j y^j g_j(u)$ with the actual clause indices; inactive tests are zero. It lies in the polynomial-dimensional tag algebra $A=\mathbb F_2[y]/\Phi_r(y)$, and its pseudoinverse $w_u^{2^d-2}$ is computable there by repeated squaring. On every negative input, and at every nonsatisfying word on any input, this is the usual inverse. Thus one may evaluate $\lambda_u(Q)$ by a binary arithmetic circuit on $u$ of polynomial size. For each surviving monomial $X^e$ of $X f'$, multiply the $n$ affine bits $S_{i,u_i}(e c_{p_i})$. Sum these contributions weighted by $y^{ec_r}$ in $A$, multiply by $yw_u^{2^d-2}$, and apply the tag trace from $A$ to $\mathbb F_2$ (the sum on all primitive tags). All powers reduce at numerical prime sizes. This computes a Boolean function pointwise; IPS requires the off-cube formal identity as well. The valid-quotient trace provides no test that a supplied circuit really computes that quotient.

## CD-FIBER. Arbitrary circuit traces on one fixed word already encode parity-SAT

Use the same $\lambda_u$, fixing $u=0^n$ on every input. A positive-density subset of the CE coordinate primes has at least three binary Frobenius orbits within *each* of its two primitive bit classes. In the fixed Galois field $\mathbb Q(\zeta_{24},\sqrt[3]{2})$, take the Frobenius conjugacy class at 31. Its restriction to the cyclotomic factor is $31\equiv7\bmod24$, and it is trivial on the splitting field of $T^3-2$: $T^3-2$ splits modulo 31 (for instance $2^{10}=1\bmod31$). Every unramified prime in the conjugacy class therefore satisfies the same residue restriction and has $2$ a cubic residue. The index of $\langle2\rangle$ in the square subgroup is then divisible by three, since $3\mid(p-1)/2$. All local orbit lengths are odd since $(p-1)/2$ is odd. The Chebotarev density theorem for this one fixed field and the prime number theorem give a positive limiting proportion within the original prefix. The useful primes can be recognized by testing their actual orders. This use of qualitative density yields a polynomial-time search for $k$ useful primes within $O(k)$ entries of the prefix; no variable-field discriminant estimate is needed. [Chebotarev density theorem, Lenstra](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf)

For each of $k$ useful sites, factor $\Phi_{p_i}$ over the binary field and choose any two irreducible factors in the zero-bit class, identifying that class by reducing $B_i$. The indicator of the roots of a factor is a degree-less-than-$p_i$ binary polynomial by CRT in $\mathbb F_2[z]/(z^{p_i}-1)$. Write $I_{i,0},I_{i,1}$ for the two disjoint indicators. In a cyclic circuit for an arbitrary Boolean CNF $F$ use the hidden bit $I_{i,1}(X^{L/p_i})$, arithmetize its truth predicate, and multiply by all the domain restrictions $I_{i,0}+I_{i,1}$. This division-free binary circuit has polynomial size. Each allowed orbit has odd cardinality, each unused coordinate contributes the odd full size $(p_i-1)/2$ of its fixed zero-bit fiber, and $\sum_{y\ne1}y=1$ on the tag. The weighted sum $\lambda_0$ of this circuit is exactly $`\#F\bmod 2`$. One may generate the conductor using an independent trivial or contradictory placeholder source of the required size: the trace input is an arbitrary circuit on this genuine CE conductor. This does not identify it with that source's unique ordinary quotient.

Thus the general circuit trace subroutine would imply $\oplus\mathrm P\subseteq\mathrm P$, while the genuine quotient's specific first-order trace is already computable from the source alone. Neither conclusion constructs a general binary IPS for the actual conductor at polynomial overhead in the original input. In particular the linear rank bound does not address nonlinear representations that retain off-cube cancellation.

[Finite checker](../experiments/cyclic_quotient_descent.py)
