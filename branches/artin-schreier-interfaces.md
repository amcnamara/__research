# Artin–Schreier traces for joint SAT block agreement

**AS-DECISION.** Let $F=\mathbb F_{2^n}$ be specified by a degree-$n$ irreducible binary polynomial. The boundary is an $n$-bit string $x$ interpreted as a field element. Block $i$ has a private field element $y_i$ and requires
$$
                  y_i^2+y_i=f_i(x)+\beta_i.
$$
The input lists the coefficients and exponents of the $f_i$ and the constants $\beta_i$. These equations compile to 3-CNF of polynomial bit size by modular binary multiplication, repeated squaring and standard Boolean gates, with local gate variables private to their own block. Output constraints may also be added as further blocks using the same boundary. The algorithm assumes this arithmetic presentation or its labelled gate encoding. It makes no claim about recognizing an arbitrary equivalent CNF.

The governing arithmetic observable is the additive character sum
$$
 S(f)=\sum_{x\in F}(-1)^{\operatorname{Tr}_{F/\mathbb F_2}(f(x))}.
$$
For nonconstant $f$ of odd degree $d$, the Weil bound gives $|S(f)|\le(d-1)\sqrt{|F|}$. In geometric terms $S(f)$ is the excess over $|F|+1$ of the number of rational points on the smooth projective Artin–Schreier curve $y^2+y=f(x)$, whose genus is $(d-1)/2$ and which has one rational point over infinity. This is the precise theorem used, with no need to compute the individual Frobenius eigenvalues. **External dependency AS-WEIL, ESTABLISHED**, André Weil, *On Some Exponential Sums*, published May 1948. [Primary paper](https://doi.org/10.1073/pnas.34.5.204)

The image of $y\mapsto y^2+y$ equals the absolute-trace-zero subspace. The inclusion follows by additivity and Frobenius invariance of trace, and equality follows from kernel $\{0,1\}$ and nonzero absolute trace. Consequently the block condition is one trace bit. Replace every term $aX^{2j}$ inside the trace by $a^{1/2}X^j$, combining like terms, until all positive exponents are odd. Remove constants and absorb their traces and $\operatorname{Tr}(\beta_i)$ into the binary target. Form a binary coefficient vector for each normalized polynomial by concatenating the $n$ bits of each nonconstant coefficient. Row-reduce this matrix, rejecting any inconsistent dependent target. Write $r$ for its rank, $f_1,\ldots,f_r$ for a row basis and $b$ for the surviving target. Their coefficient independence is formal. A small-field fallback below handles possible additional identities as functions.

Let $q=2^n$, and $D$ be the maximum normalized degree. Rank zero is settled by the discarded constant tests. Otherwise every nonzero combination $f_\lambda$ of the basis polynomials has odd positive degree $d_\lambda\le D$. Character orthogonality gives the exact boundary count
$$
 N_b=2^{-r}\left(q+\sum_{\lambda\ne0}(-1)^{\lambda\cdot b}S(f_\lambda)\right).
$$
With $B=\sum_{\lambda\ne0}(d_\lambda-1)\le(2^r-1)(D-1)$ it follows that $|N_b-q/2^r|\le 2^{-r}B\sqrt q$. Thus every linearly consistent target occurs if $q>B^2$. For $q\le B^2$ enumerate the field directly. The crude bound $(2^r-1)(D-1)$ can be used without enumerating the combinations. This yields deterministic decision for all $n$ in time polynomial in the bit input length $L$ whenever $D\le L^{O(1)}$ and $r=O(\log L)$. The small-field branch also returns a witness. Each private root is recovered by binary linear algebra. This is a decision based on an explicit error bound around the trivial Fourier coefficient, with exact search where its sign is inconclusive.

The normalized coefficient row space and the required linear functional on it are enough to join further blocks: take the ordinary span of their augmented rows and check the resulting degree/rank hypotheses, paying for the combined rank. The raw shared word can have arbitrarily many bits. The one-block acceptance booleans by themselves do not suffice. As one explicit accepting and rejecting pair take blocks $f_1=X^3,f_2=X^3$ over any $F$ and demand trace outputs $(0,0)$ or $(0,1)$ respectively. Their row dependency distinguishes the two instances. Both individual outputs are attainable whenever $q>4$.

The arithmetic row parameter can stay one when the semantic translation rank of the projected boundary set is full. Take $f=X^3$, $b=0$, and odd $n\ge3$. The polarization of $Q(x)=\operatorname{Tr}(x^3)$ at a shift $u$ is the linear functional $x\mapsto\operatorname{Tr}((u^2+u^{2^{n-1}})x)$. A period of its zero set must be in the radical and have $Q(u)=0$, since this set is the zero fiber of a Boolean function. Squaring the radical equation gives $u^4=u$. For odd $n$ the radical therefore consists of $0$ and $1$, and $Q(1)=1$. The period space is zero on an unbounded sequence of boundary dimensions, although this is a single arithmetic row of degree three. This separates the present certificate from [low semantic Walsh rank](semantic-walsh-rank.md).

## Finding witnesses on subfield lines

**AS-LINE.** Suppose $s\mid n$ and $K=\mathbb F_{2^s}$ has order $Q$ satisfying
$$
      Q>B^2,\qquad Q>\sum_{\lambda\ne0}d_\lambda .
$$
There is a deterministic algorithm taking $\operatorname{poly}(L,Q,2^r,\log D)$ time that constructs one multiplicative line $tK\subseteq F$ attaining **all** consistent $r$-bit outputs. Enumerating and recording the outputs on its $Q$ points yields a common witness table. In particular this is polynomial in input size when $Q$ and $2^r$ are polynomial. No bound on binary weights of the exponents is needed here.

For each $\lambda\ne0$, take the leading coefficient $a_\lambda$ of $f_\lambda$. Find $u\in F$ for which each $\operatorname{Tr}_{F/K}(a_\lambda u)$ is nonzero. These are nonzero $K$-linear functionals by the nondegeneracy of the trace pairing of finite fields. Explicitly, use $u=\sum_j u_je_j$ with $u_j\in K$ and $e_j$ any binary basis of $F$, which also spans $F$ over $K$. Specialize its coefficients one at a time maintaining that each affine function of the unspecialized coefficients is nonzero as a polynomial. Each function rules out at most one choice at a step. Since $Q>2^r-1$ there is always a valid scalar, found by scanning $K$.

For an indeterminate $Z$ form the polynomial with coefficients traced to $K$,
$$
          H_\lambda(Z)=\operatorname{Tr}_{F/K}^{\rm coeff}
                 \bigl(a_\lambda(1+Zu)^{d_\lambda}\bigr).
$$
Its derivative at zero is $\operatorname{Tr}_{F/K}(a_\lambda u)\ne0$ because $d_\lambda$ is odd. Hence it has at most $d_\lambda$ roots in $K$. Find a single $z\in K$ avoiding every such root by direct evaluations, and set $t=1+zu$. For $Y\in K$ use trace transitivity:
$$
 \operatorname{Tr}_{F/\mathbb F_2} f_\lambda(tY)
 =\operatorname{Tr}_{K/\mathbb F_2}
       \left(\sum_j \operatorname{Tr}_{F/K}([X^j]f_\lambda\,t^j)Y^j\right).
$$
The new polynomial has the original odd leading degree since $H_\lambda(z)\ne0$. The same Weil bound over $K$ therefore proves joint surjectivity on $tK$. The set $K$ can be obtained even without a supplied generator: compute the binary nullspace of $v\mapsto v^{2^s}+v$ and enumerate its $Q$ vectors. Evaluate relative traces by summing the $2^s$-Frobenius conjugates, and recover private witnesses from the original equations. Searching possible divisors $s$ of the explicitly represented degree $n$ is polynomial. The promised subfield can exist for unbounded $n$, for example along all sufficiently large multiples of a suitable $s$ for fixed $r,D$.

## Finding witnesses without a subfield

**AS-PRG.** Let $w$ be the largest number of ones in a normalized positive exponent's binary expansion. In any binary basis a monomial $x^j$ is the product of $\operatorname{popcount}(j)$ binary-linear Frobenius images of $x$. Multiplication in $F$ is bilinear. Consequently every scalar $\operatorname{Tr}(f_\lambda(x))$ has Boolean polynomial degree at most $w$. An explicit generator fooling degree-$w$ binary polynomials to error $\epsilon$ in expectation of their sign has seed length $O(w\log n+w2^w\log(1/\epsilon))$, allowing a constant-factor change in error for the sign convention. **External dependency AS-VIOLA, ESTABLISHED**, Emanuele Viola, *The sum of $d$ small-bias generators fools polynomials of degree $d$*, Computational Complexity, 2009, Theorem 2 and its generator corollary. [Primary paper](https://www.cs.columbia.edu/~viola/papers/d.pdf)

If $q\le4B^2$ enumerate $F$. Otherwise every target has uniform density greater than $2^{-r-1}$ (when $B=0$ its density is $2^{-r}$). The Fourier expansion of its indicator has $2^r$ coefficients of magnitude $2^{-r}$. Therefore replacing uniform $x$ by the generator changes its probability by at most $\epsilon$, even though the indicator itself can have much larger degree than $w$. Choose $\epsilon=2^{-r-2}$ and enumerate seeds. A witness for each consistent target must occur. For $D\le L^{O(1)}$, $r=O(\log L)$ and constant $w$, this gives deterministic polynomial-time witness construction for every extension degree, including prime degrees with no useful intermediate field. The ingredients have different roles: the geometric estimate certifies density, and the Boolean generator converts that density into a small explicit set of boundary assignments.

## Deterministic multiplicative probes without any subfield

**AS-POWER.** For fixed coefficient rank $r$, sparse univariate instances have a deterministic polynomial-time witness algorithm for **all** binary extension degrees, even with exponentially large binary-encoded exponents and no density hypothesis. More generally the time is polynomial in $L$ times
$$
             T=\prod_{i=1}^r(1+n s_i),
$$
where $s_i$ counts nonconstant monomials of basis row $i$. The retained basis can consist of original independent rows, keeping the promised sparsities. The zero field element is tested separately.

On $F^\times$ use the ring $F[X]/(X^{q-1}-1)$. The row's absolute trace is represented by $\sum_{j=0}^{n-1}f_i(X)^{2^j}$ with degrees reduced modulo $q-1$. Each term contributes at most $n$ frequencies, computed using modular binary arithmetic. The Boolean target indicator
$$
              I_b(X)=\prod_{i=1}^r\bigl(1+b_i+\operatorname{Tr}(f_i(X))\bigr)
$$
therefore has at most $T$ distinct monomials after collection. If $I_b$ has $t>0$ monomials and $g$ is primitive, their evaluations at $1,g,\ldots,g^{t-1}$ form an invertible Vandermonde matrix: the nodes $g^e$ for distinct residue exponents $e$ are distinct. Thus one of these $t$ inputs has indicator one. Conversely a zero collected polynomial vanishes on every nonzero field element.

Shoup's Theorem 1 implies that for fixed characteristic one can construct in deterministic $\operatorname{poly}(n)$ time a list containing a primitive element in the supplied polynomial-basis representation. In fact his theorem supplies a representative polynomial of degree $O(\log n)$ for $p=2$; trying all polynomials up to the prescribed degree is polynomial. No primitivity certificate or factorization of $q-1$ is required. For each nonzero candidate evaluate the actual row equations at the first $\min(T,q-1)$ powers, returning a successful $x$ and its private roots. The $T$ monomials need not be materialized. **External dependency AS-SHOUP, ESTABLISHED**, Victor Shoup, *Searching for Primitive Roots in Finite Fields*, Mathematics of Computation 58, 1992, Theorem 1. [Primary paper](https://shoup.net/papers/primroots.pdf)

When $D$ is polynomial, the same argument gives polynomial search with any $O(\log L)$ independent *linear* trace requirements and only a fixed number of independent rows modulo the linear ones. To see this, solve the linear requirements by Gaussian elimination, giving an affine solution space $a+U$ of codimension $\ell$. There is an explicitly computable surjective linearized parametrization $a+\Psi(Y)$ with image $a+U$ and ordinary degree at most $2^\ell$. Build it one independent constraint at a time. If the new homogeneous coordinate on the current parameter is $\operatorname{Tr}(cY)$ with $c\ne0$, the map $Y\mapsto c^{-1}(Y^2+Y)$ is onto its kernel. Compose the current homogeneous parametrization with this map and continue. A single origin $a$ satisfying all affine linear requirements supplies the constants. The pullback of each remaining polynomial has degree at most $D2^\ell$, so its dense coefficient array is polynomial in $L$. Running AS-POWER on the fixed number of residual rows finds a parameter witness without depending on the binary weights of the original exponents. Linear combinations of basis rows of degree one are identified by taking the nullspace of the higher-degree coefficient projection.

**AS-FLAT.** There is also a deterministic $O(\sqrt q\, (2^r-1)D)\operatorname{poly}(L)$ field-point search bound with arbitrary row rank and no subfield. After eliminating all degree-one combinations, let $H$ be their affine solution space and let $r'$ be the number of remaining basis rows, chosen complementary to the degree-one subspace. Every nonzero combination of those rows has odd degree $d_\lambda\ge3$. For any affine binary flat $a+V\subseteq H$, Fourier expansion of its indicator and trace duality give
$$
 \sum_{x\in a+V}(-1)^{\operatorname{Tr}(f_\lambda(x))}
 =\frac{|V|}{q}\sum_{\alpha\in V^\perp}
 (-1)^{\operatorname{Tr}(\alpha a)}\,S(f_\lambda+\alpha X).
$$
Adding $\alpha X$ leaves $d_\lambda$ unchanged. Summing the individual Weil bounds and using $|V||V^\perp|=q$ gives absolute value at most $(d_\lambda-1)\sqrt q$. Consequently every residual target occurs on every such flat of size larger than $B'\sqrt q$, where $B'=\sum_{\lambda\ne0}(d_\lambda-1)$. If $r'=0$ use the linear witness. Otherwise enumerate any affine subflat of $H$ at the smallest power-of-two size exceeding $B'\sqrt q$, or all of $H$ if it is smaller. This visits at most $2B'\sqrt q$ points. The simple bound $(2^{r'}-1)(D-1)$ suffices without enumerating combinations. This is a search bound improving on scanning all $q$ elements when $B'\ll\sqrt q$.

**AS-COORD.** A common permutation-power coordinate exposes further polynomial witness cases with growing rank and unbounded binary weights of the input degrees. For a positive exponent $d$ coprime to $q-1$, use $Y=X^d$ and substitute its inverse exponent in every row. This permutes the entire field, fixing zero. Positive exponents can be reduced to their representatives in $\{1,\ldots,q-1\}$. Repeated Frobenius rotation of an exponent within a binary cyclotomic orbit is allowed inside an absolute trace if its coefficient is adjusted by the inverse Frobenius. If the orbit has length $h<n$, a combined coefficient $a$ on an orbit representative can vanish as a trace functional: since $X^j$ lies in $\mathbb F_{2^h}$ for that representative $j$, replace $a$ by its relative trace to $\mathbb F_{2^h}$ when testing whether its contribution is zero. To rewrite this coefficient inside an absolute trace on $F$, lift the relative trace back using any binary-linear section of the surjective relative trace. This correctly deals also with the exponent $q-1$, whose values are zero and one. The canonical coefficient arrays identify all linear dependencies as functions: the absolute trace expansion of an orbit representative occupies precisely that orbit on $F^\times$, with coefficient given by the relative trace and its conjugates. The constant and the $q-1$ term are distinguished at zero.

If some permutation-power coordinate makes a genuinely nonconstant linear row combination, at least one original support exponent $d$ becomes a power of two modulo $q-1$. Thus $d$ is coprime to $q-1$, and choosing $Y=X^d$ differs from the successful coordinate only by a common field Frobenius. Trying the at most input-many candidate exponents therefore catches any such linearization. Per coordinate, a common Frobenius on the input can be transferred to coefficients so that each trace orbit uses the same chosen representatives. Use Gaussian elimination if all transformed rows become linear. AS-POWER with the preceding linear-elimination step also applies when the recognized transformed degree and rank bounds hold. The transformation and inversion use only arithmetic on $O(n)$-bit exponents.

The sparsity of a fiber indicator can genuinely exceed every polynomial even when a power coordinate yields a direct solution. Choose $\theta$ of field degree $n$, $1\le r<n$, and rows $f_i=\theta^iX^d$ for $0\le i<r$ with $\gcd(d,q-1)=1$. For $d=1$ and any target, the coefficient of the multiplicative frequency $\sum_{j\in J}2^j$ for each $r$-element subset $J\subseteq\{0,\ldots,n-1\}$ is
$$
                  \det\big((\theta^{2^j})^i\big)_{0\le i<r,\ j\in J}.
$$
To reach weight $r$ all $r$ factors must supply distinct binary digits. Any repeated pair can be replaced by the next digit cyclically modulo $2^n-1$, decreasing the number of summands. Since $r<n$ no wrap-around all-ones representative can introduce a new weight-$r$ frequency. The coefficient is therefore the indicated determinant in characteristic two, and it is nonzero by the distinct Frobenius conjugates of $\theta$. A permutation power $d$ merely permutes all residue frequencies. Hence each indicator has at least $\binom nr$ of them. For prime $n$ and $d=2^{\lfloor\log_2 n\rfloor}-1$, the degree is at most $n$ and coprime to $2^n-1$, its binary weight grows, and $F$ has no proper intermediate field other than $\mathbb F_2$. Taking $r=\lfloor\log_2 n\rfloor$ gives a superpolynomial frequency count on this family. Nonetheless all targets have explicit witnesses from linear algebra in the coordinate $Y=X^d$. This lower bound concerns the indicator's frequency expansion; it does not imply a matching lower bound on the position of the first successful probe.

## Mixed polynomials in many shared field words

**AS-MIXED.** Let $X=(X_1,\ldots,X_m)\in F^m$ be shared among the blocks and allow explicitly listed multivariate monomials of total degree at most $D$. Inside each trace halve every monomial whose exponents are all even, taking the square root of its coefficient, and combine like terms until this no longer applies. Remove constants and row-reduce as before. For
$$
   |F|>D(2^r-1),\qquad
   |F|>\big((D-1)(2^r-1)\big)^2,
$$
every consistent target occurs, independently of $m$. A common affine $F$-line on which all targets occur can be found deterministically in time polynomial in $L,D,2^r$. It can then be reduced to an explicitly enumerable witness table using AS-LINE's subfield condition with the degrees of the actual restrictions. Alternatively AS-PRG gives witnesses if the original monomials have bounded sum of the binary weights of their exponents. The latter hypothesis bounds Boolean degree under every affine line restriction. The small-field exhaustive fallback of AS-DECISION applies to a single shared field word and does not give a polynomial algorithm for arbitrary $m$.

For each nonzero row combination let $d$ be its total degree and $H_d$ its homogeneous degree-$d$ part. When $d$ is odd, require a direction vector $v\in F^m$ with $H_d(v)\ne0$. When $d$ is even choose any nonzero formal partial derivative of $H_d$ and require this derivative to be nonzero at $v$. Such a partial exists because every surviving monomial has an odd exponent in some coordinate, and differentiation in a fixed coordinate does not merge distinct monomials. Choose $v$ by specializing coordinates successively while preserving formal nonvanishing of every listed polynomial. A nonzero polynomial of total degree at most $D$ rules out at most $D$ possible scalar specializations, by considering one nonzero coefficient polynomial in that coordinate after treating the remaining variables as indeterminates. Sparse monomials can be collected after each specialization. The first displayed inequality ensures there is a common acceptable scalar at every step. It suffices to try $D(2^r-1)+1$ distinct scalars, even if $|F|$ is exponentially large.

Restrict $X=a+vY$. In the odd case the $Y^d$ coefficient is nonzero and survives univariate trace reduction. In the even case the coefficient of $Y^{d-1}$ before reduction is
$$
      H_{d-1}(v)+\sum_j a_j(\partial_j H_d)(v).
$$
It is a nonconstant affine function of $a$. For $d\ge4$ no even power of $Y$ in the restriction can reduce to $Y^{d-1}$, because $2(d-1)>d$. For $d=2$ the folding of $Y^2$ adds $H_2(v)^{1/2}$, independent of $a$. Choose a common $a$ avoiding all these affine zero sets by the same specialization argument. Each row combination now has positive odd reduced degree at most $D$. Computing the restricted polynomials only requires multiplication of univariate polynomials of degree at most $D$, even for a monomial spread across many different words. The second displayed inequality and the one-variable theorem give every target on this line. In the tower case the smaller witness table lies on $a+vtK$.

## The input degree is a real cost

A sparse binary exponent can be exponentially larger than its description. For $n\ge4$, the odd exponents $3$ and $1+2^{n-1}$ are distinct, but
$$
 \operatorname{Tr}\bigl(x^{1+2^{n-1}}\bigr)
  =\operatorname{Tr}\bigl((x^{1+2^{n-1}})^2\bigr)
  =\operatorname{Tr}(x^3)
$$
for every $x\in F$. Opposite requested bits are impossible although the two normalized coefficient rows are formally independent and the field grows without bound. Frobenius-orbit reduction modulo $2^n-1$ detects this particular collision. Even after true nonconstancy is checked, the single sparse monomial $aX^{2^n-1}$ with $\operatorname{Tr}(a)=1$ has zero output only at $x=0$, a density of $2^{-n}$. Thus sparse encoding length or formal row independence alone cannot replace the degree in the density argument. With arbitrary many rows the private-block format can also express every 3-CNF: encode each variable as a coordinate trace of $x$, and make one output zero for the product of the three affine violation bits of each clause. Each coordinate trace has $n$ monomials when expanded in the Frobenius powers, and the product has at most $(n+1)^3$ terms before collecting. Multiply that product by any trace-one element before using it as $f_i$, so its trace is exactly the violation bit. Binary exponents and coefficients have polynomial description size. This encoding can have large ordinary degree and linear combined rank. The arithmetic transfer supplies neither hypothesis on general CNF.

The [finite checker](../experiments/artin_schreier_interfaces.py) evaluated 4,504 full-field boundary assignments across 52 independent systems and checked their 246 Fourier count bounds. It constructed 20 subfield lines in degree-eight and degree-twelve fields, found all 60 prescribed outputs on them, and verified the private equations. It also checked the sparse 3-clause encoding on 1,024 assignments and the Frobenius-alias example on all elements of six fields. Twelve multivariate tests produced common lines realizing all 48 target fibers, including the even-degree and quadratic-fold cases. The generator corollary uses Viola's theorem and was not reimplemented.

The subfield-free extensions were checked on 272 sparse indicator targets and 96 affine character sums in degrees three through eight. The sequential linearized maps had exactly the directly enumerated solution images. In prime extension degrees five and seven, all 28 target cases checked the binomial frequency lower bound and the inverse-power witness. The finite tests identify a primitive element by trial; the large-field running time uses Shoup's candidate list.
