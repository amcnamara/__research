# A quadratic character governs the cube-root value of the actual CE remainder

For the first CE primes \(p_i=7\bmod8\), any admissible tag \(r\ne3\), and \(L=r\prod_i p_i\), let \(R_F\) be the ordinary canonical remainder of the original CE numerator modulo \(1+X^L\). For either primitive cube root \(\omega\in\mathbb F_4\), there is a bit \(c(r)\) depending on the conductor alone such that
```math
 R_F(\omega)=(1+\omega^L)c(r)(\#F\bmod2).
```
The bit is an odd quadratic Dirichlet character in additive notation, with conductor dividing \(3\prod_i p_i\). All singleton words give the same scalar and every even satisfying set gives zero. At order nine a polynomially generated choice of genuine quadratic-mask primes instead gives an invertible convolution on the word cube. [Original CE compiler](cyclic-euler-norms.md) · [Actual remainder coefficients](cyclic-coefficient-probes.md) · [Other disjoint two-tap products](disjoint-crt-carries.md)

## WM-THREE. Word differences remove a quadratic coordinate

For \(p_i\nmid t\) let \(\ell_i(t)=0,1\) record whether \(t\) is a quadratic residue or nonresidue. On the canonical exponent \(e\), a singleton CE word has local coefficient one if \(p_i\mid e\) or \(\ell_i(e)=w_i\). Here \(w_i\) is the source word translated by the known Legendre bit of the CRT cofactor. Indeed the local address is \(e(L/p_i)^{-1}\bmod p_i\), and both local projectors contain zero. The tag imposes \(r\nmid e\). The actual singleton remainder has the sum of these allowed powers over \(0\le e<L\). We first use ordinary exponent signs. Returning to source labels translates the word function.

For a subset \(I\) of sites put \(M=\prod_{i\in I}p_i\) and \(A_w(e)=\prod_{i\in I}1_{\{p_i\mid e\ {\rm or}\ \ell_i(e)=w_i\}}\). At a scalar \(\alpha\) of odd order \(m>1\) coprime to the full conductor define
\[
 T_I(w;\alpha)=\frac{\sum_{e=0}^{M-1}A_w(e)\alpha^e}{1+\alpha^M},
 \qquad T_\emptyset(\alpha)=\frac1{1+\alpha}.
\]
Work in characteristic two. Write \(\Delta_h T(w)=T(w)+T(w+h)\). For \(i\in I\), put \(J=I\setminus\{i\}\). Summing the two words differing at \(i\) imposes \(p_i\nmid e\). If this condition is dropped the remaining coefficients have period \(\prod_{j\in J}p_j\). Summing the \(p_i\) geometric blocks and dividing by \(1+\alpha^M\) gives \(T_J(w_J;\alpha)\). The excluded multiples \(e=p_it\) give the other term in
\[
 \Delta_i T_I(w;\alpha)=T_J(w_J;\alpha)+T_J(w_J+\ell_J(p_i);\alpha^{p_i}). \tag{1}
\]
The same removal of multiples gives the normalized tagged word weight
\[
 W_r(w;\alpha)=\frac{R_{\{w\}}(\alpha)}{1+\alpha^L}
 =T_I(w;\alpha)+T_I(w+\ell_I(r);\alpha^r). \tag{2}
\]
When \(r=3\) the cube roots lie on the cyclic grid, outside the off-root assertion.

Put \(\epsilon(t)=1_{t\equiv-1\bmod3}\). Since all site primes are three modulo four, reflecting \(e\mapsto M-e\) flips every nonzero quadratic sign. The coefficient at zero is always one. Separating it gives
\[
 T_I(w;\omega^{-1})=1+T_I(w+\mathbf1;\omega).
\]
With \(h_J(t)=\ell_J(t)+\epsilon(t)\mathbf1\), equation (1) yields
\[
 \Delta_i T_I(w;\omega)=\epsilon(p_i)+\Delta_{h_J(p_i)}T_J(w_J;\omega). \tag{3}
\]
Induct on the number of sites starting with the constant empty function. All first differences in (3) are **constant binary bits**. Hence \(T_I(w;\omega)=a_I+\sum_i v_i(I)w_i\), with \(a_I\in\mathbb F_4,\ v_i(I)\in\mathbb F_2\), and
\[
 v_i(I)=\epsilon(p_i)+\sum_{j\in J}[\ell_j(p_i)+\epsilon(p_i)]v_j(J).
\]
The unknown affine constant cancels in (2). The normalized tagged word weight is independent of \(w\) and equals
\[
 c_I(r),\qquad c_I(t)=\epsilon(t)+\sum_{j\in I}[\ell_j(t)+\epsilon(t)]v_j(I).
\]
Since \(c_I(-1)=1\), the multiplicative character \((-1)^{c_I(t)}\) is odd and nonprincipal. Linearity in the satisfying truth table gives the opening identity. A supplied affine set of positive dimension gives zero. For a supplied disjoint union of subcubes, only the parity of singleton pieces enters.

The slopes can be found in \(O(2^n n^2)\) binary operations after computing the Legendre bits. Equivalently expand the recursion over simple directed paths from the tag, with edge \(t\to p_j\) of weight \(\ell_j(t)+\epsilon(t)\), and allow termination with weight \(\epsilon(t)\) at each vertex. The address space on the actual prefix is \(\exp(\Theta(n\log n))\). The \(n\) slopes per arity also form nonuniform polynomial advice for all singleton words and tags on the prescribed prefix. A uniform polynomial algorithm for this vector on the mixed prefix remains open.

A deterministic compiler variant takes the first \(n\) primes \(7\bmod24\). Then \(\epsilon(p_i)=0\) and all slopes vanish by (3). Use an admissible tag \(r\equiv2\bmod3\). The fixed-progression prime number theorem supplies it by a polynomial sieve: all primes of order of two less than the required \(m_0\) divide \(\prod_{j<m_0}(2^j-1)\), with total logarithmic mass \(O(m_0^2)\). The original CE local indicators, address rules and tag construction apply. Here \(c_I(r)=1\) at every arity. The off-root value is unconditionally parity-P complete and its exact value on any singleton is \(1+\omega^L\).

## WM-TAGS. At most n+1 admissible tags recover parity on the original variable primes

Associate to \(t\) its binary profile \((\epsilon(t),\ell_1(t),\ldots,\ell_n(t))\). Under GRH for Dirichlet characters one can construct at most \(n+1\) admissible tags whose profiles sum to that of \(-1\), in deterministic polynomial time. Indeed the profiles of the admissible primes in a polynomial range span the whole space. A proper span would give a nonzero binary combination of the \(n+1\) independent quadratic characters trivial on every surviving prime. Independence follows from CRT, including the separate modulus three.

For each nonprincipal such \(\chi\) modulo \(D=3\prod_i p_i\), the uniform GRH prime-sum estimate with logarithmic weights is \(O(\sqrt{x}\log^2(Dx))\), after removal of the proper prime powers at cost \(O(\sqrt x\log^2 x)\). Thus primes with negative character have logarithmic mass \(x/2+o(x)\), uniformly for \(x=C(m_0+\log(2D)+2)^8\) and sufficiently large absolute \(C\). Discard the coordinate primes, 2, 3, and the primes with order of two below \(m_0\), costing \(O(\log D+m_0^2+1)\). Sieve and solve for the target by binary linear algebra. A doubling search until full rank avoids needing the effective constant in advance. [Uniform GRH estimates, Montgomery–Vaughan](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf) · [Project’s provisional AZ-DIR dependency](cyclotomic-sign-density.md)

Summing the normalized evaluations over the resulting list gives $`\#F\bmod2`$, since the multipliers sum to \(c_I(-1)=1\). This conditional reduction uses the original first-prime word masks, polynomially many admissible recompilations, and no slope computation. A single preselected tag can have multiplier zero. Even the full family of cube-root queries depends only on parity.

## WM-ORDER. Scalar order bounds the Boolean degree of the true word mask

For \(m\) coprime to \(L\), let \(G\le(\mathbb Z/m)^\times\) be generated by the residues of the site primes and the tag. Regard \(T_I(w)\) as the vector of its values at \(\alpha^s\) for \(s\in G\), and \(g_t\) as the permutation \(s\mapsto st\). Write \(V\) for this vector space and \(\mathfrak a\) for the augmentation ideal of the group algebra \(K[G]\) over the coefficient field. Every \(d\)-fold Boolean difference of \(T_I\) takes values in \(\mathfrak a^d V\); for \(W_r\) the values lie in \(\mathfrak a^{d+1} V\). For the first claim write (1) as
\[
 \Delta_i T_I=(1+g_{p_i})T_J+g_{p_i}\Delta_{\ell_J(p_i)}T_J .
\]
For \(d\) distinct coordinate differences, induct on \(|I|\). The first summand has \(d-1\) further differences and a factor in \(\mathfrak a\), the second \(d\) differences of a lower-arity function. Arbitrary direction differences are sums of translates of coordinate differences by telescoping. Repeated coordinate differences vanish. Equation (2) gives the extra factor for tagged words by the same argument, including \(d=0\).

If \(G=\prod_{j=1}^t C_{2^{a_j}}\), subtract one from each chosen cyclic generator. The group algebra is the truncated polynomial algebra in these variables, the \(j\)-th power cutoff being \(2^{a_j}\). Hence \(\mathfrak a^{1+\sum_j(2^{a_j}-1)}=0\). The tagged word weight has Boolean degree at most \(\sum_j(2^{a_j}-1)-1\). Trivial \(G\) gives identically zero tagged weights. Order five permits degree at most two and order seventeen at most fourteen. A degree-\(d\) word weight sums to zero over every affine flat of dimension greater than \(d\), by substituting its affine parameters and summing each monomial. This gives explicit positive supports invisible simultaneously to any specified finite set of these probes when the flat dimension exceeds their bounds.

An actual quadratic-mask construction achieves full degree at another fixed order. Take \(\alpha\) of order nine in \(\mathbb F_{64}\). Choose the site primes \(p_i\equiv7\bmod8\) with \(p_i\equiv4\bmod9\) and an admissible tag \(r\equiv4\bmod9\). These are fixed progressions, so the same sieve and order argument applies. The full word monomial coefficient in \(W_r\) is the sum over all \(2^n\) words. At the canonical exponent this enforces coprimality to the site primes and tag. Binary inclusion-exclusion gives this coefficient as
\[
 C=\sum_{d\mid L}\frac1{1+\alpha^d}
    =(1+\sigma)^{n+1}\frac1{1+\alpha},\qquad \sigma:x\mapsto x^4 .
\]
The normalized contribution from multiples of \(d\) is the displayed reciprocal by the finite geometric series. The Frobenius power \(\sigma\) has order three, so its minimal polynomial divides the squarefree \(z^3-1\). Thus \(\ker(1+\sigma)^j=\ker(1+\sigma)\) for all positive \(j\). The element \(1/(1+\alpha)\) is moved by \(\sigma\), proving \(C\ne0\) for every \(n\).

For the order-nine family, literal flips \(a\in\mathbb F_2^n\) applied to the source give the vector \(Y(a)=\sum_{w:F(w)=1}W_r(w+a)\) of normalized evaluations, up to the common known address translation. In the group algebra of the word cube, \(W_r*W_r=C^2\delta_0\): unequal pairs cancel and every element added to itself is zero. Hence \(Y\) is an invertible linear transform of the truth table. Every nonempty source has some detecting literal flip at this fixed scalar. The transform has exponential dimension, and the cost of finding a successful flip or its density on general inputs remains open.

## WM-PADDING. Bounded-order evaluations and jets vanish on padded arbitrary SAT

The prefix matters for the order-nine example. On the actual first-prime prefix, for the all-free formula the normalized off-root remainder at any \(\alpha\) of order \(m\) is \(\sum_{d\mid L}(1+\alpha^d)^{-1}\). If one site prime is one modulo \(m\), pair the divisors \(d,p_i d\) to get zero. This identity requires only \(\alpha^L\ne1\), even if \(m\) and \(L\) share factors. For each odd \(m\) the residue conditions \(p_i\equiv1\bmod m,\ p_i\equiv7\bmod8\) specify one reduced progression modulo \(8m\). Linnik's theorem in the form \(p\ll(8m)^{5.2}\) and \(p_n=\Theta(n\log(2n))\) give simultaneous vanishing at all off-root orders up to \(c(n\log(2n))^{1/5.2}\) for sufficiently small absolute \(c\). On-root values at orders below \(L\) also vanish, since every active root has order \(L\). At zero the tag forces zero constant coefficient. [Xylouris’s least-prime bound](https://arxiv.org/abs/0906.2749)

There is a stronger SAT-preserving statement. Given an arbitrary \(n\)-bit formula and positive integer budgets \(S,J\), in time polynomial in the input and the numerical budgets one can pad with freely assignable bits so that its canonical CE remainder has a zero of multiplicity at least \(J\) at **every nonzero binary-algebraic scalar of multiplicative order at most \(S\)**. This uses the actual first-prime prefix and works for every admissible tag and every permutation and complementation of the padded bits. Thus any polynomial order and jet budgets in the *original*, unpadded input length are allowed, with the resulting increase in formula size charged. Its elementary field evaluations include all scalars in binary extensions with \(2^d-1\le S\), except that jets at zero are outside this result. In particular a constant term at a shifted address can still carry an unrestricted parity count.

To construct the padding, take \(H\) a power of two with \(J+2\le H<2(J+2)\). Ensure that, for every odd \(m\le S\), the single variable-prime prefix contains at least \(2n+H\) primes congruent to one modulo \(m\). For existence take an auxiliary prime \(t>S+2n+H+2\) of polynomial size. Prescribe \(2n+H\) distinct nonzero residues modulo \(t\), together with \(1\bmod m\) and \(7\bmod8\). These are reduced classes modulo \(8mt\), and their least primes are distinct and polynomially bounded by Linnik's theorem. Sieve a growing prefix until the displayed counts hold simultaneously. The advertised free variables can be included in tautological clauses if the input format requires occurrences. After any permutation at most \(n\) of the matching primes belong to active variables.

For the vanishing proof, fix the bits on the at most \(n\) active sites \(I\), then sum the words over all free sites. The tag and each free site impose an ordinary-exponent nondivisibility condition. If \(P\) is the product of these primes, divisibility inclusion-exclusion as a rational function gives
\[
 \frac{R(X)}{1+X^L}=\sum_{d\mid P} T_I(w+\ell_I(d);X^d).
 \tag{4}
\]
For the term at \(d\), write \(e=dt\) and sum \(L/(dM)\) whole coefficient periods. Formula (4) uses raw signs; the original cofactor translation is fixed throughout, including on the active bits. Summing over their accepted patterns gives the analogous conclusion for any truth function on the active sites.

Fix a nonzero \(\alpha\) of odd order \(m\le S\) and substitute \(X=\alpha(1+z)\). Every divisor exponent \(d\) is odd, and \(T_I(w;X^d)\) has at worst a simple pole at \(z=0\), since \(dM\) is odd. Up to terms of order \(z^J\), its Laurent expansion depends only on the active sign vector, \(d\bmod m\) and \(d\bmod H\). Indeed two such arguments \(X^d\) agree modulo \(z^H\), as \((1+z)^H=1+z^H\). Subtracting the two rational evaluations introduces at worst two simple poles through their denominators and the difference therefore has order at least \(H-2\ge J\). This also handles on-root scalars.

Now fix the divisibility choices for the nonmatching primes in (4). For each matching free \(p\equiv1\bmod m\), pairing the options on \(p\) applies \(1+g_p\) to the vector of truncated Laurent expansions. Here \(g_p\) acts by sign translation by \(\ell_I(p)\) and by multiplication by \(p\bmod H\) on the odd exponent residue modulo \(H\); the exponent modulo \(m\) stays fixed. All these operators lie in the augmentation ideal of the characteristic-two group algebra of
\[
 \mathbb F_2^{|I|}\times(\mathbb Z/H)^\times.
\]
Its nilpotence index is at most \(|I|+H\): the first factor contributes \(|I|\), and the second factor's index is at most its cardinality by its cyclic decomposition and the truncated-polynomial description above. At least \(n+H\) matching free primes remain, making their product of differences zero. Every term of the normalized sum of Laurent jets below order \(J\) vanishes. Multiplication by \(1+X^L\) preserves the bound, proving the claimed Hasse-jet vanishing for \(R\). For fixed \(S\) and variable \(n,J\), the prime number theorem in the finitely many fixed progressions permits a prefix of \(O_S(n+J)\) variable sites.

The proof concerns evaluations of the unweighted canonical remainder. Formula syntax, variable pinning, canonical cyclic shifts and circuit weights provide additional observations. In particular padding preserves the satisfiability decision while increasing the number of witnesses, so it supplies examples on both sides with the same zero transcript for the specified probes. Literal flips and variable permutations do not expose these examples to the probes.

At the origin, Hasse derivative \(e\) reads coefficient \(e\). Address one pins every source bit, and for every positive formula some literal flip makes this coefficient one. A black-box quantitative version covers those queries as well. Attach \(k\) additional independent fixed bits with uniformly hidden values before applying the same free padding with \(n+k\) active sites. For any fixed admissible tag, permutation, literal flip and \(1\le e<J\), at most \(\log_7 J\) of those \(k\) coordinates can have primes dividing \(e\). Every other hidden bit must equal its prescribed exponent sign. The probability that this coefficient is nonzero is at most \(2^{-k+\log_7 J}\), irrespective of the arbitrary original formula. The origin coefficient zero is always zero by the tag. Along the all-zero transcript, \(Q\) adaptive queries of full length-\(J\) origin jets therefore succeed with probability at most \(QJ\,2^{-k+\log_7 J}\). Queries at the nonzero points covered by WM-PADDING vanish identically. This comparison is to an identically false formula with the same announced arity and tag information; a method reading the hidden pin clauses has additional information. For a prelisted polynomial number of origin queries, \(k>\log_2(QJ)+\log_7 J\) suffices to choose the pins deterministically: condition one bit at a time to minimize the sum of the probabilities of the finitely many matching patterns. This sum starts below one and ends at an integer, hence zero.

The exact checker compared 108 tagged cube-root words, 1,272 truth tables and 54 slopes. It computed three order-five tables, 60 order-nine top coefficients and the inverses of 20 small truth tables. Direct coefficient summation verified 16 vanishing Hasse derivatives, including eight at an on-grid order-seven point. [Checker](../experiments/cube_root_word_masks.py)
