# The full Walsh spectrum of an exact relative-sign polynomial has linear support

Let $L$ be a product of distinct odd primes, supplied with its factorization. A rational Laurent list of $T$ ordinary bivariate monomials on independent primitive $`L`$th roots is given. If its actual value depends only on the relative quadratic signs, its whole Walsh expansion has at most $2T$ nonzero coefficients. There is also a weighted bound that nearly determines the minimum possible ordinary tap count for each such function. This yields a deterministic worst-case minimum algorithm with running time $`2^{O(T^{1/5}/\log^{4/5}(T+2))}`$ times a polynomial. In the ordinary fully printed bit length $B$ the exponent improves to $`O(B^{1/6}/\log^{5/6}(B+2))`$. The sparse-3SAT reduction gives matching lower scales under the counterfactual assumption of classical ETH. The project provisionally uses EXT-ETH, which asserts a subexponential sparse-3SAT algorithm; no such lower bound is adopted here. These are pointwise statements. The sign-fiber **mean** of one ordinary tap can have all $2^n$ Walsh coefficients. [Primitive grid and its relative signs](relative-cyclotomic-roots.md) · [Exact fiber-invariance test](cyclotomic-fourier-filters.md)

## The canonical exponent coordinates

At a prime $p$, use $X^a$ for $`1\le a\lt p`$ as a basis of functions on the primitive $`p`$th roots. The only relation among all $p$ exponents is their sum zero, by the invertible discrete Fourier transform restricted to nontrivial evaluation rows. Equivalently, a polynomial of degree at most $p-1$ vanishing there is a multiple of $`1+X+\cdots+X^{p-1}`$. Thus exponent zero has canonical coordinate vector minus the all-ones vector. All nonzero exponents have singleton coordinate vectors. Take the tensor product of the two bases at every prime using CRT, with local variables $`X^{L/p},Y^{L/p}`$. A global exponent decomposes into local exponents by multiplying modulo $p$ by the inverse of $L/p$. In these coordinates the local constant profile has all coefficients one and the local relative-sign profile has coefficients
```math
             \delta_p\chi_p(a)\chi_p(b),\qquad \delta_p=\chi_p(-1)/p .
```
This follows from the two Gauss sums in the primitive encoding. Consequently the canonical coefficient array of a true sign-fiber function $`h=\sum_S h_S\chi_S`$ at an index with every local exponent nonzero is
```math
                \sum_S h_S\prod_{p\in S}\delta_p\chi_p(a_p)\chi_p(b_p).
```
Uniqueness of the canonical array uses the *whole* primitive grid. The conditional fiber means alone do not imply this identity.

## A random restriction bounding exact support

Write $`d_p=(p-1)/2`$. For each of the two local exponent coordinates independently, choose one positive and one negative quadratic residue sign representative, uniformly within each sign. Restrict the canonical array to those two rows and two columns. Take the two local Fourier coordinates indexed by $(0,0)$ and $(1,1)$ on that binary square. This linear map sends the constant array to $(1,0)$ and $`\delta_p\chi_p(a)\chi_p(b)`$ to $`(0,\delta_p)`$, independently of the sampled representatives. The tensor product of all these restrictions therefore preserves the exact Walsh support of a true sign-fiber function.

For one ordinary tap with both local exponents nonzero, its row and column must both be sampled. This has probability $`1/d_p^2`$, and then both Fourier coordinates survive. With exactly one nonzero exponent the chance of survival is $`1/d_p`$, and only the constant survives. Two zero exponents always contribute just the constant. Give the nonconstant coordinate weight $`w_p=d_p^2-1`$ for $`p\ge5`$, and $`w_3=1`$. Give the constant weight one and tensor the weights. The expected weighted support of one local atom is at most one for $`p\ge5`$, and at most two at three. Independent restrictions multiply these expectations for any fixed global tap. The support of the sum is contained in the union, even with rational coefficients of either sign. Thus
```math
              W(h):=\sum_{S:h_S\ne0}\prod_{p\in S}w_p
                     \;\le\; 2^{\mathbf1_{3\mid L}} T .
```
In particular the ordinary support is at most this bound, and every active prime satisfies $`p\le1+2\sqrt{2T+1}`$. The proof uses randomness only to bound the size of a fixed support.

RF-READ first tests exact fiber invariance by comparing the true primitive squared norm with the squared norm of the sign-fiber mean. Upon acceptance the prefix enumeration recovers the full nonzero spectrum deterministically in polynomial time in the ordinary tap encoding, including all binary exponent, rational coefficient, and prime-factor bit lengths. The support-size cap above removes its previous output parameter on these inputs. A Boolean solution from any subsequent Walsh solver gives an actual primitive witness at fixed second root. Choose a square or nonsquare on each active prime by deterministic trial, account for the sign of the fixed unit there, and use residue one elsewhere. Only active primes need a nonsquare and their numerical sizes are bounded by the displayed inequality. CRT now has polynomial bit cost without a smoothness requirement on inactive factors. [Prefix enumeration and its exact norm test](cyclotomic-fourier-filters.md)

## A polynomial-factor approximation to the minimum expanded tap count

On the primitive local grid,
```math
      \sum_{a=1}^{p-1}\chi_p(a) X^{aL/p}
             = -1-2\sum_{\chi_p(a)=-1}X^{aL/p}.
```
Thus one local relative sign needs at most $`(d_p+1)^2`$ ordinary bivariate taps. Expand each recovered Walsh term with these shortened Gauss lists and add. The resulting explicit normal form uses at most $`U(h)=\sum_{h_S\ne0}\prod_{p\in S}(d_p+1)^2`$ taps before collection. For $`p\ge5`$ the ratio $`(d_p+1)^2/w_p=(d_p+1)/(d_p-1)`$ is decreasing in the distinct integers $`d_p\ge2`$. The product over $m$ such integers is at most $(m+1)(m+2)/2$, obtained by telescoping at $`2,\ldots,m+1`$. The prime three raises the ratio by at most four. If $`T_{\min}`$ is the minimum over all exact rational Laurent lists, the bounds give
```math
       2^{-\mathbf1_{3\mid L}} W(h)\le T_{\min}\le U(h)
       \le 4^{\mathbf1_{3\mid L}}\frac{(m+1)(m+2)}2 W(h).
```
This reconstructs an ordinary list within a polynomial factor of optimal sparsity even when an alternative list uses cancellations between many Walsh terms. The coefficient bit lengths remain polynomial after multiplying the short local rational factors and collecting. The one-word selector has every Walsh coefficient nonzero and hence requires at least $`\prod_{p\mid L,\ p\ge5} d_p^2`$ pointwise taps. A parity supported on $S$ already requires at least $`2^{-\mathbf1_{3\mid L}}\prod_{p\in S}w_p`$. The mean-fiber lower bound from RC-PROJECTOR remains applicable under its weaker equality hypothesis. Arbitrary SAT already produces polynomial-size quadratic-sign descriptions of bounded-degree local clause penalties. Normalization alone therefore leaves Boolean minimization to solve. [Source of the SAT reduction and separate mean-fiber lower bound](relative-cyclotomic-roots.md)

## A general exact minimum with a tight tap exponent

Sort the active prime coordinates by numerical size and select the first $k$. Each remaining prime has $`w_p=\Omega((k\log(k+2))^2)`$ by the order of growth of the $`k`$th prime. For all sufficiently large $k$ call this lower bound $`D\ge2`$. If a Walsh term contains $`b\ge2`$ remaining coordinates, its weight is at least $`D^b\ge bD^2/2`$. Since all coordinate weights are at least one, the number of distinct remaining coordinates appearing in such terms is $O(T/D^2)$ by the weighted support bound. Mark every such coordinate. Enumerate assignments to the first $k$ coordinates and the marked ones. Every remaining term has at most one unassigned coordinate, so minimize the resulting affine function of independent signs separately in each coordinate. Keep an optimal branch and recover its primitive witness by CRT. Counting its unary ties also counts all minimizing words by summing over optimal branches. On the nonnegative inputs the zero count is the minimizer count if the minimum is zero, and otherwise zero. Multiply by the known primitive fiber multiplicity if actual primitive exponents are wanted. [Prime bounds, Rosser–Schoenfeld](https://doi.org/10.1215/ijm/1255631807)

The total number of enumerated bits is $`O(k+T/(k\log(k+2))^4)`$. Choose $k$ of order $`T^{1/5}/\log^{4/5}(T+2)`$ or all active primes if fewer. Trying every $k$ and using the smallest actual enumerated set gives the same guarantee without numerical tuning. The polynomial preprocessing first verifies the exact sign-fiber hypothesis and recovers all terms. This algorithm covers every objective on this representation class, including those failing the graph and lattice tests. Its cost is measured in the printed arithmetic input.

## A stronger exponent in ordinary sparse bit length

Let $B$ count the bits of the ordinary list, where each tap prints its two signed binary exponents, as well as its coefficient and the factored modulus. Let $n$ now count **active** sign primes. Give the nonconstant Fourier coordinate the smaller weight $`v_p=(d_p^2-1)/2`$ for $`p\ge5`$, retaining $`v_3=1`$. Use the same random restriction. At any prime $`p\ge5`$ at which a given tap has at least one nonzero local exponent, its expected local weight is at most $5/8$: with both nonzero the bound is $`(d_p^2+1)/(2d_p^2)`$, and with just one it is $`1/d_p`$. Other sites have weight at most one, apart from a possible factor two at three.

Consider only nonconstant supported indices on the active primes. An identically constant tap contributes none. For each other tap with written exponents $a,b$, either at least half of the $n$ active primes do not divide both $a,b$, or at least half divide both. In the first case its total expected projected weight is at most $`2(5/8)^{n/2-1}=O(1/(n\log(n+2)))`$, which can be charged to even one input bit at that rate. In the second case at least one nonzero written exponent is divisible by a product of at least $n/2$ distinct primes. Its binary length is $`\Omega(n\log(n+2))`$, by the elementary factorial lower bound. Its expected projected weight is at most two. Summing the two charges proves
```math
       \sum_{\varnothing\ne S:h_S\ne0}\prod_{p\in S}v_p
                 =O\!\left(\frac{B}{n\log(n+2)}\right)
```
for $`n\ge1`$. Divisibility of a written exponent by $p$ is exactly vanishing of its local exponent; multiplication by the CRT cofactor unit has no effect. Inactive prime coordinates can only lower the estimate except for the same single factor two at three.

With these smaller weights the preceding branching algorithm has residual marked set of size $`O(B/[n\log(n+2)(k\log(k+2))^4])`$. Take $k$ of order $`B^{1/6}/\log^{5/6}(B+2)`$. If $`n\le k`$, enumerate all $n$ variables. Otherwise replace $`n\log(n+2)`$ in the denominator by $`k\log(k+2)`$ to get $O(k)$ enumerated bits. This proves the fully printed bit bound. A format sharing exponent arithmetic across different taps would need a separate charge.

## Counterfactual classical-ETH lower scales on quadratic nonnegative profiles

Take a sparse 3-CNF with $n$ variables and $O(n)$ clauses. At a clause with falsity bits $a,b,c$ add a private bit $z$ and the penalty
```math
              ab-2az-2bz+3z+zc .
```
The first four terms are nonnegative on bits and vanish exactly at $z=ab$: at $(a,b)=(0,0)$ the cost is $3z$, for one true bit it is $z$, and for two it is $1-z$. The last term now rejects precisely the unsatisfied clause. Thus the quadratic sum is a nonnegative integer, has the same number of zeros as the source and has only $O(n)$ Walsh terms, each on at most two of the $O(n)$ prime signs. Choose the first available odd primes up to $`O(n\log(n+2))`$. The shortened local Gauss lists above realize the whole input with $`T=O(n^5\log^4(n+2))`$ taps. Exponents reduced modulo their product have $`O(n\log(n+2))`$ bits. All coefficients fit this bound as well: a common denominator can use a constant times the product of the chosen primes, since each term involves at most two distinct primes. The total fully expanded bit length is therefore $`B=O(n^6\log^5(n+2))`$. These are deterministic polynomial constructions.

A $`2^{o(T^{1/5}/\log^{4/5}(T+2))}`$ polynomial-overhead decision algorithm on these ordinary lists, or a $`2^{o(B^{1/6}/\log^{5/6}(B+2))}`$ one, would solve sparse 3SAT in $`2^{o(n)}`$ time. The expression in each bound is eventually increasing, so smaller lists obtained by collection only help the reduction. The sparsification lemma yields the contradiction to ETH. The project provisionally accepts the contrary EXT-ETH preprint. Thus the lower scales here describe the implications of classical ETH only. They do not give project lower bounds, and the unconditional algorithm may have further improvements. [EXT-ETH theorem and project status](deformation.md) They give no subexponential algorithm measured in the original number of Boolean variables of general 3SAT. [Impagliazzo–Paturi–Zane, sparsification lemma](https://cseweb.ucsd.edu/~russell/ipz.pdf)

The [finite check](../experiments/primitive_tap_normal_form.py) verified 204 local expected support costs, 36 sparse normal forms, 384 coefficient round trips, 352 exact branch minima and counts, and all eight parsimonious clause rows.
