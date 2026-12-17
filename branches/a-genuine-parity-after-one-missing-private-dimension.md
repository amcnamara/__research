# A genuine parity after one missing private dimension

**BIAS.** For each sufficiently large old arity there are proper unique inputs on which a public scan can separate the genuine pair with certainty. On these same inputs **all** measured parities with nonzero old part give zero in a particular family of certified quadratic sums, even if the quadratic and its certificate are chosen afresh for each parity. Allowing one missing dimension recovers every parity on the example. The missing direction can have as much entropy as the whole old word.

This addresses the [signed comparison on the power addresses](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at $`c=1`$. A special case in which direct search wins cannot establish the comparison on every source. The limitation here is on how to get the input to the [hidden affine subspace method](reading-a-genuine-address-bit-on-a-hidden-affine-subspace.md), and on one related signed sum. It leaves that method on its stated hypotheses intact.

## A whole old cube

Write $N$ for the number of old variables before the guard and measurements are installed. There are connected signed ternary instances on these $N$ names with the following simultaneous properties.

* The clauses have distinct names in each scope. Any two scopes share at most one name. There are at most $`256N`$ clauses.
* There is just one satisfying assignment $x$. On each clause an **odd** number of literals are true at $x$.
* In multilinear polynomial calculus over **any** field through degree $`\lfloor\lfloor 2^{-180}N\rfloor/3\rfloor`$, every proved polynomial of degree at most two is identically zero on the entire Boolean cube. Only the old names are allowed.

This last assertion includes all old positions at once. Compare the [free subcube obtained by restriction](when-all-quadratic-consequences-miss-the-wrong-address.md). Here one can apply the polynomial support reduction directly, with no fixed portion and no added blockers.

### Construction

Plant the all-ones string. For each $i$, independently choose $192$ ordered pairs of other distinct names $`j,l`$ uniformly with replacement across clauses. Use the clauses $`x_i\lor\neg x_j\lor\neg x_l`$. Independently add $`64N`$ uniformly random all-positive proper triples. The signs have the required oddness. One may complement any names globally afterwards.

First ensure a strict margin against every nonempty set of $a$ flips. For $`a\le N/2`$ use only clauses centered in that set with both other names outside it. Each such clause is violated. We show there are more than $a$ simultaneously with probability tending to one.

* For $`a\le N/16`$, the probability that either of the other names is a flip is at most $`2a/N`$. Declare up to $a$ exceptional slots among the $`192a`$. The total failure probability for size $a$ is at most
```math
 \binom Na\binom{192a}a (2a/N)^{191a}
 \le [384e^2(2a/N)^{190}]^a .
```
  The sum tends to zero by geometric domination and decay for each fixed $a$.
* Up to $`a=N/2`$ the probability of both other names outside is at least $`1/4`$. In the remaining range the mean is at least $`48a`$. The lower tail below half the mean costs at most $`\exp(-6a)`$ per set. There are at most $`(16e)^a`$ sets of this size.
* Above $`N/2`$ the all-positive clauses alone give mean at least $`6.4N`$ violations for large $N$. The same tail bound costs at most $`\exp(-0.8N)`$, summable over $`2^N`$ choices.

Now put $`s=\lfloor 2^{-180}N\rfloor`$. In a prescribed $v$-set of vertices the mean number of completely contained clauses is at most $`256v^3/N^2`$. This uses the $`192v`$ centered choices inside that set, and sampling without replacement within a triple. For $`1\le t\le s`$ use $`v=\lfloor 1.9t\rfloor`$. Independence across slots and the elementary symmetric sum bound give probability at most
```math
 \binom Nv\left(\frac{256e v^3}{tN^2}\right)^t
 \le [2^{16}(t/N)^{1/10}]^t
```
that some such set contains $t$ clauses. Again this sums to a quantity tending to zero. Thus any $t$ slots in this range have union size greater than $`1.9t`$, so more than $`0.8t`$ names occur in exactly one of them. Indeed, twice the union size is at most $`3t`$ plus this boundary size.

For each fixed $`t\le 4`$, the first bound with $`v=2t-1`$ also shows that every such union has at least $`2t`$ names with high probability. Consequently two distinct four-cycles in the clause incidence graph cannot have a name in common. Otherwise the union of the $t$ clause slots involved gives a connected graph with $`3t`$ edges and at least two independent cycles, hence at most $`2t-1`$ distinct names. Duplicates are impossible as well. Delete one clause in each offending pair of scopes meeting in two names. To see that each name loses at most one clause, include **all** neighbors of both clause nodes of each cycle in the argument above. Even an intersection off the cycles makes the union connected.

Deleting these clauses loses at most $a$ violations for any set of $a$ flips. Each violation must touch that set. Uniqueness follows. Every nontrivial bipartition still has a crossing clause from the test on the smaller side. The graph is connected. For surviving families of size through $s$ the boundary estimate remains true, and the boundary has at least three names for every nonempty such family. Use the integer bound for $`t\ge3`$ and the scope condition for one or two clauses. This proves existence. It does not assume a generator can check uniqueness or expansion cheaply.

### Why no quadratic survives

Use [Mikša and Nordström, Definitions 4.22 and 4.26 and proof of Theorem 4.11](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=27). The statement needed is the reduction used **inside** that proof. The absence of a refutation by itself would say nothing here, since the input is satisfiable.

Take singleton clause blocks, singleton variables, no extra axioms, overlap one, expansion $`4/5`$ and zero slack. A variable unique to one clause in the selected subfamily can satisfy it by setting its literal true. Subfamilies are satisfiable and all clause polynomials have width three, below the degree threshold $`2s/5`$ for large $N$. Work in the Boolean multilinear quotient over the given field. The cited termwise linear reduction $R$ kills the clause axioms and obeys
```math
 R(X_i u)=R(X_i R(u))
```
for terms $u$ through degree $`\lfloor s/3\rfloor`$, using the strict margin to $`2s/5`$. Hence it annihilates every line of such a proof by induction, including multiplication steps. The support used to reduce a term is the union of clause sets of size at most $s$ whose boundary is contained in that term's variables. For terms of degree at most two this union is empty. Reduction modulo the zero ideal fixes them. Thus all proved quadratics are the zero function. Repeating semantic deduction from just these low lines on the same names and feeding its output back adds nothing. Adding new names, using the clauses themselves in a semantic test, or pinning true old values is outside that inference.

## A measured row chosen first

Take any binary mask $`p\ne0`$ on these $N$ names. A known affine constant in the row is removed. The private coordinates below belong to the **test**, separate from the SAT variables and their later extensions. Permit arbitrary public dependence on $p$ and the print. Let $`Q(X,b)`$ be a binary quadratic on old coordinates $X$ and private bits $`b\in\mathbb F_2^n`$. Let the private polar have rank $`2r`$, radical $E$ and set $`D=n-r`$. Test the signed sum at the requested mask
```math
 H(X)=2^{-D}\sum_b(-1)^{Q(X,b)},\qquad
 G(p)=2^{-N}\sum_X(-1)^{p\cdot X}H(X).
```
Assume a certificate of vanishing on a private graph of dimension $D$. Specifically, for each $`t\in\mathbb F_2^D`$ the identity
```math
 Q\big(X,(t,U(X)t+v(X))\big)=0
```
has a proof in the stated old calculus after expansion. The private chart may make a fixed invertible affine coordinate change. The entries of $U$ and $v$ are affine in $X$. Existence suffices, with no requirement to generate or enumerate the proofs. For each fixed $t$ the identity has degree at most two, hence holds for **every** $X$. The same argument permits other parametrizations if these degree and proof premises hold and they always give a flat of the required dimension.

For each $X$ the directions $K$ of that flat are isotropic. The quotient by $E$ has dimension $`2r`$, so $K$ contains $E$ and equals its own polar orthogonal. On each parallel coset other than the certified one, translating from the certified flat adds a nonconstant affine function along $K$. Its signs cancel. The flat contributes $`2^D`$. Thus $`H(X)=1`$ everywhere and $`G(p)=0`$. An odd clipping, or a weighted sum of such clipped responses at the requested nonzero row, gives zero even with arbitrary dependence of the choices on that row. A certified constant value one just changes the global sign. A zero old part is directly known. For a fixed nonempty combination of independent uniform affine rows its probability is $`2^{-N}`$.

There is also a clarification for the [simultaneous quadratic test](reading-a-genuine-address-bit-on-a-hidden-affine-subspace.md). There the private forms are fixed by public data, the dimension is computed from the generic rank of their pencil, and the intended values could be old bits. Suppose one certifies this same dimension by a common graph as above, with intended values of degree at most two in $X$, using only the old proof system. All formal $X$ give flats in the same forms. The values must agree. Indeed that test returns any such vector with probability greater than half on the same input. This precludes certifying a nonconstant measured bit in those values. It does not limit outside computations using the public formula, nor certificates with unrestricted direction matrices whose dimensions could drop away from the true input.

## How much one missing dimension can cost

Take a certified graph of dimension $`D-d`$, with $d$ the deficiency. Continue to require the fixed-parameter identities above, so they hold throughout the old cube. For each $X$ let $`K_X`$ be its graph directions. Define a subspace and a vector in the dual of the radical by
```math
 B_X=(K_X\cap E)^\perp\ \subset E^*,\qquad
 L(X)(e)=Q(X,e)+Q(X,0)\quad(e\in E).
```
Here the perpendicular denotes the annihilator in the dual. On the radical this derivative is independent of the private base point. It is linear in $e$ and affine in $X$. Let $j$ be the rank of its linear part in $X$. Since the projection of $`K_X`$ to the nondegenerate quotient has dimension at most $r$,
```math
 L(X)\in B_X,\qquad \dim B_X\le d .
```
Use a uniform **formal** $X$, unrelated to any law of true old words. In bits, $`j=\mathsf H(L(X))\le d+\mathsf H(B_X)`$. This charge is on the varying directions of the proof, even if the proof is never transmitted.

The support of $H$ is exactly $`L(X)=0`$. A nonzero derivative cancels by translation. Otherwise squaring the unnormalized sum and changing variables to the difference of the two private arguments gives $`2^n |E|`$, since only radical differences survive. Thus on its support $H$ has absolute value one. Ignore zero responses from an empty support. Otherwise the support size is $`2^{N-j}`$.

For **one** missing dimension and $`j\ge3`$,
```math
 B_X=\mathrm{span}\{L(X)\},\qquad \mathsf H(B_X)=j .
```
Indeed every nonzero value of $L$ determines the line, which determines that value over the binary field. For an $X$ with $`L(X)=0`$, take any defining row for the graph directions restricted to $E$. These rows span $`B_X`$ by the kernel identity and each row is affine in $X$, by the fixed chart with identity input coordinates. For shifts $`a,b`$ giving two independent derivative values, the row at $X$ is the sum of its values at $`X+a,X+b,X+a+b`$. It is therefore in the plane of those two values. The intersection of all such planes in the image is zero when $`j\ge3`$. This last conclusion uses the affine chart premise.

### Letting the choice depend on the measured row

Give a procedure the entire old formula, independent randomness and an external uniform $p$ for the final transform $G$. Before the transform it may ask up to $q$ **adaptive binary linear questions** about $p$. In a leaf it fixes the quadratic, the graph and an arbitrary odd clipping with absolute value at most one. Its response $A$ is that clipping applied to $`G(p)`$. In particular tiny nonzero sums can be expanded to signs for free. The formula, all fixed auxiliary data and random tape must be independent of $p$ before the questions. This is a separate test from the previous unrestricted choice at deficiency zero.

If the rank $j$ is bounded by $J$ in every nonzero leaf, then for any old word $x$
```math
 \left|\mathbb E_p (-1)^{p\cdot x} A(p)\right|
 \le \min\{1,2^{q-(N-J)/2}\}.
```
To prove this, hold one leaf fixed and extend its transform to every $p$. All nonzero values of $G$ have the same magnitude by the same squaring argument on the joint quadratic in $`(X,b)`$. By Parseval
```math
 \sum_p G(p)^2=2^{-N}\sum_X H(X)^2=2^{-j}.
```
The magnitude is at least $`2^{-(N+j)/2}`$. Odd clipping therefore multiplies the transform by one scalar of magnitude at most $`2^{(N+j)/2}`$. Each nonempty leaf region is affine in $p$, so the sum of absolute normalized Fourier coefficients of its indicator is one. Fourier inversion gives $`|\mathbb E_p (-1)^{p\cdot y}G(p)|=2^{-N}|H(y)|\le2^{-N}`$ for every $y$. Multiply by the indicator and the clipping scalar, then sum at most $`2^q`$ contributions. This also proves the bound after averaging the independent tape. It does not allow using $p$ again in postprocessing, or seeing any other information depending on it before the questions. A public reader of the full coefficient strings need not obey that rule.

### Equality on the same clauses

Form the old signed parity equations by requiring the XOR of each clause's literal readings to be one. The true $x$ is a solution and every solution satisfies the clauses. By uniqueness these rows have rank $N$. Select any invertible subsystem $`S X+c=0`$. For any $`j+2q=N`$ write
```math
 (Z,U,V)=S X+c,\qquad
 (\lambda,\alpha,\beta)=S^{-\mathsf T}p
```
with component lengths $`j,q,q`$. Ask only for $`\alpha`$. Use private bits $`(e,a,b,s,t)`$ of lengths $`j,q,q,1,1`$ respectively, and the phase
```math
 Q=e\cdot Z+a\cdot b+a\cdot U+b\cdot(V+\alpha)+s+st .
```
The rank on private bits is $`2q+2`$, so $`D=j+q+1`$. The graph given by free $`(e,a)`$ and $`b=0,\ s=e\cdot Z+a\cdot U,\ t=0`$ has deficiency one and vanishes identically. The derivative on the radical is $Z$ and the missing space is its span. Its entropy is exactly $j$, also at the small ranks in this construction.

Summing over the private bits gives
```math
 H(X)={\bf1}_{Z=0}(-1)^{U\cdot(V+\alpha)} .
```
On the leaf $`p\cdot X=p\cdot x+\lambda\cdot Z+\alpha\cdot U+\beta\cdot V`$. Summation over $U$ forces $`V=0`$, so $`G(p)=2^{q-N}(-1)^{p\cdot x}`$. Taking the sign succeeds for every requested row. This requires only the public odd system and linear algebra. No value of $x$ was supplied. For $`q=0`$ the graph lost one dimension while its missed space encodes all $N$ bits of the formal input.

## The signed public reader on these sources

Install the old input in the [ordinary source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with $`N=\lfloor m/k^3\rfloor`$. Use full padding and the complete gate implementations there. Take the old positions disjoint from the designated padding names. The reader gets the arity and signed proper clauses, after arbitrary order and polarity changes. It does **not** get the layout or the circuit constructing $S$.

1. Tabulate the forbidden triples by scope. Form the hypergraph of scopes with exactly one distinct forbidden pattern. The old block is one entire connected component. Its clauses have their own scopes. Outside them each use of an old coordinate is in a four-row XOR or a completely padded short clause. Such a scope has at least two forbidden patterns. The later address chains put zero coefficient at the old positions.
2. For every component try the odd equations of its singleton scopes. Keep full column rank consistent solutions as separate trials. Try each possible guard name and sign in each trial. The correct trial pins every old bit, with the right polarity, and sets the guard to zero.
3. Restrict the local ternary tables and propagate singleton coordinate values until stable. The implications clear all markers and private variables in the correct trial. Any complete gate with assigned inputs forces its output, including the gates of the contradiction. A padded short clause whose genuine literals except one are false forces the remaining literal because it includes all polarities of the padding. Thus the entire exterior is computed. Now [late propagation and one branch](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) suffice. The changing cells are tied in pairs by fixed parities. On any trial with a remaining name try both bits there and propagate to closure. Accept only two distinct complete assignments both verified against all clauses.

With $n$ physical names and $M$ clauses this can use full scans to closure within $`n+1`$ passes per branch. There are at most $`2n^2`$ trials, elimination on at most $n$ columns per component and no recursion on failed guesses. Even $`O((n+M)^7)`$ bit operations suffice with direct binary arrays. One can cap on malformed inputs and return a fair parity on failure. On a syntactically sparse encoding with the arity in binary, first decline if any name is absent, by counting distinct names. This never loses a genuine pair in this grammar. No randomness is needed prior to selecting a parity.

Let $`\Delta_*`$ be the physical difference of the recovered words. Use a uniform parity mask conditioned to have dot product one with $`\Delta_*`$. Take all but one coefficient independently fair and solve for the remaining coefficient on a changing site. This has absolute success one on the genuine pair. Against any different nonzero difference the same mask has success one half by independence of two binary forms. On the legal inputs identical differences require identical high vectors, hence the same root. The first $`b=2k`$ uniform substituted bits give this probability at most $`2^{-b}`$. A zero substituted difference has success zero.

In the [comparison weighted by distinctness](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), the true mean sign is at most $`-p_*+o(1)`$ on this subclass, where $`p_*=\Omega(1)`$ is the distinct-index probability. The loss uses the same unconditional charge for bad draws and endpoints as there. On all prints where the first high-vector premise holds, even if the genuine distinctness test fails, a verified pair still comes from the true root. So the matched substituted mean sign is at least $`-2^{-b}-o(1)`$. Indeed on a verification failure the fallback is uniform, and only an identical nonzero difference contributes negatively on success. Thus there is a constant signed difference on this subclass without assuming a layout at the reader.

## Physical check

[Executable control](../experiments/a_full_old_cube_before_the_genuine_quadratic_score.py), signed at `dedf7fc07`. Its finite old instance uses a cyclic triple system on $37$ names. It tests the mechanism separately from the large-size expansion proof.

* The $222$ odd-planted clauses have one solution by independent exhaustive binary branching. In degree four the $222$ cubic leading monomials and $7548$ quartic tops obtained by fresh single-variable multiplication are distinct. No four-set can contain two triples. Multiplication by a variable of its own clause gives the same violation or zero. With the binary proof rule requiring the parent degree to be below the cap, these lines therefore span the entire closure. No nonzero quadratic occurs. In the special case $`q=0`$ all $31$ nontrivial combined measurement masks have nonzero old part. Eliminating the old bits first in the deficient sum gives a private row combination for every one, $16$ with bit one and $15$ with bit zero, agreeing with the actual solution.
* The reduced print has $1236892$ names, $5118749$ signed clauses and $1576415$ distinct scopes. For the replay the component trial uses the known small sizes and the repeated guard literal. From just the signed input the reader fixes $38$ bits initially, then $1236877$ before branching. Both completed words agree with the hidden generator and pass every clause. The least changing position is $512$.
* For checking the same parity on the $32$ substitutions only the late array differences matter. The script inserts all eight roots and four suffixes at the input of the late circuit. All $32$ lists have distinct indices and nonzero endpoints. Bit $512$ separates on the actual input and on $10$ substitutes. Only address $16$, the genuine address, has its exact full difference. The conditioned random parity therefore has a true minus substituted **success probability** of $`31/64`$. Its substituted minus actual **sign score** is $`31/32`$. The polarity permutation is undone only by the independent checker.

```sh
python3 -B experiments/a_full_old_cube_before_the_genuine_quadratic_score.py --signed
```

An ordinary satisfiable clause may have two true literals. Imposing oddness would then delete the real word. No procedure here obtains the residual system, or the same advantage, on all old inputs.
