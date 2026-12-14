# A fixed block can first lose affine surjectivity on its second power

Iteration 10. A block is a finite Boolean map F. Its one-copy test asks whether F(z)+Lz takes every value for every binary linear L. The same question for t coupled copies permits an arbitrary linear map on all inputs. One missing output on any fixed power of a nonaffine block makes its coupled decision problem NP-complete. We show that one-copy testing fails even as a decision criterion for which side contains a fixed block. [Gadget and fixed-power formulation](singer-sat-interfaces.md)

## PO-LIFT. Realizing an affine blocking relation as a robust private block

Let X,Y be binary spaces, with dim Y=h. Suppose a relation R in X × Y has a nonempty row at every x and meets the graph of every affine map X → Y. There is a fixed map F from X × Z to Y with dim Z=2h+2 whose possible outputs at each x are exactly R(x). Moreover F(x,z)+Ax+Bz is onto for every pair of binary linear maps A,B.

Take $`K`$ of order $`2^{(h+1)}`$. Inside $`Z=K^{2}`$ assign each $`y`$ a separate $`K`$-line $`V_{y}`$ through the origin. These lines intersect only at zero, and each has binary dimension $`h+1`$. For nonzero $`z`$ in $`V_{y}`$ with $`y`$ in $`R(x)`$, output $`y`$. At all other $`z`$ return any designated element of $`R(x)`$. Given target $`d`$, the graph condition supplies $`x`$ with $`y=Ax+d`$ in $`R(x)`$. The restriction of $`B`$ to $`V_{y}`$ has nonzero kernel, so some nonzero $`z`$ on that line gives $`Bz=0`$ and $`F(x,z)=y`$. Both the realization and the perturbation assertion follow. This argument only needs row-specific disjoint nonzero subspaces, and uses a common collection to reduce the private dimension.

## PO-TWO. One robust block with an incompatible self-coupling

An elementary existence proof takes X=Y to be the seven-bit space, fix a nonzero e, and put T(x,y)=(y,x+e). Its orbits all have length four. On each orbit color points alternately red and blue, choosing the phase independently and fairly. There is a choice of phases for which every row and every graph of an affine map X → Y contains a red point.

Indeed each such set has 128 points. If it contains adjacent orbit points it necessarily meets both colors. Otherwise each orbit supplies at most two points of the same phase, so at least 64 independent orbit choices occur. The probability the set is entirely blue is at most $`2^{(-64)}`$. There are $`2^{56}`$ affine maps and 128 rows. Their sum of failure probabilities is strictly below one. To specify a single fixed table unambiguously, order orbit representatives lexicographically and use the lexicographically first successful phase vector. It exists by the bound and can be obtained by finite deterministic enumeration or conditional expectations. No search over these tables is required by the reduction on its growing inputs. This use of a prescribed order-four symmetry is distinct from the existence of ordinary affine dispersers. [Related affine dispersers](https://doi.org/10.1137/110826254)

Apply PO-LIFT to the red relation. The resulting fixed F has 23 input bits and seven output bits. Every one-copy affine perturbation is onto. Yet the two-copy system
```math
                 F(x,z)=y,\qquad F(y,w)=x+e
```
has no solution. The two required red points are consecutive in one T-orbit. The homogeneous part of this coupling does have some attainable target, as every map has nonempty image. The one-copy condition implies F is nonlinear, since an affine map could be cancelled. The fixed-power obstruction and elementary Boolean gate construction therefore show that direct powers of this very F with arbitrary affine coupling have NP-complete feasibility. The argument does not bound F's algebraic degree by two. The example distinguishes a fixed local affine test from a compositional certificate for a fixed block.

## PO-FIVE. An explicit five-output block from a hyperbolic quadric

The coloring has a smaller construction requiring no search. Use four-bit payloads $u,v$, one mode bit on each side, $`\delta(u)=[u=0]`$, and $`q(v)=v_1v_2+v_3v_4`$. Define the red relation on two five-bit words by
```math
 R((u,s),(v,t))=
 \begin{cases}
 [\delta(u)\ne q(v)]&s=t,\\[0pt]
 [\delta(v)=q(u)]&s\ne t .
 \end{cases}
```
It changes color under $`((u,s),(v,t))\mapsto((v,t),(u,s+1))`$ pointwise. Its rows are nonempty because q takes both values.

On any affine hyperplane H of the four-bit payload space, the zero set of q is neither empty nor an affine flat. The restricted polar has rank two. The two hyperplanes with a prescribed normal are $B(a,u)=b$ for $`a\ne0`$, with B the nonsingular polar of q. Completing the square in the Walsh sum gives
```math
 \sum_{u\in H}(-1)^{q(u)}=\tfrac12\big(4+(-1)^{b+q(a)}4\big).
```
The zero set thus has size six or four. Six is not a power of two. Four would be an affine hyperplane inside H if it were a flat, making the restricted function affine in conflict with its rank-two polar. On the full payload space the zero set has ten points and is also nonflat.

Consider any affine graph from $(u,s)$ to $(v,t)$. If $`s\ne t`$ anywhere, fix that s. Its unequal-mode inputs on that slice form an affine hyperplane or the full payload space. If none were red, the zero set of q there would have to equal the inverse image of $v=0$ under the specified affine function $v=v(u,s)$: the equality $`\delta(v)=q(u)`$ would fail everywhere. Such an inverse image is empty or a flat, contradicting the preceding count. If the graph always preserves the mode, fix $s=0$. An entirely blue graph would imply $`\delta(u)=q(v(u,0))`$ for every u. Under a singular linear part the right hand weight is even; under an invertible one it is six. It cannot have weight one. This proves blocking for all graphs, including the affine perturbations mixing mode and payload bits.

PO-LIFT now gives a fully specified table on **17 inputs and five outputs** with no one-copy hole and a two-copy hole. One may index slopes by five-bit field elements embedded as binary vectors in a six-bit field, use the least allowed output in each row as its designated value and use any specified polynomial basis. The resulting block presents an unconditional fixed NP-complete coupling family passing the exhaustive one-copy surjectivity criterion. This construction gives an explicit bound without establishing minimality.

## PO-MIX. Three output bits for two different block types

On the eight-element space take predicates $`f,g`$ of weights one and three. Put $`R(x,y)=[f(x)\ne g(y)]`$ and $`S(y,x)=[g(y)=f(x)]`$. Both have nonempty rows. Against a graph $`y=Ax+b`$, $`R`$ could miss it only if $`f=g\circ(A+b)`$. For singular A the composed weight is even, and for invertible A it is three. Both rule out weight one. In the reverse direction $`S`$ could miss a graph $`x`$=By+$`c`$ only if $`g=1+f\circ(B+c)`$, whose weight is even or seven. Thus PO-LIFT gives two one-copy-robust three-output types whose joint instance $`F(x,z)=y`$, $`G(y,w)=x`$ is inconsistent. This uses two types. The seven-output construction uses one.

The [checker](../experiments/power_obstruction.py) exhausts all affine graphs on three bits for the two-type example. It verifies the spread and kernel argument on every two-bit-output private linear map, all 30 hyperplane restrictions of the explicit four-bit quadric, the order-four orbit law, and the seven-bit union bound. The existence of the seven-bit coloring follows analytically. Enumerating all seven-bit affine maps is unnecessary.

## PO-DELAY. The first obstructing power is unbounded

For every power of two $`t\ge2`$ there is a fixed Boolean block $`F_t`$ whose every affine coupling on $`m\lt t`$ copies is onto, and whose $`t`$th power has an affine coupling with a missing target. The positive cases admit deterministic witness construction, including on the succinct presentations below. The block has $`h=O(t\log t)`$ output bits and $`O(t^2\log t)`$ input bits. Thus no absolute copy cutoff decides robustness across varying arities. By SI-OBSTRUCTION the unbounded-copy decision problem is NP-complete for each of these fixed blocks. No assertion about the least obstruction for a fixed number of quadratic outputs follows.

Let $`r=16(1+\log_2 t)`$, $`X=\mathbb F_2^r`$, $q=2^r$, $`Y=X^{t-1}`$ and $h=r(t-1)$. Fix $`e\ne0`$ in X. On $`X\times Y=X^t`$ take the affine rotation
```math
 T(a_1,\ldots,a_t)=(a_2,\ldots,a_t,a_1+e).
```
Every orbit has length $2t$. The $`t`$th power translates every coordinate by e and has no fixed points. Since $2t$ is a power of two, all proper divisors divide t. Independently in each orbit choose one residue class of positions modulo t uniformly and call its two points bad. The remaining points form R. Every t consecutive iterates contain one bad point.

There is a single choice for which **every** affine graph $`x\mapsto Ax+d`$ in $`X\times Y`$ has bad density at most
```math
        \alpha=\frac1t+\frac{1}{2t(t-1)}.
```
The same can be required on each row $`\{x\}\times Y`$. For any one of these sets A the expected bad count is $`|A|/t`$. Its orbit contributions are independent and lie in intervals of length at most $`s_O=|A\cap O|`$. The sum of $`s_O^2`$ is at most $`2t|A|`$. The bounded-variable Hoeffding inequality gives probability of exceeding $`\alpha|A|`$ at most $`\exp(-|A|/(4t^3(t-1)^2))\le\exp(-q/(4t^5))`$. There are $`2^{h(r+1)}+q`$ sets to check. Their total failure probability is less than one, since $`r\le16t`$, $`r+1\le17t`$, and $`q/(4t^5)=2^{14}t^{11}`$. In particular every row is nonempty. Fix the first successful phase vector in lexicographic order. This is a finite specification. Initial generation of the family as a function of t is separate from the polynomial witness bound on its supplied table. [Hoeffding, 1963, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830)

First ignore private bits. On any m-copy affine coupling $`y_i=A_i(x_1,\dots,x_m)+d_i`$, restrict to the **diagonal** $`x_1=\cdots=x_m=u`$. Each output is now an affine function of u, and therefore at most $`\alpha q`$ choices of u fail its local relation. At most $`m\alpha q\le(1-1/(2t))q`$ values fail somewhere. Scanning the q possible diagonal words deterministically finds one that works at every site. This prices the visible witness search in terms of t and the cost of a local relation test, even if the coupling is dense and the relations are represented succinctly.

For the private lift choose a binary field of degree $D=(t-1)h+1$ and a distinct field line in its square for each $`y\in Y`$. Apply the PO-LIFT table rule with these lines. Once the visible assignments are chosen, at site i insist that its private vector annihilate **all mh coupled output rows at once**. Their map on the desired line has rank at most $`mh\lt D`$, so elimination finds a nonzero vector. The selections at different sites therefore realize exactly the intended visible solution even with dense couplings on the private variables. The search bound assumes the displayed construction or explicit table and the indicated coordinates; one can also find a suitable private vector by scanning that fixed row of the full table and testing all homogeneous linear constraints.

At t copies prescribe the $t-1$ output words of copy i, cyclically, to be the other visible inputs in order, adding e to each input passed after wrapping around. The resulting t local points are exactly the first t iterates of $`(x_1,\ldots,x_t)`$ under T. One is bad whatever the visible inputs. Private input choices cannot produce a bad cell, proving rejection. This is an affine coupling of the prescribed direct power with no additional tests. The example pays for its delayed obstruction in its local input and output dimensions.

## PO-SEED. Polynomial-size circuits for the delayed family

The bad phases in PO-DELAY can be represented by a seed of polynomial length in t. In particular the growing obstruction horizon does not require local truth tables of exponential circuit size. A random seed succeeds simultaneously for all the graphs and rows with probability at least $`1-2^{-\ell}`$, where $`\ell=h(r+1)+r+4`$.

Encode each length-$`2t`$ orbit by its lexicographically least tuple, an $rt$-bit word. Regard that word as an element of a binary field of degree $rt$. Choose a uniform field polynomial of degree less than $`2\ell`$, evaluate it on each representative and take $`\log_2 t`$ of the output bits as its bad phase. Distinct orbit phases are $`2\ell`$-wise independent by Vandermonde interpolation. Given a tuple one can find its representative and its position by at most $2t$ rotations, then evaluate the polynomial. The seed has $`2\ell rt`$ bits.

For a tested set A let Z be its centered bad count. Its $`2\ell`$th moment is identical to that of fully independent phases, since each product in the expansion uses at most $`2\ell`$ phases. In the independent model integration of the two-sided Hoeffding tail gives
```math
       \mathbb E Z^{2\ell}\le 2\ell!\left(\tfrac12\sum_O s_O^2\right)^\ell
              \le 2(\ell t |A|)^\ell.
```
At excess $`\epsilon|A|=|A|/(2t(t-1))`$, Markov's bound is at most $`2(4\ell t^5/q)^\ell\le2\cdot4^{-\ell}`$. The last inequality follows from $`r\le16t`$, $`\ell\le300t^3`$ and $`q=(2t)^{16}`$. Summing over the rows and affine maps gives the claimed bound.

Supply polynomial bases of the two binary fields. Encode the h-bit output labels as distinct elements of the field of degree D by zero-padding in its binary basis. On private input $(s,w)$ with $`s\ne0`$, compute the slope $w/s$, decode a label if possible and test its red relation by the seed rule. On any unused or forbidden slope return one designated red output for the visible row. This lookup uses $q h$ bits in total, polynomial in t. A successful seed admits these default words. They can be sampled and checked separately in expected polynomial time on such a seed, since every row has red density at least $`1-\alpha`$. With these data the **whole block** is represented by a Boolean circuit of size polynomial in t, including its default output rule and field operations. Binary irreducible polynomials may be supplied as part of the circuit description. The seed guarantee is probabilistic and simultaneous; the claim of polynomial circuit size is nonuniform.

On the succinct successful presentation the diagonal search in PO-DELAY costs at most $mq$ calls to this polynomial-size relation tester. Solve the private kernel equations once for each site on the successful diagonal and verify the returned word in the original blocks. Since $`q=(2t)^{16}`$, this gives a uniform **deterministic polynomial-time witness algorithm** for every $`m\lt t`$ from the supplied successful presentation, including its seed and field bases. Certifying an arbitrary proposed seed against all its affine graphs is a separate task.

## PO-EXTRACT. Equivariant selection under arbitrary affine restrictions

There is a different construction for fixed t and growing visible dimension r. It makes the bad set have density close to $1/t$ on **every sufficiently large affine subspace of the whole tuple space**, including those obtained after extra visible restrictions. It uses the following provisional dependency. EXT-MULTITAMP is Li and Zhong, arXiv:2610.02407v1, October 1, 2026, Theorem 1.3. Fix $`\eta=1/2`$ and a fixed number b of affine maps. For large n the theorem supplies a uniform polynomial-time extractor E with at least $`\lfloor\sqrt n\rfloor`$ output bits. On any affine source Z of dimension at least $`k=\lceil C_{1/2,b} n/\log n\rceil`$, $E(Z)$ is within statistical distance $`2^{-\sqrt n}`$ of uniform independent of all b extractor outputs on the affine images, provided each map has no fixed point on the source. This is a publicly released preprint; peer review has not been established here. Only this construction uses it. [Version and theorem](https://arxiv.org/html/2610.02407v1#S1.SS1)

Put $n=rt$, $b=2t-1$ and use the same rotation T. On an input a choose the point in its orbit with least extractor output, breaking ties by lexicographic order of the actual input words. The two bad points are the chosen point and its translate by $T^t$. This is a deterministic orbit rule and still gives exactly one bad position per t consecutive iterates. For an affine source Z of dimension at least k the tuple $`(E(T^j Z))_{0\le j<2t}`$ is within $`2t\,2^{-\sqrt n}`$ of independent uniform strings. Indeed, use the theorem at each source $T^j Z$ with the other $2t-1$ powers relative to j, all fixed-point-free. Replacing successive output coordinates with independent uniforms costs at most the sum of their statistical distances, by projection and adjoining independent variables. For uniform strings with a unique minimum, its location is uniform by exchangeability. Ties have probability at most $`\binom{2t}{2}2^{-\lfloor\sqrt n\rfloor}`$. Thus the bad density differs from $1/t$ by at most that tie bound plus $`2t\,2^{-\sqrt n}`$. One can also use an independent random tie-break in the comparison and charge possible disagreement on ties. For fixed t and large r this gives the required density gap.

Two elementary choices make the whole map uniform without a row lookup or a field-construction oracle. For each visible x the first two points of the orbit through $`(x,\ldots,x)`$ both start with x and cannot both be bad. Test these two candidates for the default row. To implement spread lines over the binary polynomial ring, encode a label y as a polynomial of degree below h. With $D=(t-1)h+1$, use $`V_y=\{(s,ys):\deg s\lt D\}`$, allocating $D+h-1$ bits to the second coordinate. Nonzero vectors in these subspaces are disjoint because binary polynomials form an integral domain. Polynomial division tests membership and decodes the label. These two choices also remove the row lookup and field moduli from PO-SEED, leaving its phase seed as the only advice.

For fixed t this yields a uniform polynomial-time rule in r with exact first obstruction t. Below t, all common-diagonal visible inputs can be restricted in advance to any affine flat of dimension at least k. At each site its local graph over that flat is an injective affine image and has the same dimension. The density union bound again gives a witness. Random trials in the flat take expected polynomial time. Deterministically choose any k-dimensional subflat and enumerate it, obtaining $`2^{O_t(r/\log r)}\mathop{\mathrm{poly}}\nolimits_t(r)`$ time. The preprint's constants depend on t. PO-SEED has a separate polynomial-in-t deterministic search bound for $`r=16(1+\log_2t)`$. No uniform-in-t bound on the preprint constants is needed by either argument.
