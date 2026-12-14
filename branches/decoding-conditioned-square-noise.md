# One posterior edge under homogeneous noise on a cubic polyhedron

Put independent bits on the edges of a graph, each one with probability $`p`$. Observe the parity at every vertex and on a specified collection of vertex-disjoint facial squares covering all vertices. Ask for the posterior probability that one exterior edge carries a one. The data include an error word of **minimum Hamming weight** with the observed syndrome.

At $`p=1/3`$ an additive 1/4 estimate on all these inputs suffices for SAT decision. The graphs are simple, cubic, planar and three-connected. On the other hand there is an exact expected-polynomial sampler for arbitrary consistent syndromes on square truncations close enough to $`p=1/2`$. The two conclusions follow from the same four-site calculation. This model conditions on binary vertex parities. The previously studied dimer model imposes exact-one at every vertex. [Dimer calculation](mixed-square-matching-phases.md)

## Eliminate one square

Write the cyclically ordered port bits as $`x_{i}`$ and the rim bit following $`i`$ as $`r_{i}`$, with indices modulo four. The observed star bits $`s_{i}`$ and square bit $`h`$ impose, over the binary field,
```math
r_{i-1}+r_i=x_i+s_i=b_i,\qquad \sum r_i=h.
```
The two necessary and sufficient equations on the ports are $`b_{0}+b_{2}=b_{1}+b_{3}=h`$. Indeed summing either pair of opposite star equations gives the rim parity. Conversely the four star differences then sum to zero, determine the rim up to complementation, and their first opposite pair fixes $`h`$. Cancel the common factors of $`1-p`$ and write $`\rho=p/(1-p)`$.

* For $`h=1`$ the two rims have weights one and three, with total likelihood $`\rho+\rho^{3}`$.
* For $`h=0`$ and $`b=0000`$ the rims have weights zero and four, with total likelihood $`1+\rho^{4}`$.
* For $`h=0`$ and any of the other three consistent port choices both rims have weight two, with total likelihood $`2\rho^{2}`$.

Thus an odd square transmits both signed port equalities with constant likelihood. An even square multiplies one selected input pattern by $`K=(1+\rho^{4})/(2\rho^{2})`$ relative to its other patterns. For $`p=1/3`$, $`K=17/8`$.

Trace opposite ports across each square and successive exterior links to obtain closed strands. Each consistent strand carries one free bit $`z_{i}`$ and its exterior links read $`z_{i}`$ plus a computed binary offset. A contradictory propagation around a strand detects infeasibility. Given $`z`$, different rims are conditionally independent. If two ports belong to the same strand the even-square reward simply becomes a unary function or vanishes. The resulting logical law has weight
```math
\rho^{\text{number of occupied exterior links}}\cdot K^{\text{number of rewarded even squares}}.
```
All omitted factors depend only on the observed syndrome and $`p`$.

## Realizing arbitrary pair rewards

For $`d\ge 3`$ logical bits draw $`d`$ strands through a rectangle. A reversal pass uses adjacent swaps, moving the top strand to the bottom, then the new top to the penultimate position, and so on. Each pair crosses exactly once in a pass. Use an even number of passes to restore the incoming order, then close matching endpoints by disjoint arcs outside the rectangle. Equivalently draw the repeated swaps on an annulus and include the two empty disk faces on the sphere. There are no self-crossings. Truncate each crossing to a square with the original strands as its opposite pairs. For any polynomial list of unit rewards of the form $`[z_{i}=u,z_{j}=v]`$, take enough passes that each pair has a separate crossing for each reward. Designate these crossings even and every other crossing odd.

The strand length in exterior links is even. Choose arbitrary offsets on these links with half zero and half one on each strand. The specified query link can have offset zero. At an even square give each port the star syndrome equal to its link value at the desired pair $`(u,v)`$. Its propagation then agrees with the assigned offsets and the selected pair gets the reward. At an odd square choose the incoming star bits arbitrarily and set each opposite star bit to its incoming bit plus one plus the difference of the two offsets. This imposes the required propagation for both values. The exterior likelihood is constant for all $`z`$. Consequently the projected law is exactly proportional to $`K^{S(z)}`$, where $`S`$ is the number of specified rewards earned.

The untruncated map is loopless. For any nontrivial cut with at most two edges, at most one strand could have vertices on both sides, since a divided cycle crosses at least twice. All other strands meet each other and lie on one side. Every vertex of the remaining strand meets one of those strands, so the cut is trivial. The map is four-edge-connected. Deleting one crossing also leaves it connected, since a cut vertex of a four-regular loopless graph would create an edge cut of size at most two. After truncation the cubic graph is simple (each port has one exterior link and distinct rim neighbors). Deleting at most two edges preserves connectivity. If every square stays connected, contract them and use the edge cut bound. If one square is split, all deleted edges are in that square and each remaining segment attaches to the connected map outside it. The cubic graph is therefore three-vertex-connected: a cut vertex would give a bridge, and a cut pair in a bridgeless cubic graph either yields an edge cut of size at most two or has exactly two components each attached by three edges. In the latter case both cut vertices touch both components, and placing each cut vertex with the component to which it has two edges exhibits a two-edge cut. This also allows parallel edges in the original map.

## A supplied maximum-likelihood word and a decision gap

Given $`F`$ and $`q\ge 3`$, use binary inputs $`t,x,y`$ with $`q`$ padding bits $`y`$. Build a deterministic Boolean circuit accepting precisely
```math
(t=0\text{ and }x=y=0)\text{ or }(t=1\text{ and }F(x)=1).
```
Fix its output to one. Each accepted input extends to exactly one gate word. AND with $`c=ab`$ has integer penalty $`ab-2ac-2bc+3c`$, zero on the four valid rows and positive elsewhere. NOT has penalty $`(a+c-1)^{2}`$ and the output pin has penalty $`1-o`$. These gates suffice, including copying by a double negation when distinct inputs are needed. The sum $`H`$ of all penalties is nonnegative and its zero words are exactly the accepted computations. At $`t=0`$ one is known explicitly.

Reduce the binary quadratic polynomial $`-H`$ to unit pair rewards plus a constant. Expand unaries using one spare, unconstrained bit $`j`$ by summing the indicators for $`j=0,1`$. A negative coefficient $`-w`$ on a pair indicator is $`w`$ times the sum of the other three indicators minus $`w`$. Repeated terms take separate squares. The spare bit contributes the same factor two on both ground branches. Let $`d`$ count all bits, including spares (add idle bits if necessary). Repeat the list $`R`$ times. With the construction above the posterior law on the $`d`$ bits is exactly proportional to $`K^{(-RH)}`$. At $`p=1/3`$ set $`R=d+q+4`$. All positive-energy words together then weigh at most $`2^{d}`$ $`K^{(-R)}\lt 2^{(-q-4)}`$ relative to a single zero word. The probability of any event differs from its value in the uniform zero-word law by at most this amount.

Taking the designated exterior link on $`t`$ at offset zero, its zero-energy probability of occupancy is
```math
\frac{2^q\cdot\#\mathrm{SAT}(F)}{1+2^q\cdot\#\mathrm{SAT}(F)}.
```
In particular the physical posterior is at most $`2^{(-q-4)}`$ on NO and at least $`1-2^{(-q)}-2^{(-q-4)}`$ on YES. The graph and all checks have polynomial size for polynomial $`q`$. A minimum-weight compatible error word is computable together with the reduction: evaluate the dummy circuit, propagate its phases and choose the lighter compatible rim at every crossing. For fixed $`z`$ its minimum weight is the constant exterior weight plus the number of odd squares plus twice the number of unrewarded even squares. Maximizing $`S`$, equivalently minimizing $`H`$, attains the global minimum. The witness certifies a single most-likely microscopic error for $`p\lt 1/2`$. The desired observable depends on the weights of all errors.

One interpretation takes each edge as a qubit suffering independent pure $`Y`$ noise. Products of $`X`$ at the stars and products of $`Z`$ on the designated faces commute since a vertex meets a face boundary on zero or two edges. Their measured signs specify exactly the classical syndrome above. The estimate concerns the posterior of a named physical error, with partial face measurements. It requires neither a logical qubit nor a comparison of logical classes. The proof uses the explicit square table and Boolean circuit, with no decoding hardness theorem as an input.

## An exact sampler and the scale of the noise bias

For any consistent input of this square-truncation form, put $`E`$ for the number of even squares. Draw independent strand bits with each bit weighted by the product of its exterior-link likelihoods. A strand of length $`l`$ with $`k`$ positive offsets has weights $`\rho^{k}`$ and $`\rho^{(l-k)}`$. Accept with probability $`K^{(S-E)}`$; upon acceptance independently draw each compatible rim using its true likelihood. This gives the exact conditional word law in at most $`K^{E}`$ expected trials, regardless of how rare the evidence was initially. For rational $`p`$ of polynomial bit length, every draw uses rational weights of polynomial bit length and has polynomial expected bit cost. At $`p=1/2`$ all consistent words have equal mass. More generally $`K=\mathrm{cosh}(2 \log \rho)`$, and $`\log K=32\delta^{2}+O(\delta^{4})`$ for $`p=1/2-\delta`$. In particular $`\delta=O(\sqrt{(\log N/N)})`$ gives exact expected-polynomial sampling on every such consistent $`N`$-edge graph.

In the other direction let $`p_{N}=1/2-\delta_{N}`$ be an efficiently representable rational schedule with $`c`$ $`N^{(-\alpha)}\le \delta_{N}\le 1/4`$ for a fixed $`c\gt 0`$ and $`0\le \alpha \lt 1/2`$. For a source with $`d`$ bits and maximum original pair multiplicity $`B\ge 1`$, schedule an even number of passes within two of RB. The edge count $`N`$ is $`O(RBd^{2})`$. For small bias $`\log K`$ is bounded below by a constant times $`\delta_{N}^{2}`$ (uniformly on the stated interval). Hence $`R`$ $`\log K`$ grows at least as a constant times $`R^{(1-2\alpha)}/(Bd^{2})^{(2\alpha)}`$. One can double $`R`$ until $`K^{R}\ge 2^{(d+q+4)}`$, in polynomial time and polynomial final size at every fixed $`\alpha \lt 1/2`$. The same constant-gap result with the same supplied minimum follows. The bounds leave a window for slower, non-power-law deviations above $`\sqrt{(\log N/N)}`$.

A uniform polynomial-time quantum additive-1/4 estimator at $`p=1/3`$ would put SAT in BQP. Under the project's external premise $`P=\mathrm{BQP}`$ that would give $`P=\mathrm{NP}`$. Constructing that estimator remains open. In particular, continuing the independent-strand rejection algorithm to fixed noise would require controlling the interaction from a polynomial number of even squares encoding an arbitrary quadratic Boolean energy. [Exact reproducible controls](../experiments/conditioned_square_noise.py)
