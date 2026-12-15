# One slope and logarithmic quantum work for the public sign

December 15, 2026. QBIAS, family 947. Can a restriction to the original clause reflections and a small ancillary register rule out a useful public sign? On polynomially padded sources, ruling out every such circuit would already rule out a bounded-error quantum algorithm for SAT.

The [unmodified clause construction](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md) spent a whole data register on label space and could take a computed center in the work. Here **the computation itself runs inside the free data bits**. The mechanism is two short-seed averages. The first changes a nonorthogonal reading into an orthogonal one. The second extracts one-bit moves. A public translation lets the computation traverse a cube with missing vertices. To get the sharp leading hit probability we must also erase the direction of the last move.

## The equivalence and its costs

Consider proper ternary SAT on $N$ variables, bounded occurrence, all names used. This suffices by [cloning and a padded implication cycle](simulating-moving-clause-tests-after-eliminating-the-public-hash.md). For fixed integer $`k\ge2`$ let $n$ be the smallest power of two at least $`N^k`$. Force the $`n-N`$ extra variables to zero by grouping triples and printing the seven forbidden nonzero patterns of each. Cover one or two leftover variables by a final triple overlapping the preceding one. Work at sufficiently large sizes. Use the [actual public construction](one-witness-from-the-average-over-forced-histories.md#one-activated-input) on these $n$ bits. In particular the history, both sign layouts and the tag include the padding. This changes the history law from the one on $N$ bits.

On a consistent affine prefix write $`x=b+Ry`$ for the $d$ free bits in a uniformly randomized basis. The [direct test](returning-from-a-neighbor-with-the-original-clause-reflections.md#model-and-an-upper-bound) starts at $`o=|+\rangle^{\otimes d}`$. During preparation the only data gates are controlled individual reflections in the forbidden subspaces of **printed source clauses**, all at
```math
 \beta=\frac{\ln n}{n},\qquad t=\tanh\beta,\qquad \tau=\tanh(\beta/2).
```
Allow $`O(\log n)`$ coherent ancillary qubits. A uniform classical polynomial-time compiler can inspect the source and pre-mask history and print the schedule. The classical workspace, compilation time, number and precision of gates, construction of the public bodies, check of the raw word, response and inverse all have polynomial bounds on both signs, including dead hashes and unsatisfiable sources. The space restriction concerns quantum preparation. A reversible implementation of classical preprocessing and final verification can separately spend polynomial workspace. It cannot supply the preparation a quantum answer register. On a verified raw word use its tag and the supplied polarity. On failure return a fresh fair bit. If compilation rejects a seed use a fair bit directly.

The following are equivalent.

* For some fixed $k$, such uniform circuits have a specified positive inverse-polynomial conditional signed mean on every sufficiently large satisfiable member of this padded family.
* SAT is in $`\mathrm{BQP}`$.
* The unrestricted coherent public sign objective QBIAS holds on all proper ternary sources.

For the first implication sample the actual unconditioned history. The [forced mass](one-witness-from-the-average-over-forced-histories.md) on a satisfiable source is at least $`3/(32q)`$ with $`q=2n`$. On a forced history the mean signed score is exactly the probability of genuine verification. Thus one can simply repeat and verify, dropping padding and checking the original word. This gives a bounded clock and no false acceptance. The equivalence of the last two items uses the [aggregate extraction and converse](one-witness-from-the-average-over-forced-histories.md). The remainder proves the reverse construction, in fact with conditional signed mean
```math
 (1+o(1))\,\frac{\ln^2 n}{4n}.                                    \qquad (1)
```
This is the [single-slope upper rate](checking-a-short-list-at-one-random-slope-of-the-public-reader.md#pricing-the-change) since $`d/n\to1`$ in conditional probability. A direct word on the [measured all-pass branch](simulating-moving-clause-tests-after-eliminating-the-public-hash.md) has negligible probability at bounded occurrence. This comparison concerns preparation under the stated restrictions. Classical preprocessing alone could already solve SAT if $`P=\mathrm{NP}`$.

## Recovering two families of gates

Use the [cover and bit readings](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md#combining-lists-with-different-multiplicities) on all $n$ variables. There is a linear disjoint packing just in the padding. Let $W$ be the covered set of **free words**, let $J$ contain the normalized dual columns there, and put
```math
 G=J^*J,\qquad P=JG^{-1/2},\qquad \Pi=PP^* .
```
All powers and inverses on a support are zero on its complement. Empty supports can use zero blocks. Then $P$ is an isometry on the coordinate space of $W$, both $`\|J\|,\|J^+\|\le n`$, and
```math
 G_{y,y'}=(-t)^{|y+y'|},\qquad
 \max_y\sum_{y'}|G_{y,y'}|\le(1+t)^d\le n.
```
The column bound is identical. Let $`Z_p`$ be the diagonal sign $`(-1)^{p\cdot y}`$ on this space, for a binary $d$-vector $p$.

We can form blocks $`\widetilde O_p`$ supported on $`\Pi`$ approximating $`O_p=JZ_pJ^+`$ to $`O(n^{-50})`$ in operator norm. Express the parity by a left inverse of $R$ and the known offset $b$. Each physical sign on the span is $`\Pi`$ minus twice its oblique bit reading, available within $`O(n^{-54})`$. For the product of at most $n$ such signs use the [single lower triangular clock](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#one-clock-for-many-label-bits), projecting the corner by $`\Pi`$. Each contiguous ideal product has norm at most $n$ by the common basis. The clock inverse has norm $`O(n^2)`$, and the perturbation is $`O(n^{-54})`$ because the off-diagonal blocks have distinct source and destination slots. The inverse changes by $`O(n^{-50})`$. This clock stores only a position.

Take a polynomial list of $p$'s with bias at most $`n^{-60}`$ on every nonzero linear form. Grant [Alon, Goldreich, Håstad and Peralta, Construction 3 and Proposition 3](https://web.math.princeton.edu/~nalon/PDFS/aghp4.pdf#page=10). For clarity take all pairs $`u,v`$ in a binary field of degree $r$ the least power of two at least $`62\log_2 n`$, and use $`p_i=u\cdot v^{i-1}`$ in binary coordinates. Each nonzero combination gives a nonzero polynomial in $v$ of degree at most $`d-1`$. Except at its roots summation over $u$ cancels. All $`2^{2r}`$ seeds including repetitions can be printed and uniformly addressed.

First form the positive block
```math
 \widehat Q=\mathbb E_p\widetilde O_p^*\widetilde O_p,\qquad
 Q=(JJ^*)^+=P G^{-1}P^*.
```
Indeed $`\mathbb E_p Z_p G Z_p`$ differs from the identity by at most $`n^{-59}`$ in norm by the absolute row and column bounds. Sandwiching by $`J^+`$ and its adjoint, and including both reading errors, gives $`\|\widehat Q-Q\|=O(n^{-49})`$. In particular the support is exactly $`\Pi`$ with gap at least $`1/(2n^2)`$ for sufficiently large sizes. Form
```math
 \widehat Z_p=\mathrm{sym}\big(\widehat Q^{1/2}\widetilde O_p
                                 \widehat Q^{-1/2}\big),
 \qquad \mathrm{sym}(A)=(A+A^*)/2 .
```
With the ideal inputs this is $`PZ_pP^*`$ by the polar formula for $J$. The actual error is $`O(n^{-20})`$. The inverse changes by $`O(n^{-45})`$, the two square roots of the positive blocks and of their inverses by $`O(n^{-24})`$ and $`O(n^{-22})`$ respectively by square-root continuity. The other two factors each cost $`O(n)`$. This also constructs any particular desired sign outside the averaging list.

Now let $`K_j`$ be the adjacency matrix of flipping coordinate $j$ **with both endpoints in** $W$. Use the same short list again to form
```math
 \widehat X_j=-t^{-1}\mathbb E_p(-1)^{p_j}
                    \widehat Z_p\widehat Q^+\widehat Z_p .
```
With exact blocks this averages $`Z_p G Z_p`$ between $`P,P^*`$ with the extra sign. The entries with $`y+y'=e_j`$ contribute exactly $`-t`$ before scaling. Every other expected multiplier has magnitude at most $`n^{-60}`$. Thus
```math
 \|\widehat X_j-PK_jP^*\|=O(n^{-17})
```
including the two sign errors, the $`O(n^2)`$ inverse norm and $`1/t\le 2n`$. Neither average estimates exponentially many entries separately. [TwirlingObliqueClauseSigns.average](../lean/TwirlingObliqueClauseSigns.lean) checks the norm estimate for arbitrary shared signs and either target matrix, given the bias and absolute sum bounds.

## Space, synthesis and adjoints

Use the [block procedure](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#implementation-and-prior-operations) with separate inverse-polynomial synthesis errors. Grant [Gilyén, Su, Low and Wiebe, version one](https://arxiv.org/pdf/1806.01838v1) for the supplied-block operations and [the logarithmic-space transformation, Theorem 3.2](https://arxiv.org/pdf/2308.05079v3#page=23) at its own input interface. [Childs's walk construction](https://arxiv.org/pdf/0806.1972v1) can encode a circuit in a designed graph. Here all the data queries come from the given clauses at the one slope. We need to check the space of the access construction as well.

* A reflection uses the [Walsh coset formula](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#physical-implementation). Use an invertible linear change of address in place, separating at most three index bits from the coset label. For each of the at most eight possibilities, accumulate its Hamming weight with a counter, computing each required linear form from the coset label and a fixed index. There are at most $`(d+1)^8`$ weight tuples. A classical table gives the controlled constant-size rotations and their inverses. Uncompute the counters, depending only on the coset, and undo the address and Walsh basis changes. The physical basis changes belong to the implementation of the individual query. The schedule cannot stop inside it.
* Each polynomial sum has a logarithmic selector, implemented by explicit controlled calls. The table, including any high-precision rotations compiled into elementary gates, is classical. The averaging over $p$ can enumerate the seeds and hardwire every parity in the selected subprogram. No coherent $d$-bit seed expansion is needed. Products per level are of bounded length. The long sign product is the corner of a single inverse of a sum. The cover takes a constant number of nested levels of sums, products and threshold or reciprocal operations.
* For a spectral transformation in the block procedure one can use a **single** Fourier phase register with polynomially many bins. By the geometric sum, probability at a bin at circular distance $`j\ge2`$ in bin units is $`O(j^{-2})`$. The tail beyond $K$ bins is $`O(1/K)`$. Take $K$ a sufficiently large power of $n$ and then choose a polynomial number of bins giving the required precision even at distance $K$. Apply the tabulated rotation or phase and undo estimation. Thresholds and roots can interpolate on gaps separating zero from the positive spectrum. For the inverse or polar step use the Hermitian dilation. A polynomial normalization and a polynomial bound on the Lipschitz constant on the interpolated domain suffice. The phase register and its controls use logarithmic space.
* Use the exact-block completion argument in the cited procedure. The nesting depth is constant, so even the square-root losses in comparing completions can be paid with inverse-polynomial accuracy. The blocks above have their stated mathematical errors **before** the separate gate approximations. Work can be reused across successive simulated gates by telescoping against clean work on the ideal incoming state. No discarded outcome is conditioned on. Controlled subcalls use ordinary reversible controls and additional logarithmic work at most.

In the orthogonal coordinates of $P$, exponentiate Hermitian generators for single-qubit gates, controlled flips and diagonal phases, restricted as specified below. On the full cube, for example, use $`e^{-i\pi H}`$ with
```math
 H=\tfrac12(I-(X_j+Z_{e_j})/\sqrt2),\qquad
 H=\tfrac14(I-Z_{e_i})(I-X_j)
```
for a Hadamard and a controlled flip respectively, with $`i\ne j`$. Use $`\Pi`$ for identity on the span, $`K_j`$ for $`X_j`$, and symmetrize the second product when using approximate blocks. On every complete edge the ideal evolution is exactly the desired gate. On an orphan vertex the restricted Hamiltonian still gives a unitary evolution. Every operation is block diagonal on the matching, allowing singletons. An independent ancillary control of a parity phase is also available. The error of each simulated gate from the exact restricted one is $`O(n^{-17})`$ plus the separately chosen synthesis error by integrating the difference of the evolutions at bounded time. Reversing the printed circuit gives the actual inverse including any residual work.

## Where the computation runs

For $`M\le 2^N`$ solutions the probability of any survivor at width $`m>2N`$ is at most $`2^{-N}`$, by the union bound at each such width. Divide by the forced mass for the conditional statement. Thus we can reject these widths. Except on negligible additional mass the first $m$ rows have full rank, $`d=n-m`$, and the [surjectivity tests for the covers](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md#producing-the-covers) pass. Include also surjectivity onto the first $`s=\lceil20\log_2 n\rceil`$ padding coordinates. These tests use only a polynomial number of coordinate sets of logarithmic size, with failure before conditioning bounded by a polynomial times $`2^{-d}`$. A failure of any of these public checks can use a fair fallback. A successful check need not certify a surviving word.

There are $`2n-1-m`$ unused independent rows. Their contents have no effect on which words survive or masks are forced. In any fixed initial kernel coordinates, read $`d+\lfloor n/4\rfloor`$ independent $d$-bit columns from these rows and take the first successive rank increases until a basis is obtained. Failure costs at most $`2^{-\lfloor n/4\rfloor}`$ by a union bound over nonzero annihilators. Invariance under the general linear group gives an exactly uniform basis on success. A further unused row gives an independent $d$-bit translation $a$. This randomness is already included in the public input. Do not discard a particular basis on account of a guessed computation path.

### Translation across missing vertices

For each good used prefix having a survivor, fix one survivor independently of $R$. The [prescribed-point estimate](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md#coverage-at-a-prescribed-point) gives, for its free address $`y_*`$,
```math
 \Pr_R[y_*+z\notin W]=O(n^{-20})\quad(z\ne0\text{ fixed}),\qquad
 \mathbb E_R\eta\le O(n^{-20})+2^{-d},\quad \eta=1-2^{-d}|W|.
```
The cover itself is independent of $a$. Compute with logical address $`u=y+a`$, multiplying each sign by the corresponding known constant sign. Let the logical circuit depend on $R$, but be independent of $a$. The full-cube uniform input is unchanged by translation.

To compare a logical gate on the full cube, extend the ideal restricted gate by identity on missing coordinates. The difference on the ideal incoming pure state has squared norm at most four times the mass on edges with a missing endpoint, counting singletons as needed. For fixed $R$ each logical endpoint is missing with probability $`\eta`$ over $a$. The expected squared loss per gate is at most $`8\eta`$, even with entangled logical bits. Use the **same translation** throughout with the ideal incoming state at every comparison. For $T$ gates the mean squared norm difference is at most $`8T^2\eta`$ by telescoping and Cauchy–Schwarz. This step is [TwirlingObliqueClauseSigns.translated](../lean/TwirlingObliqueClauseSigns.lean). No independence of consecutive hits is asserted.

Project this comparison onto the present coordinates and apply $P$. The [initial state estimate](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#from-the-label-to-the-right-neighbor) bounds the extra norm cost from the actual input $o$ by $`O(n^4\sqrt\eta)`$. Thus $`T\le n^3`$ is safe in mean norm, including synthesis and gate errors.

### Obtaining one translated neighbor

Now invoke the hypothesis $`\mathrm{SAT}\in\mathrm{BQP}`$. Use ordinary prefix fixing to compute the lexicographically first $N$-bit survivor $`x_0`$, padding set to zero, with probability at least $`1-N^{-10}`$ when one exists. Only the $N$ original coordinates of the at most $`2N`$ used rows are needed for this computation. They and the source can be compiled as constants. The decision calls with prefixes and parity checks have input size polynomial in $N$. Use a bounded number of repetitions for each, including on empty branches. Coherently implement the bounded decisions, copy the deterministic target output and reverse the computation. If the amplitude outside correct output has squared norm $`\epsilon`$, comparison with copying the fixed correct string costs at most $`2\sqrt\epsilon`$ in norm. All copying here uses **logical bits inside the data**.

Choose $k$ so the space including that copy and the gate count are each $`o(n)`$, with bounded-error gates compiled to sufficient precision. This is one fixed polynomial degree once the hypothesized algorithm is fixed. Initialize by logical Hadamards on the uniform vector. Then map $`(x_0,0^{d-N})`$ to $`y_*+e_1`$, where $`b+Ry_*=(x_0,0^{n-N})`$. This last operation needs no unknown constant. On the affine subspace of original words satisfying the hash with zero padding the rule is an affine injection computable by elimination. Extend a basis of its direction space and the corresponding image basis to bases of the whole $d$-bit space. Match one affine point to set the translation. If the affine subspace is empty use a fallback. This gives a reversible affine circuit of size $`O(d^2)`$. In particular the entire logical circuit so far meets the bound on $T$ and is independent of $a$. The chosen physical center is determined by the source and used affine rows alone.

The ideal physical label now reads $`y_*+e_1+a`$. Remove the translation one coordinate at a time, **bit one first**. Except when $`a=e_1`$, the initial offset from the center is nonzero and every offset after the first bit has first coordinate one. For fixed $a$ the sequence of offsets is independent of $R$. Hence the prescribed-point estimate covers every visited vertex except with total probability $`O(d n^{-20})+2^{-d}`$. Clearing the first bit last could run through the excluded origin.

### Erasing the direction

Prepare an auxiliary index uniformly on $`1,\ldots,d`$. For $`j\ne1`$ move from $`y_*+e_1`$ through $`y_*+e_1+e_j`$ to $`y_*+e_j`$. Flip $j$ before flipping one. Both the intermediate and final offsets are fixed nonzero vectors, so the union of failures again costs $`O(d n^{-20})`$. The phase for a full-edge flip can be fixed by exponentiating $`(\Pi-\widehat X_j)/2`$ at time $`\pi`$. The intended state still records the index. Simply ignoring that information would lose the constructive interference.

Let $`R_0`$ consist of the $s$ designated padding rows of $R$. Their values in $`b+R(y_*+e_j)`$ equal $`R_0 e_j`$. These columns are distinct and nonzero except with probability $`O(d^2 2^{-s})`$, by uniform orientation given surjectivity. This test can use a public fallback. Read those $s$ physical bits by controlled orthogonal parity phases in the $P$ coordinates. Use the public table of columns to subtract the index reversibly and undo the bit readings. This leaves all work clean on the ideal trajectory. The space is logarithmic. In particular there is no use of the unknown $`y_*`$ in the erase operation.

## From the endpoint to the price

Let $v$ be the uniform computational vector on the $d$ neighbors. On the event they are present, the [endpoint calculation](attaining-the-direct-return-bound-with-controlled-clause-reflections.md#from-the-label-to-the-right-neighbor) gives $`\|Pv-v\|=o(1)`$, viewing $v$ also as a restricted vector. Thus preparation approaches $v$ with clean work in mean norm. An additive $`o(1)`$ error alone would not establish (1). The missing scale comes from an exact invariant. Against **all** work, the projection norm onto the tilted true ray
```math
 G_*=\bigotimes_{j=1}^d
 \frac{|y_{*,j}\rangle+\tau |1-y_{*,j}\rangle}{\sqrt{1+\tau^2}}
 =|y_*\rangle+\sqrt d\,\tau v+O(d\tau^2)
```
stays at its exponentially small initial value under every exact physical data query and work gate. The work vector can change. Make the total error in synthesizing the physical queries $`o(\sqrt d\,\tau)`$. The expansion and the triangle inequality now force raw center amplitude of norm at least $`(1-o(1))\sqrt d\,\tau`$ in mean. Squaring and verifying gives the lower bound in (1). Every step has a worst-case clock on all inputs, irrespective of its contribution to the conditional probability.

For the coherent sign test, compute validity from the raw word reversibly and tag it on the supplied mask only if valid. Use a fair answer on the invalid subspace. Keep the clock, preprocessing and response work and apply the whole inverse in the [coherent extraction](one-witness-from-the-average-over-forced-histories.md). With the pre-mask seed fixed, the compiler does not need to see the superposed mask or polarity. In particular the contribution from failed words to the clean signed amplitude cancels. No witness, chosen successful history or normalized successful branch is supplied.

## Finite controls

[The replay](../experiments/rotating_a_small_bias_family_of_oblique_clause_signs.py) uses eight physical variables, three active affine rows, five free bits, two prescribed original words in separate trials, and an unsatisfiable trial. The first triple has odd parity from the hash. Three of its four remaining patterns are forbidden on each satisfiable example. Two overlapping triples pin five padding bits. This gives $`4103`$ activation names and $`15356`$ base clauses on each satisfiable trial. This small instance uses a direct intersection of two actual violation sets per tile and positive unions to obtain the two sides of every reading. Its common cover has 21 of 32 free words. The [shifted-pattern test](orienting-the-free-coordinates-from-unmodified-ternary-reflections.md#numerical-controls) separately checks the general reading mechanism.

A four-item computation uses one phase search step from the printed triples. The logical circuit before deleting vertices returns the required neighbor on all 32 translations for each satisfiable source. The full compressed circuit at translation three, using the exact uniform sign average, gives signed raw probabilities $`0.0808571`$ and $`0.0658812`$ respectively. The unsatisfiable trial gives zero. The inverse uses the full 256-dimensional preparation matrix with its index, the response coin and both polarities on 64 low masks. The five runs also check all 1,280 candidate extensions over two further masks, two polarities and both printed choices. No large synthesized circuit is simulated.

* On the first live example, fields of sizes eight and 256 give biases $`0.5,0.015625`$ with maximum edge operator errors $`1.28772,0.05127`$ rounded up. The exact uniform control has edge error below $`2\cdot10^{-14}`$.
* Starting just at the first orthogonal neighbor, the direction register retains mass $`0.8`$ off zero without erasure. Erasing raises the raw hit from $`0.0135784`$ to $`0.0678112`$. The same test reverses the order of two flips and loses the intended endpoint. A different invertible basis keeps all five neighbors but only one of four required intermediate vertices. A check of the final neighbors alone would miss this failure.
* [Lean 4.19](../lean/TwirlingObliqueClauseSigns.lean) checks the two estimates at trust zero with `propext`, `Classical.choice` and `Quot.sound`. Build [OverlappingViolationSubspaces](../lean/OverlappingViolationSubspaces.lean) to `OverlappingViolationSubspaces.olean` first and put its directory on `LEAN_PATH` alongside Mathlib. The circuit construction and the conditional implications are mathematical arguments.

The remaining burden is a public computation providing the orientation on every satisfiable source. Equation (1) uses the assumption of a SAT algorithm precisely at the logical prefix-fixing step. The reduction makes a converse impossibility claim against this restricted model consequential. It gives no proof of either class relation and does not supply the missing computation.
