# What one additional mask phase does to the signed walk

December 16, 2026. QBIAS. Continue on the [connected parity and selector input](what-survives-after-separating-the-public-clause-penalties.md#a-connected-printed-input). The power argument there used a positive comparison at a flat shared bit. Now let amplitudes interfere, permit unequal weights there, and take **all** terminal work outcomes. A high-energy obstruction separates the initial state from the needed readout for the entire fixed pair of projector controls. One extra public diagonal unitary with polynomial period suffices to circumvent it on these inputs.

The restriction is on how the circuit uses the print. A direct reader using elimination and propagation already works on these same instances.

## Operation and guarantees

Use the same $r$-by-$r$ torus, $N$ of order $`r^2`$, the selector side $A$ including the bridge, and $Y$ the $`N-1`$ remaining color positions. Take polynomial-precision computable bridge weights for the constructive result. The width-two old history and the public switch lift are unchanged. The right sides on the parity triples can be shifted by any common change of bit origins, with the compatible bridge value. In particular a gauge change is allowed on the inferred masks. Write $`n=|A|+N-1`$. Let the diagonal $D$ be the product of the equal layer weights $`d_{|A|-1}`$ on the nonbridge part of $A$, any positive unit vector with both entries bounded below by a constant on the bridge, and $`d_{N-1}`$ on $Y$. Use the same separate Gram matrix
```math
 L=\sum_c G_c G_c^*,\qquad
 G_c=D^{-1}U\mathop{\rm diag}(h_c)UD ,
```
where $U$ is the normalized Hadamard transform and $`h_c`$ the actual violation indicator.

Let $J$ append fixed clean detector work without changing the data mask. Let $Q$ be a fixed projection with
```math
 J^*QJ=X=L/R,\qquad 1\le R\le\mathrm{poly}(N).
```
Require $Q$ to move each data mask by at most a fixed Hamming distance, regardless of the work values. This is true, for example, of a test of success after computing a sparse block and reversing the computation, with a shift by at most three per traversal. A direct construction is to append a uniform check label and a zero flag. For each clause let $`H_c=G_cG_c^*/R_0`$ for a common polynomial upper bound $`R_0`$ on the individual norms. Use
```math
 Q_c=
 \begin{pmatrix}
 H_c&\sqrt{H_c(I-H_c)}\\[0pt]
 \sqrt{H_c(I-H_c)}&I-H_c
 \end{pmatrix}.
```
Here $Q$ is controlled by the clause label, $R$ is $`R_0`$ times the number of clauses including the two pins, and $J$ includes the label preparation. Each block at fixed exterior mask is on at most eight data labels. The violation atom is rank one there. Computing the exterior-dependent vector and the scalar rotation to polynomial precision costs polynomially, as does reversing. No square root of the full Gram matrix is required. Use norm precision $`2^{-n}`$ over the whole bounded circuit when the issue is negligible amplitude.

Start with all $Y$ masks zero and clean detector work under $J$. Allow any initial state of the other data qubits and a separate controller, including joint pure states. This strengthens the lower comparison. In the constructive circuit we must compute the initial state from the public inputs. Each pulse chooses $`P=JJ^*`$ or $Q$ and applies
```math
 (I-P)\otimes V_0+P\otimes V_1
```
or its counterpart with $Q$, for arbitrary controller unitaries. These include ordinary phase rotations, reflections, controlled powers at their actual pulse cost, and coherent tests that remember every outcome. A controller-dependent choice of which projector to use can be compiled with two pulses. Ordinary measurements and resets on the controller may retain purifying copies. All the initial choices and matrices can depend on the whole public instance. The data and detector may only be addressed in this interaction through the two projections. In particular the individual check labels cannot be measured by the controller.

The trial ends with a full Hadamard transform of the data, requiring the correct primary word for a verified hit.

* There are connected instances of the stated family where **every** such sequence of polynomial length has hit probability at most $`\exp(-\Omega((\log N)^{3/2}))`$. The estimate is uniform in the signs, controller dimension and choices. It adds all work outcomes before any conditioning on success. Even a prescribed $Y$ word alone has this bound for a flat bridge. At unequal bridge weights we prove the partial bound with the larger aspect ratio $`N=\Theta(r^{10})`$.
* Give the same controller one additional fixed pulse on the data, with its controlled version. An explicit polynomial circuit using the same two projectors reads the full primary word correctly with probability $`1/2-o(1)`$. Its shift selection uses only triple supports. It works also without the extra sparsity used for the obstruction, on the connected family with the stated kernel.

In both cases test the old bits by the full independent transversal and use the [same forced-sign call](what-survives-after-separating-the-public-clause-penalties.md#the-new-operator-and-the-cost-of-the-call). This includes both width draws, inactive and active rows, verifying the lifted survivor, its full power tag, both polarities, fair signs on failure and controlled inversion of the whole computation. The upper bound on verified probability also bounds the conditional signed mean under this convention. The constructive trial gives at least $`1/288-o(1)`$ under the full new question law. A trial using the terminal garbage to answer without a verified hit is outside this comparison.

## Choosing a long acyclic neighborhood

Use $`m=\lceil C N\log N\rceil`$ random parity triples as in [the parent existence proof](what-survives-after-separating-the-public-clause-penalties.md#a-sparse-ball-in-the-actual-triple-moves). We can delete triples so that every collection of at most $`B=\lfloor\sqrt{\log N}\rfloor`$ remaining triples has acyclic bipartite incidence graph, preserving degree, connectivity and rank requirements. Here the bipartite vertices are the positions and the triples.

Indeed with probability tending to one every nonkernel word, reduced by the planted vector as in that proof to weight $w$, has at least $`c w\log N`$ violated parity checks. The same estimate holds for uncolored cuts of size $`w\le N/4`$ hit exactly once by an uncolored triple. Use the same lower bound on success per draw followed by a binomial tail and a union bound with sufficiently large $C$. Every colored vertex then has logarithmically many incidences as well.

With probability tending to one no two distinct incidence cycles of at most $B$ triples each share a position. Otherwise their union has $`j\le2B`$ triples spanning at most $`2j-1`$ positions. To see this, include all three incident edges of each triple of the union. The connected graph has at least two independent cycles and $`3j`$ edges. The union bound for fixed $j$ is at most
```math
 \binom mj \binom N{2j-1}
 \left(C_1(2j/N)^3\right)^j
 \le N^{-1}\exp(O(j\log(j\log N))).
```
This sums to $`o(1)`$. Also the probability of any repetition of a triple is $`O((\log N)^2/N)`$. Removing one triple from each short cycle could still remove many triples **at a third position** off their cycles. This cannot occur here. If two cycles have full incidence neighborhoods sharing such a position, the same connected union bound applies, even when the cycle edges themselves are disjoint. Thus the deletions touch each position at most once and cost at most $w$ in each robust test. Keep also the parent's small-set property, inherited under deletion.

## Where the low energies cannot go

Index a shell by the distance $j$ of its $Y$-mask from zero, in moves by parity triples with the bridge erased. The untouched register at a shell includes every left bit. Denote the shell projections by $`E_j`$. By [summing the four atom contributions](what-survives-after-separating-the-public-clause-penalties.md#block-contraction), the parity part of $L$ is $`W+K`$. Here $W$ is diagonal and $K$ has only moves by the full triples. These facts continue to hold at unequal bridge weights. The magnitude of each hopping coefficient is the geometric mean of the two corresponding diagonal contributions. The remaining part $`L_A`$ is positive semidefinite and preserves every $Y$ mask. Hence $L$ has bandwidth one in the shells.

On the annulus $`1\le j\le B`$, the weight $h$ of the $Y$-mask satisfies $`h\le3B`$. Choose a shortest sum of triples giving that mask. Some triple has at least two **private positions in $Y$**. In a tree component with two or more triples, root at a shared position. A most distant triple has two private positions. There are at least two such terminal triples, by considering the branches from a shared position. The bridge can spoil one private position of at most one such triple. In a singleton component the conclusion holds immediately. Private positions must both occur in the sum. Removing these two bits gives one summand in the diagonal rate of that triple, so throughout the annulus
```math
 W\ \ge\ \frac1{16}\frac{(N-h)(N+1-h)}{h(h-1)}
 \ \ge\ N^{2-o(1)}.
```
Here and below inequalities on a shell concern entries or the compressed operator there.

Compare the total diagonal contribution at a mask from edges toward **equal or greater** $Y$ weight. If such a triple contains no occupied $Y$ position, the rate is bounded by a constant using the adjacent binomial ratios, including the bounded bridge factor. A triple with exactly one occupied position has rate $`O(N/h)`$ and there are at most $`O(h\log N)`$ such triples by degree. No other triple qualifies. Thus this part of the diagonal is at most $`O(N\log N)`$, uniformly on the annulus.

Write $`Z=W+L_A`$. On the annulus the compressed hopping part satisfies
```math
 \|Z^{-1/2}K Z^{-1/2}\|\le N^{-1/2+o(1)} . \qquad (1)
```
Indeed orient each interior edge from smaller weight to larger, breaking ties arbitrarily. In the absolute quadratic form bound use Cauchy–Schwarz on the two lists of endpoint amplitudes multiplied by the square roots of the individual diagonal rates. The squared list on the sending side costs at most $`N^{-1+o(1)}`$ times the full $W$ form. On the other side the full $W$ form suffices. Multiply the resulting product by two and use $`Z\ge W`$. The proof needs no commutation of these two positive operators.

Let $S$ be the spectral projection of $L$ through $`N^{3/2}`$. Define $`u_j=\|E_j Z^{1/2} S\|`$ on the annulus. These numbers are polynomially bounded. In its interior,
```math
 u_j\le N^{-1/2+o(1)}(u_{j-1}+u_j+u_{j+1}).
```
For this, use $`ZS=SL-KS`$, apply the inverse square root in shell $j$, and insert $`Z^{1/2}`$ in the neighboring shells. The first term costs $`\|Z_j^{-1}\|u_j N^{3/2}`$, where $`Z_j`$ is the block of $Z$ on that shell. The second uses (1). Shrinking the interval by one on each side multiplies the maximum bound by at most three times the displayed coefficient. Iterating to the middle gives, for $E$ the projection through shell $`\lfloor B/2\rfloor`$,
```math
 \|[E,X]S\|\le\exp(-\Omega((\log N)^{3/2})). \qquad (2)
```
Indeed only two middle shells can contribute and every operator norm outside the indicated decay costs at most polynomial factors. This controls the whole low subspace with no multiplier for its dimension.

### A central terminal test has low energy

A terminal Hadamard outcome pulled back through the last Hadamards has uniform mask magnitudes. Tensor it with **any unit vector** of all remaining work, including the controller. Denote the vector by $g$. We need the two tests
```math
 h=J^*g\quad\text{and}\quad h=J^*Q g .
```
For each test $`\|Eh\|`$ is exponentially small, since the shell ball lies at $Y$-weight at most $`3B`$ and $Q$ moves Hamming weight only by a constant. Here the locality is in **Hamming weight**. The metric in (2) uses the compressed moves.

Also $`\|(I-S)h\|`$ is negligible at the scale of (2). To prove it, first restrict $g$ to masks having between one third and two thirds of the positions of each large part occupied. The complement has exponentially small norm in the smaller size by a binomial bound. Apply $`J^*`$ or $`J^*Q`$. For the next $B$ applications of $L$, all coordinates that arise still have weight between a fourth and three fourths of each large part. On this region all ratios on bounded changes are bounded by a constant. Each check has bounded norm on such inputs by its constant shift expansion, hence each application costs at most $`O(N\log N)`$ in norm. Apply $`L^B`$ and divide by $`N^{3B/2}`$ to bound the high spectral tail of the restricted input. Add the initial truncation error only once.

This is a band argument on the **tilted matrix**. Compare [Yu and Wei, Theorem 1](https://arxiv.org/pdf/2510.14160#page=3) on energy-space localization. Bounded Hamming changes here still allow coefficients depending on the weight of the entire mask. We use the two explicit estimates above without assuming a decomposition into uniformly bounded few-body interactions.

There are two additional partial readouts.

1. If $`N=\Theta(r^{10})`$, the unconditioned norm of $`L_A`$ is $`O(r^8)`$. Each of the $`O(r^2)`$ terms has norm $`O(r^6)`$ by the three-bit ratio and squaring. Thus it costs $`o(N)`$ even with no Hamming truncation on the left. The same proof works for $g$ uniform in magnitude on $Y$ tensored with arbitrary left and work states. The aspect change still leaves polynomial size and every sparsity and rank test on the color side unchanged.
2. At a flat bridge for the original $`N=\Theta(r^2)`$, use $S$ from $`W+K`$ alone. This operator commutes with $`L_A`$. Indeed $`L_A`$ commutes with the bridge translation because the unweighted Walsh violation matrices are convolutions and $D$ is flat on that bit. In $`W+K`$ the only actions outside $Y$ are identity and that same translation, with coefficients independent of the left masks. Thus $S$ commutes with $X$, the annulus proof uses $`Z=W`$ and $`[E,L_A]=0`$, and only the $Y$ weights enter the terminal argument.

Dropping the left Hamming test at the original aspect with arbitrary unequal bridge weights would need another justification.

## Interference, controller and both work directions

Grant [Gilyén, Su, Low and Wiebe, Theorem 17](https://arxiv.org/pdf/1806.01838#page=18) on projected singular-value transforms. Here we need a uniform estimate for the whole outgoing isometry with general controller unitaries. After $p$ pulses on incoming data and controller $`\xi`$, the outgoing vector has form
```math
 J f(X)\xi+QJ g_1(X)\xi .
```
The polynomials have controller-operator coefficients and degree at most $p$. Start with $`f=I,g_1=0`$. At scalar argument $x$, a $Q$ pulse sends the pair to
```math
 (V_0f,\ V_1g_1+(V_1-V_0)f)
```
and a $P$ pulse sends it to
```math
 (V_1 f+(V_1-V_0)xg_1,\ V_0g_1).
```
For every $`x\in[0,1]`$ the two vectors defining the plane can be realized by a unit ket $j$ and a projection $q$ with $`\langle j,qj\rangle=x`$. Hence $`\|f+xg_1\|\le1`$, by projecting back onto $j$. The second coefficient after a $Q$ pulse is
```math
 (V_1-V_0)(f+xg_1)+((1-x)V_1+xV_0)g_1 .
```
Its norm increases by at most two. Thus $`\|g_1\|\le2p`$ and $`\|f\|\le1+2p`$ uniformly, including both endpoints. There is no division by a small angle. In particular a controller can keep a superposition of schedules without a multiplier for their number.

For either adjoint polynomial $F$, the coefficients in its Chebyshev expansion on $`[0,1]`$ have operator norm at most $`2(1+2p)`$ by cosine integration. Set $`A_0=2X-I`$. Since $S$ commutes with $X$, the first-kind Chebyshev recurrence gives
```math
 \|[E,T_j(A_0)]S\|\le j^2\|[E,A_0]S\| .
```
Indeed the commutator obeys the same recurrence with forcing $`2[E,A_0] T_l(A_0)`$ at step $l$. Propagate the initial commutator by the second-kind polynomial of index $`j-1`$, and the forcing at $`1\le l\lt j`$ by that of index $`j-1-l`$. The second-kind norm at index $k$ is at most $`k+1`$ by the finite sine sum. This gives $`j+2\sum_{l=1}^{j-1}(j-l)=j^2`$. Thus (2) bounds $`\|[E,F(X)]S\|`$ with only polynomial factors. All these projections are tensored with identity on the controller.

For either terminal $h$ above, $`E\xi=\xi`$, and
```math
 \|EF(X)h\|\le
  \|[E,F(X)]S\|+\|F(X)\|\big(2\|(I-S)h\|+\|Eh\|\big).
```
Pair with the incoming unit vector and sum the two terms of the outgoing representation. Taking the supremum over the work vector gives the claimed estimate on the **total** probability of the terminal outcome. No assumption that the raw projector moves only by whole triples was made. Such an assumption actually fails below.

## An extra pulse and its cost

Number the positions and let $`w_i`$ be positive integers for which all signed sums on at most three different positions are distinct, including zero as the empty sum. For example use
```math
 w_i=\sum_{j=0}^5 b^j i^j,\qquad b\gt 12 n^5 .
```
Take the smallest such integer base. Equality implies equality of the power sums by reduction modulo the base, then equality of the two signed lists by the Vandermonde determinant on their union. Choose the first power of two $`K\gt 12\max_i w_i`$. This also gives distinct residues modulo $K$. Our extra unitary is
```math
 A_1|s\rangle=\zeta^{a(s)}|s\rangle,\qquad
 a(s)=\sum_i w_i s_i,\qquad \zeta=e^{2\pi i/K}.
```
It is a product of known single-qubit phases, independent even of which bits are in a triple. Powers and their controlled inverses cost at most $K$ uses, polynomial here. This uses large polynomial periods. We make no small-depth claim.

For a triple $m$ with the four forbidden parity atoms, let $`F_m`$ be the eight signed sums on it. Use the uniform state on $t$ modulo $K$ and $`u\in F_m`$. Apply
```math
 -\zeta^{-tu} A_1^t (2Q-I) A_1^{-t}
```
controlled by these registers and invert their preparation. Consider the compression to their initial state and the range of $J$. This is a block of a unitary. We use no conditioning on obtaining the block. The reflection in that input subspace is available by testing the clean controller registers and $P$ jointly.

Orthogonality selects just differences of $a$ in $`F_m`$, divided by eight. Compare [exact selection by a common diagonal cost](uniform-cost-phases-for-the-microscopic-cover-witness.md#exact-selection-of-simultaneous-interactions). Here the average is of **blocks** of the conjugated reflections. No commutation of the reflections is needed. In the clean compression every term changes at most three bits. The sole survivors translate by $m$, since only the four parity atoms have that scope. In the notation of the [block calculation](what-survives-after-separating-the-public-clause-penalties.md#block-contraction), their combined matrix element from $s$ to $`s\oplus m`$ in this average is
```math
 (-1)^{m\cdot T}\frac{r_s}{4R D_sD_{s\oplus m}},
 \qquad r_s=\frac1{16}\sum_{p\subseteq m} D_{s\oplus p}^2 .
```
Here $T$ is the true primary assignment. Its sign enters from the failed atoms at the print's actual polarity. The two endpoint summands alone give magnitude at least $`1/(32R)`$ by the arithmetic-geometric mean inequality. The entries in the two directions agree. Thus the sign of this Hermitian block, on the entire input space, is the signed translation
```math
 U_m|s\rangle=(-1)^{m\cdot T}|s\oplus m\rangle . \qquad (3)
```

For clarity, implement this step with the [usual singular-value sign principle](https://arxiv.org/pdf/1806.01838#page=27) as follows. If $V$ is the unitary just built, use the involution with off-diagonal blocks $`V,V^*`$ and a fresh plus qubit. Compress to that plus and the same clean subspace. The block is unchanged because it is Hermitian. The product of the involution with the clean reflection has phases $`\pm\arccos\lambda`$ on the plane of a clean eigenvector of block eigenvalue $`\lambda`$ and its image under the involution. This follows by resolving the image into its clean component and its perpendicular, and includes the one-dimensional endpoint cases. Estimate the phase to within $`1/(100R)`$, with constant failure below a quarter by using $`O(R)`$ controlled steps. For example the ordinary Fourier clock of length $M$ gives probability at distance $d$ in bins at most $`1/(4d^2)`$, by summing the geometric progression, so a sufficiently large constant multiple of $R$ suffices. Take a majority of the cosine signs using independent clocks on each eigenvector, apply that sign and undo the clocks. For error probability $`\epsilon`$ the norm error is at most $`2\sqrt\epsilon`$, uniformly in the two eigenphases and on their orthogonal sum. Polynomially many repetitions give exponentially small error, also with outside controls. This charges all sectors of every call to (3).

### Erasing the masks of the selected translations

Identify the parity triples from the public checks as [in the parent](what-survives-after-separating-the-public-clause-penalties.md#actual-passage-at-equal-layer-masses). Their overlap with the other clauses identifies the bridge. On the left try its two values, propagate the direct pins and the recovered padded implications and gates, and verify the resulting complete left assignments. The inactive choice works by construction. On the nonbridge left positions start in the Hadamard image of their known assignment. Start all color positions, **including the bridge**, at mask zero.

Choose any $`N-1`$ independent parity triples by binary elimination on their supports alone. Prepare uniform coefficients $`\alpha`$ on this basis. Applying (3) controlled by each coefficient prepares mask $`s=\sum_m\alpha_m m`$ in the color positions, with sign $`(-1)^{s\cdot T}`$. The coefficients still distinguish these masks. They cannot simply be thrown away.

Use
```math
 A_1 U_m A_1^* U_m |s\rangle
 =\zeta^{a(s)-a(s\oplus m)}|s\rangle .
```
The unknown signs cancel. The residue determines all three current bits on $m$. Use exact Fourier readout at period $K$ in the ideal circuit. Every color position occurs in the basis, since no coordinate vanishes identically on the span. Recover the coefficients by the public inverse linear map on this span, XOR them out of their original registers, and reverse the auxiliary computation and residue readings. Both the translation and erasure stages have polynomial total pulse count. All approximations can therefore be made with negligible cumulative error by telescoping on the ideal states.

The color register now carries the normalized signed sum over the row span. Its final Hadamard distribution is uniform on the two words differing by the kernel vector and satisfying the parity system. Exactly one passes the left checks jointly with the prepared assignment. This gives the stated whole-word and forced-sign probabilities. Use bounded loops for every parser, propagation, rank and arithmetic test on all inputs. Failure of a required test gives a fair answer. The circuit can retain its history and run backwards at the same cost. A direct reader could solve the entire affine part at once. The point of (3) is to exhibit the particular extra data access that changes the outcome on these instances.

## Checks and limits

[The explicit projection test](../experiments/crossing_a_parity_annulus_with_coherent_controls.py) at `c7e1d1262` uses eight primary bits recovered from a scrambled conflict graph. This smaller control replaces the large selector by one clause at the crossing. It uses nine parity triples, 37 clauses and two pins. The detector retains all 39 labels with both flag values, and the controller is a qubit.

* With flat bridge and then weights $`(0.6,0.8)`$, the first raw projection has norms $`0.080364506`$ and $`0.088412901`$ outside moves available in the clean compression. After 101 pulses the vector recurrences agree with direct propagation within $`4.3\cdot10^{-15}`$. Full versus clean probabilities are about $`0.0147633`$ versus $`0.0145120`$, then $`0.0128028`$ versus $`0.0124238`$.
* With period 8192 using powers of three for this small size, all nine filtered blocks have the required lower bound, sign and bit readout. After erasure the verified whole-word probability is $`1/2`$ at both weights. This evaluates the ideal character average by residues and the sign by its matrix, without simulating the long phase clocks.
* Separate rank tests at $`384,1536,6144`$ color positions used up to 16384 triples. On 48 selected acyclic neighborhoods per size the maximum ratio of the upward and equal-weight diagonal to the whole diagonal was $`0.251843,0.076819,0.020323`$ or less, respectively. This tests the estimate locally. The global girth claim uses the existence argument above.

[The Lean checks](../lean/CoherentParityAnnulus.lean) at `ce68ab2be` prove `inward`, `pulse` and `iterate` in `CoherentParityAnnulus` for the scalar bounds on shrinking shells and coefficient growth. The clean archive reproduced the Python output and passed Lean 4.19 with `--trust=0 -DwarningAsError=true` using `propext`, `Classical.choice` and `Quot.sound`. The operator, graph and circuit arguments are handwritten.

This leaves open a uniform initial correlation on arbitrary hidden four-site products. In particular, exposing individual check terms says nothing by itself about how to choose a short sequence when the local constraints do not reveal a spanning system of parity translations.
