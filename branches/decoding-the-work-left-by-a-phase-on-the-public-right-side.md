# Decoding the work left by a phase on the public right side

December 16, 2026. QBIAS, family 947. Can we read all the active affine constants in one phase, erase our work and get the first correct sign by interference on the free variables? Here is a restriction on that approach. It permits arbitrary processing of the signed formula and the hash matrix, including coherent processing after reading the constants.

* For small residual work, inverse-polynomial verified success on the actual forced histories requires a flat of solutions containing an inverse-polynomial fraction of all solutions. Given such a flat one residual dimension suffices. Obtaining its description uniformly is an extra problem.
* Every proper bounded-occurrence SAT input has a linear-size lift on which any such successful procedure must leave linearly many work qubits. With just those qubits one can guess its actual solution with inverse-polynomial joint probability, without the right side or the output data. The decoder of the work makes one additional inverse call and one forward call to the final controlled computation.
* On that lift retaining the right side costs the correct order of space. A second direct read can erase the record. The public problem allows that read.

The upper bounds apply to verified preparation giving the sign by computing the public label. They do not assume the other direction of [the signed extraction](what-one-inverse-at-the-original-forced-hash-recovers.md) preserves this form of access. A reader supplied by the latter implication may use the public input many times.

## A phase followed by a controlled computation

Let $S$ be the satisfying words on $N$ binary sites, $`W=|S|\gt0`$. In the [original history](one-witness-from-the-average-over-forced-histories.md#one-activated-input) fix all fields except the active right side $b$, which is uniform. This includes the public parity mask, trial bit convention, inactive rows and any independent classical coins. Write $`Hx=b`$ for the active equations. First take $H$ of full row rank $m$. Choose a complement $B$ without seeing $b$, so $`x\mapsto(Hx,Bx)`$ is invertible. Put

```math
 Q=2^m,\qquad D=2^{N-m},\qquad \mu=W/Q .
```

All vector spaces of indices are binary. Use characters $`\chi_t(r)=(-1)^{t\cdot r}`$.

1. Prepare any unit vector $`\psi=\bigoplus_t\psi_t`$, with $D$ labels $t$ and arbitrary work.
2. Apply $`D_b^t`$ at label $t$, a unitary representation in $b$. This includes applying $`\chi_s(b)`$ on a coherent label $s$, including parallel queries and translations in conjugate bases.
3. At each $t$ apply a contraction $`W_t`$ into the retained work, heralded by a physical flag. Keep **all** its work on that branch. Use a Walsh transform on $t$ to emit the free coordinates $`Bx`$.

Only step 2 depends on $b$ in producing this output. In particular step 3 preserves the control label until the final Walsh transform. The coordinate conversion, final verification and label computation can use $b$ directly. Take actual costs for all these operations. The proof allows unbounded processing in the first three steps. To use the decoder efficiently the controlled maps and the representation at a fresh argument must have efficient circuits, with reversible dilations of the heralded operations. Purify any discarded environment into the work when applying the result. A classical external choice independent of $b$ may instead be fixed throughout.

For its own right side the unnormalized retained vector at $x$ is

```math
 v_x=T U_x\psi,\qquad
 U_x=\bigoplus_t\chi_t(Bx)D^t_{Hx},\qquad
 T=D^{-1/2}[\,W_t\,]_t .
```

The row map $T$ contracts, and $`\sum_{Hx=b}\|v_x\|^2\le1`$ by the actual circuit. Let $`A\subseteq S`$ be any outcomes to count, for example exactly the source solutions whose right sides give forced signs. Put $`P=\sum_{x\in A}\|v_x\|^2`$, $`p=P/Q`$. Thus $p$ is a **joint** probability under the uniform right side. The circuit need never recognize $A$.

## A difference measurement

For an independent uniform $c$ of length $m$, use the retained work alone. Prepare uniform $t$, perform $`W_t^*`$, then $`D_c^t`$, then $`W_t`$, heralding both contractions. The adjoint uses inverse gates with the appropriate initialized and tested registers. Walsh measure $t$ to get $r$. The operation for this result given $c$, with $`(c,r)=(H\Delta,B\Delta)`$, is

```math
 L_\Delta=T U_\Delta T^*=
 \frac1D\sum_t\chi_t(r)W_t D_c^t W_t^* .
 \qquad (1)
```

For fixed $c$, $`\sum_r L_\Delta^*L_\Delta\le I`$, failures included in the accounting. This uses the original input to step 3 only through the adjoint. Neither $`\psi`$ nor a second copy of $`v_x`$ is needed.

Take $`h_x=U_x T^*v_x`$. Its inner product with $`\psi`$ is $`\|v_x\|^2`$, and $`\|h_x\|\le\|v_x\|`$. Cauchy and the representation law give

```math
 P^2\le\Big\|\sum_{x\in A} h_x\Big\|^2
 =\sum_{x,y\in A}\mathop{\rm Re}\langle v_y,L_{x+y}v_x\rangle .
 \qquad (2)
```

The diagonal contributes at most $P$. Off the diagonal apply Cauchy to the norms of $`v_y`$ and $`L_{x+y}v_x`$. For $`p\gt0`$ this yields

```math
 \frac1{Q^2}\sum_{x,y\in A,\ x\ne y}\|L_{x+y}v_x\|^2
 \ \ge\ \frac{(p^2-p/Q)_+^2}{p (|A|/Q)}
 \ \ge\ \frac{(p^2-p/Q)_+^2}{p\mu}.
 \qquad (3)
```

One factor $Q$ charges the original uniform right side, the other the new one. For each $x$ the differences counted are distinct, so this is a joint probability even if the decoder cannot invert a difference. [Lean](../lean/OffsetPhaseDifference.lean) proves the numerator estimate before division for $`P\ge1`$ using the real inner product, which includes realification of the complex spaces. Below that range the right side is zero.

## How much work can be compressed

Define the normalized additive energy

```math
 E= W^{-3}\#\{(x,y,z,w)\in S^4:x+y=z+w\}.
```

Take **any** projection of the retained work of rank $R$, the same at all right sides. Replace each $`W_t`$ by its projection and use $`v_x,p,L_\Delta`$ for the projected quantities. In (2) group by $`\Delta`$. For each difference the coefficient of $`\|L_\Delta\|`$ in the triangle bound is at most the number of its ordered representations in $S$, since $`\|v_x\|\le1`$. The sum over differences of the squared Hilbert–Schmidt norms is at most $`QR`$ by (1). Thus

```math
 P^4\le W^3 E Q R,\qquad p^4\le\mu^3 E R .
 \qquad (4)
```

If different unordered pairs of distinct words have different sums, call $S$ Sidon. Keep the weights $`\|v_x\|\|v_y\|`$ instead of bounding by one. The zero difference contributes $`P^2`$ to the sum of squared coefficients, the others together at most $`2\sum_{x\ne y}\|v_x\|^2\|v_y\|^2\le2P^2`$. Hence

```math
 p^2\le 3R/Q .                                                    \qquad (5)
```

The leading eigenspace of the successful work mixture is a valid choice of projection. These inequalities charge actual retained dimension, even if scratch space in the dilation is much larger.

## Returning to the forced histories

Use $`q=2^{\lceil\log_2(N+2)\rceil}`$. At any width the mass is at most $`5/q`$. The [original isolation calculation](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) gives forcing probability between $`3/(32q)`$ and $`18/q`$, and conditional on width at most $`\min(\mu,6/\mu)`$ by pairwise independence and the uniform mask. Keep **both** trial signs. On a successful verified word use its actual masked tag and trial convention, and on all failures use a fair sign. Then conditional correlation is conditional verified probability. The same comparison applies to counting the mass in the chosen work projection, whether or not the projection is efficient.

Suppose that conditional mass is at least $`\delta`$, inverse polynomial or larger. Assume proper bounded-occurrence formulas with all variables used. A greedy disjoint packing of $`\Omega(N)`$ clauses gives $`W\le 2^{(1-a)N}`$ for some fixed $`a\gt0`$. For $`K=10000`$, discard widths outside

```math
 \delta/K\le\mu\le K/\delta .
```

The lost joint probability is at most $`70\delta/(Kq)`$ by two geometric series. Inside this window a rank failure has probability less than $`2^{m-N}`$ at each width by a union bound, exponentially small. For the remaining draws take $A$ to count only forced successes. Thus $`\mathbb E p=\Omega(\delta/q)`$, setting discarded terms to zero. This argument permits arbitrary behavior at the discarded inputs, including widths exceeding $N$.

In (4), summing $`\mu^{3/4}`$ over the window costs $`O(\delta^{-3/4})`$ before the $`5/q`$ factor. Likewise summing $`\sqrt\mu`$ costs $`O(\delta^{-1/2})`$ in (5). For a common rank cap $R$ this gives, respectively,

```math
 ER=\Omega(\delta^7),\qquad
 R=\Omega(W\delta^3)\ \text{ on Sidon inputs}.                     \qquad (6)
```

For the unprojected measurement (3) take $W$ exponential in $N$. Discarding $`p\lt2/Q`$ also loses exponentially little. On the remaining draws the bound is at least $`p^3/(4\mu)`$. Hölder gives

```math
 \mathbb E[p^3/\mu]\ge
 \frac{(\mathbb E p)^3}{(\mathbb E[\sqrt\mu\,{\bf1}_{\rm window}])^2}
 =\Omega(\delta^4/q).
```

On a Sidon source with an efficient pair decoder, use the original formula and the observed nonzero difference to recover both words, check the pair and output one uniformly. This names the original word with probability at least half on the counted events. Thus conditional on forcing, the **joint** probability of verified success and of recovering the original word from its remaining work is $`\Omega(\delta^4)`$. Take the output word classically, uncomputing the extra verification scratch before discarding it. No postselection credit, knowledge of forcing, or use of the queried output bit is needed by the decoder.

## What small work would require from the clauses

Here the cross-field step is a structural implication. If $`E\ge1/J`$, [Reiher and Schoen, Theorem 1.2](https://link.springer.com/article/10.1007/s00493-024-00092-5) with parameter $`1/2`$ gives $`S'\subseteq S`$ with

```math
 |S'|\ge W/(2\sqrt J),\qquad |S'+S'|\le 2^{42}J^4 |S'|.
```

By [Gowers, Green, Manners and Tao, Conjecture 1.1 and Theorem 1.2](https://arxiv.org/pdf/2311.05762#page=1), at most $`L=2(2^{42}J^4)^{12}`$ cosets of one subgroup of size at most $`|S'|`$ cover $`S'`$. Some coset contains at least $`|S'|/L`$ of the points and has solution density at least $`1/L`$. On this coset apply the [affine conditioning bound](dense-affine-conditioning.md#the-separating-hyperplanes) to the actual signed clauses. A violated forbidden system has relative density at least $`1/8`$ when met. Some proper parity restriction excluding it increases solution density by a factor at least $`8/7`$. The depth through a complete flat is at most $`\log_{8/7} L`$, with at most seven choices per step. We obtain a flat contained in $S$ of size at least

```math
 \frac{W}{2\sqrt J\, L}\,2^{-\log_{8/7} L}.
```

By (6) inverse-polynomial score at polynomial rank therefore needs a satisfying flat of inverse-polynomial relative size. The final depth search is polynomial **given** the coset and a polynomial bound for $J$. The prior theorems applied to the unknown satisfying words do not provide a uniform procedure on the formula for finding this coset.

Conversely, given a satisfying flat of relative size $`\alpha`$, choose a section of $H$ on the flat by elimination, so the free output is $`u+Mb`$ for all attainable $b$. Extend the affine rule arbitrarily to every $b$ and verify afterward. Use uniform $t$, a known sign $`\chi_t(u)`$, and the offset phase $`\chi_{M^\top t}(b)`$. This gives the prescribed free output with one residual dimension. On rank failure answer fairly. At width $`\lceil\log_2 W\rceil+1`$ the chance of a unique survivor on the flat and none elsewhere is at least $`\alpha\mu(1-\mu)\ge\alpha/8`$, by summing over one survivor and subtracting ordered collisions. The width has probability at least $`1/(2q)`$ for large $N$. The conditional score is at least $`\alpha/288`$ up to exponentially small rank loss. The circuit never uses $W$.

For an unsupplied example, suppose such a flat exists and on every clause its three coordinates are nonconstant and pairwise distinct up to complementation. The projected direction must have dimension two, since full dimension would allow the forbidden pattern. The only possible parity constraint then involves all three coordinates, with value opposite to the forbidden pattern. Solving these public parity equations gives a flat containing the promised one and still satisfying every clause. More generally one can try a polynomial list of public systems, testing containment by elimination. Already a unique word has $`E=1`$ with no apparent way here to find its location.

Using a flat for a uniform preparation requires its public computation, the history conversion, basis, label and verification, plus the circuits and their inverses. Reversible execution applies a phase to the returned sign and reverses the full computation including the conditional fair coin. Its clean entry is the true forced sign times the verified probability. On inconsistent systems, dead histories or NO inputs the polynomial cap remains in force. To use only controlled signed clause reflections on the actual data, [the single-slope simulation](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md#a-comparison-of-algorithms) costs the additional factor $`\Omega(\ln^2(N)/N)`$ in success on the relevant full-rank widths, up to any prescribed inverse-polynomial additive error. Its inverse has to be paid as well. That simulation may use the right side again. The work bound here applies at the preceding preparation.

## Many solutions with unique differences

The elementary example appends all pairwise products to a vector of primary bits. Use four proper ternary clauses per multiplication, forbidding each wrong reading. If distinct words differ by $d$ on the primaries, choose $i$ with $`d_i=1`$, orient the first word by $`x_i=0`$, and recover every $`x_j`$ with $`j\ne i`$ from the product difference $`x_j+d_j`$. Formula constraints can restrict the primaries arbitrarily. One can add as many free primaries as original variables. This gives exponential witness count in the number of primaries at quadratic print size.

Here is a **linear-size** version. Grant the edge-code construction of [Sipser and Spielman, Lemma 15](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/expandersIT.pdf#page=6). The additional issue is whether a *difference* determines a pair with only a bounded number of product slots per edge.

Take a fixed $`0\lt\eta\lt1/10`$ with binary entropy less than $`1/4`$. Use a regular bipartite graph with $s$ vertices per side, fixed sufficiently large degree $k$ and second normalized singular value at most $`\lambda\lt\eta^2/8`$. Parallel edges are distinct. For square $s$ use the [powered lazy Margulis permutations](explicit-linear-regular-supports-for-every-signed-clause-table.md) as matchings between two copies, with a sufficiently large constant power. On the $k$ slots at each vertex require the same fixed binary linear code of rate at least $`3/4`$ and minimum weight at least $`\eta k`$ off zero. We can take $k$ divisible by four. Existence follows by the union bound over low weights with $`k/4`$ random check bits, so even exhaustive local design costs a constant. Each edge is one bit. The global code has dimension $`l\ge sk/2`$ by counting checks.

For an old input with $n$ variables choose $`s=O(n)`$ with $`sk/2\ge2n`$. By elimination take an information set of $l$ edge coordinates and impose the old clauses on the first $n$ of them. Use deterministic XOR chains for the checks and add a product bit for each pair of distinct edges at distance **at most two** in the line graph. All checks and products have unique extension. One can forbid wrong XOR gate triples directly. Pad shorter tests, such as the fixed final parity, by all polarities on other distinct existing edge bits using a bounded load, for instance by choosing slots at the same vertex. Every variable is used and degree stays bounded. Thus the number $N$ of variables and number of clauses are linear in $n$. On any YES input there are at least $`2^{l-n}=2^{\Omega(N)}`$ solutions. NO stays NO. Constants in the asymptotic construction are large.

To decode, take the edge difference $d$ of two distinct solutions. It is a nonzero codeword. Each component of its nonzero edges under ordinary incidence has minimum degree at least $`\eta k`$ on both shores. For shore sizes $`us,vs`$, the component has at least $`\eta ks\max(u,v)`$ edges and by the singular value bound at most $`ks(uv+\lambda\sqrt{uv})`$ edges. Hence $`\sqrt{uv}\ge\eta-\lambda`$, and both shores have size at least $`(\eta-\lambda)^2s`$. Any two such components have a cross edge in the original graph, since $`(\eta-\lambda)^2\gt\lambda`$ and the corresponding lower mixing bound is strictly positive. Consequently all nonzero edges are connected at line distance two.

Orient one nonzero coordinate, then propagate across these products. For nonzero $`d_i,d_j`$ the product difference gives $`x_i+x_j+1`$. For $`d_i=1,d_j=0`$ it gives $`x_j`$. We recover the first word on the entire distance-two neighborhood. If these values did not determine the whole codeword, there would be a nonzero codeword supported outside the neighborhood. The same two-shore argument between a component of that word and one of $d$ supplies a cross edge, contradicting distance greater than two. Gaussian elimination now recovers the two words, including a check of the original clauses, all auxiliary bits and the requested difference. Use the known layout of this reduction in the decoder. The layout is independent of a solution. The dimension bound (5) needs no layout at all and survives invertible affine relabeling.

By (6), inverse-polynomial conditional success on this lift requires $`\Omega(N)`$ retained qubits. This remains necessary even for a computation with unbounded advice about the formula alone. Recovery via (3) uses all the fixed history data except $b$, plus the charged adjoint and forward operations and this public decoding.

## What unrestricted work buys

With $m$ work qubits, recover $b$ by a Walsh transform of its uniform phase query. On that record and the formula find the first valid word in its bucket, set the phase for its free output and reverse the search. Reject empty buckets. This takes exponential time by enumeration, with polynomial scratch uncomputed. On success the residual state is the basis label $b$. An extra XOR from the public right side clears it exactly. Thus the proposed rank limit cannot hold after arbitrary direct reuse.

More generally, suppose an ordinary reversible procedure on that bucket makes verified outputs with probabilities $`a_{z|b}`$ at free words $z$. Run it from the recovered $b$, mark the verified branch with phase $`\chi_t(z)`$, then invert and test clean return on that branch. This implements the scalar $`\sum_z a_{z|b}\chi_t(z)`$ while retaining $b$. Uniform $t$ and the final Walsh give verified probability $`\sum_z a_{z|b}^2`$. On forced histories with $X$ survivors this is at least $`(\sum_z a_{z|b})^2/X`$. Since the mask forcing probability is at most $`1/X`$, $`\mathbb E[X\mid{\rm forced}]\le1/\Pr[{\rm forced}]`$. Thus conditional verified probability $`\delta`$ for the ordinary procedure gives at least $`3\delta^2/(32q)`$ by Cauchy, if it already fails on non-full-rank histories. Otherwise discard those first. The geometric small-occupancy tail and the rank estimate above make their total contribution exponentially small by splitting at $`m=(1-a/2)N`$. The entire controlled circuit and its inverse, including flags, are charged. This explains why a space-free lower bound for this phase access alone would have to address the full ordinary problem.

Grant also [the decoded interference guarantees, Theorems 3.3 and 5.2](https://arxiv.org/pdf/2611.12718#page=22). The former uses decoder block success and an offset average, the latter local graph hypotheses. Neither is a guarantee of a decoder for the printed formula here. The comparison above works with arbitrary controlled contractions and actual residual vectors. We have no uniform construction of the carrier flat, and no general way to produce the latent word in the large-work regime.

## Checks

* [The work-only circuit test](../experiments/decoding_the_residual_work_of_a_public_offset_phase.py) uses signed proper triples on six bits, including the pair products on three primaries. It enumerates 176 additive quadruples on eight words, 133 when one primary pattern is excluded and 512 on the eight-word flat. The dead case has no word. The replay uses 260 circuits, 2,100 leading work projections, 128 trial checks including both signs on 2,087 names, and full success and failure amplitudes. At width three on the open product example one noisy case gives $`p=0.385738896`$, joint distinct-difference probability $`0.091903933`$ against (3) giving $`0.026224371`$, and joint original guess $`0.045951966`$. Extra right-side access clears the ideal lookup in every tested case. This is finite circuit evidence with exhaustive lookup charged.
* [The local product test](../experiments/two_incidence_steps_to_decode_a_signed_solution_difference.py) takes the complete bipartite graph on two sets of four minus a matching, even parity at each vertex and signed variable changes. The small graph uses direct checks in place of the asymptotic mixing constants. Incident products alone on 36 variables give just 424 distinct sums for 496 pairs. All products through line distance two on 72 variables recover all 496, as do all products on 78. The two-step test also recovers all 378 pairs after one forbidden pattern and all six pairs when the old three bits are pinned. Contradictory input has no extension.
