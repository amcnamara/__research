# Independent field errors in the original planar SAT readout

**Theorem (9 December 2026).** Let \(H\) be a connected loopless cubic planar graph on \(n\) original vertices, with parallel edges allowed. In the prescribed buffered SAT construction, independently change each of the \(N=19n\) effective fields from zero to one with probability \(\eta\). Sample the ordinary reference normalized at that particular frame. Let \(S_H(\eta)\) be the probability that the occupied original vertices contain a maximum independent set of \(H\). The readout may delete any original vertices and reoptimize every private interior. Both numbered physical printers have this same probability. Write \(q=(524643/134217728)^{2N+31}\) and \(\epsilon_N=2^Nq\).

* For \(0\leq\eta\leq1\), the worst-case success over original graphs stays bounded away from zero through \(\eta n=O(1)\). It is at least inverse polynomial through \(\eta n=O(\log n)\). Both scales are necessary for a guarantee on all growing inputs. A simple cubic planar family on \(24k\) vertices has failure of order \(\eta n\) in the rare-error regime, up to the additive thermal error \(\epsilon_N\).
* On **every connected cubic bipartite** input the same two scales hold at either end of the noise interval with \(t=n\min(\eta,1-\eta)\). For \(t\leq1\), failure is between \(c t^2\) and \(C t^2+\epsilon_N\) for absolute positive constants and all sufficiently large \(n\). For growing \(t\), success is \(\exp(-\Theta(t))\). Every ground configuration under any single field error still projects to a full original shore. The two-error effect already occurs on the ordinary cube.
* At \(\eta=1\) success on the \(24k\)-vertex family is \(\exp(-\Theta(n^2))\). On a two-vertex cubic multigraph success increases between \(\eta=1/4\) and \(1/2\), even at the registered positive temperature.

The fields are the parities of the private buffer bundles. One can realize the experiment by drawing independent effective bits, choosing the three private bundle parities at each vertex equal to its bit, and drawing uniform named preimages. This gives zero hot imbalance. Other fixed private coordinates enter the ordinary loss through an additive constant. The sector flip of the supplied-frame amplifier acts only on centers and preserves the logical readout. Access to an exact ordinary conditional draw is a premise. Uniform sampling of all named frames gives the earlier fair-field law for this statistic. Erasing the frame inside the partition function instead gives the earlier zero-field planar cut model. [Construction and numbering](maximum-independent-sets-in-prescribed-buffered-planar-sat-fibers.md) · [Uniform frames, erased frames and original-vertex tests](the-original-independent-set-after-uniform-buffered-sat-frames.md)

## Original vertices at one field error

The expanded graph replaces each old edge \(uv\) by \(u,a,b,v\), with a five-vertex ornament attached to each path site. For effective fields \(z\) the logical weight is proportional to \(q^{E_z(x)}\), where
\[
 E_z(x)=-\sum_i(1+4z_i)x_i+2\sum_{ij\in E}x_ix_j .
\]
The equal number of named preimages at each logical word cancels within the frame. A nonground word has an integral energy gap of at least one, hence total conditional probability at most \(\epsilon_N\) on every frame. The table below gives the change in minimum interior energy at fixed original endpoint bits \(s,t\), after adding back the constant four. The ornament order is its attachment, the two endpoints of its subdivided edge, and the other two vertices. The clean minimum is \(-5+st\).

| Single high field | Change plus four |
|---|---|
| Path site next to \(s\), next to \(t\) | \(2s-st,\ 2t-st\) |
| Five sites of the ornament on the \(s\) side | \(t-st,\ 0,\ 0,\ t-st,\ t-st\) |
| Five sites of the ornament on the \(t\) side | \(s-st,\ 0,\ 0,\ s-st,\ s-st\) |

In particular the four minima when the path site next to \(s\) is high are \(-9,-9,-7,-7\) in order \(00,01,10,11\), with three minimizing fillings in each case. The checker enumerates all 212,992 interior, endpoint and clean/single-field combinations. Lean 4.19 checks the floor and its attainment at each of the thirteen field settings, the rise of two, and attainment of the least relative change at an opposite endpoint pair. [Exact enumeration](../experiments/check_independent_field_errors_on_original_planar_sat_vertices.py) · [Lean proof](../lean/OneFieldInTheBufferedPlanarEdge.lean)

Let \(T\) be the occupied original set. Minimizing the clean energy over the interiors gives
\[
              -5|E(H)|-|T|+e_H(T).
\]
Deleting at most one endpoint per internal edge produces an independent subset of size at least \(|T|-e_H(T)\). Equality in the clean optimum value follows by choosing a maximum independent set of \(H\). Thus a clean ground draw yields an original optimum by elementary deletions on any \(H\). The all-clean event gives \(S_H(\eta)\ge(1-\eta)^N(1-\epsilon_N)\). If the per-frame source were efficient, independent repetition and selection of the largest resulting independent set would give polynomial-time randomized recovery at the inverse-polynomial scale. The source is supplied in this implication.

In a cubic bipartite graph the shores each have size \(n/2\). Any independent set of that size meets every edge exactly once by regularity, so connectedness makes it one of the two shores. A clean ground \(T\) contains such a set. Adding \(j\) vertices from the other shore gives \(|T|-e_H(T)=n/2-2j\), forcing \(j=0\). Under a single interior field error each table entry above is minimized at one of the two opposite endpoint pairs. One of the clean shores therefore attains both minima simultaneously, so every perturbed minimizer is still a clean minimizing original set. A single original field adds \(-4x_v\), minimized on the shore containing \(v\). This proves
\[
            1-S_H(\eta)\ \leq\ \binom{N}{2}\eta^2+\epsilon_N .
\]
On any cubic expanded graph \(E_z(x)=E_{1-z}(1-x)+\text{constant}(z)\), by expanding the edge terms. The complement of a shore is a shore. The same upper bound holds with \(1-\eta\) on cubic bipartite inputs.

## Suppressing a member of each shore

Condition on all fields and on all other old spins. If an old vertex \(v\) has low field and one incident edge has just its nearer path field high, the odds that \(v\) is present are at most \(a=4096q\). The edge partition ratio for adding \(v\) is at most \(4096q^2\) by the rise of two and its 4,096 possible interiors. Every other edge ratio is at most one by pointwise comparison, and the old-site factor is \(q^{-1}\). These conditional inequalities survive averaging over any as yet unrevealed original sites. The probability of this triggering field pattern is \(p=\eta(1-\eta)^{12}\).

Fix a perfect matching of the bipartite cubic graph, which exists by Hall's condition and regularity. For either designated shore there are \(n/2\) independent triggers on the matching edges aimed at that shore. Conditional on \(K\) triggers, joint presence of all those vertices has probability at most \([a/(1+a)]^K\) by successive conditioning. At least one whole shore must survive. Conversely, aim \(\lfloor n/4\rfloor\) matching edges at each shore using disjoint edges. When both groups have a trigger, choose one in each using their fields. Both vertices are absent with conditional probability at least \((1+a)^{-2}\). Consequently
\[
 S_H(\eta)\leq 2(1-p/(1+a))^{n/2},\qquad
 1-S_H(\eta)\geq (1+a)^{-2}
        [1-(1-p)^{\lfloor n/4\rfloor}]^2 .
\]
Here \(p\geq 2^{-12}\eta\) for \(\eta\leq1/2\). The lower bound on failure and the single-error upper give the quadratic law.

For the other end require \(z_v=0\) and all 36 interior fields on its three incident edges high. In the complemented model \(v\) has high field and those three edges are clean. Adding the complemented vertex raises each clean edge minimum by at most one. Each edge partition ratio is at least \(q/4096\) and the old insertion factor is \(q^{-5}\). In the original model the odds of presence are at most \(b=4096^3q^2\). The trigger probability \(p'=(1-\eta)\eta^{36}\) is at least \(2^{-36}(1-\eta)\) for \(\eta\geq1/2\). The \(n/2\) events on a single shore again have disjoint field supports. For a lower bound on failure choose \(\lfloor n/16\rfloor\) old vertices on one shore and the same number of nonneighbors on the other. This is possible since the first group excludes at most \(3\lfloor n/16\rfloor\) of the opposite shore. Their field supports are disjoint even with parallel old edges. The displayed bounds hold with \(p',b\), and with \(\lfloor n/16\rfloor\) in the second bound. The all-high event supplies \(S_H(\eta)\ge\eta^N(1-\epsilon_N)\) on these inputs. Even circular ladders give an explicit simple growing family.

## A single error on a mandatory original vertex's incident edge

Start with a cycle of \(k\ge3\) original vertices. Attach one junction to each, two roots to that junction, and two private five-vertex subdivided \(K_4\) ornaments to each root. These are vertices of \(H\), before the separate twelve-site replacement of every old edge. The resulting \(24k\)-vertex graph is simple, planar, connected and cubic. Each private ornament contributes two independently of whether its attachment is forbidden. Selecting the junction permits at most nine pendant vertices including the junction. Leaving it empty permits ten independently of the cycle word, attained only by selecting both roots. Thus all \(2k=n/12\) roots belong to every old optimum.

Choose one distinct edge from each root to an attached ornament. Its near-path trigger above has probability \(p\), independently for all the roots. Therefore
\[
                 S_H(\eta)\ \leq\ (1-p/(1+a))^{n/12}.
\]
A missing triggered root alone prevents recovery. Combining this bound with the all-clean lower gives the low-noise scales and the linear rare-error loss.

For high noise, expose one pendant, including its 23 original vertices and all interiors of its 34 internal edges and its one edge to the cycle. These \(443\) field sites are disjoint between cells. If they are all high, the complemented spins have the clean law there conditional on the cycle endpoint. Fix that endpoint at \(c\). The best pendant value of \(|T|-e(T)\), with the edge to \(c\) charged, is ten. When both roots are absent it is \(9-c\). To see this, elementary edge deletions give an independent set of at least the same value, and an edge to an occupied boundary vertex can be repaired by deleting the internal endpoint. The independent optima follow from the pendant calculation above. Thus the conditional probability that both original roots are present is at most \(2^{443}q\) on this trigger, uniformly in the exterior. Independence of the fields gives
\[
 S_H(\eta)\leq [1-\eta^{443}(1-2^{443}q)]^k .
\]
For \(\eta\ge1/2\) this is exponentially small in \(n\). At \(\eta=1\) the complemented original set must avoid all \(2k\) roots for recovery. Its best achievable clean value is at most \(9k\), including the cycle vertices, since \(c+(9-c)=9\) per cell. The unrestricted optimum is \(10k+\lfloor k/2\rfloor\). The resulting success upper is \(2^Nq^{k+\lfloor k/2\rfloor}\). A single configuration with all original vertices occupied has probability at least \(2^{-N}q^{8N}\), since the energy range is at most \(8N\). Together these yield the stated quadratic exponent at the registered repetition count.

## Exact finite normalized laws and native words

For two original vertices with three parallel edges, the expanded graph has 38 sites. Group the 4,096 field masks per edge by their four conditional ground energies and multiplicities up to a common shift and factor. Keep the entire field Hamming-weight histogram in each of the 64 classes. Combine three such masks and two Bernoulli old fields, dividing the ground mass of successful old words by that particular frame's total ground mass before averaging. The resulting ground probabilities differ from the registered positive-temperature probabilities by at most \(6.16\cdot10^{-247}\).

| \(\eta\) | 0 | 1/16 | 1/4 | 1/2 | 3/4 | 15/16 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Delete-only success, rounded | 1 | .938497606162 | .759575775416 | .777144101339 | .876691695140 | .988252142678 | 1 |

On the eight-vertex circular ladder, summing all 256 original words at each field mask with up to two changes gives the exact ground failure coefficients \(124986912/95557\) at zero and \(16\) at one. These multiply \(\eta^2\) and \((1-\eta)^2\), respectively, in the expansions at the endpoints. The respective numbers of two-error masks where every ground projection fails are 216 and 16. The calculation includes the actual interior multiplicities.

For the 38-site graph a seeded \(\eta=1/8\) draw gave four high fields. At the registered \(R=107\) exact rational conditional sampling returned an empty original pair. At an allowed numbering with the 38 centers first, the checker drew an entire named preimage at the sampled parities, optimized all 14,345 pivots, and filled every private variable of both native formats. The ordinary loss was 3,783. Evaluating all 8,176,650 and 10,758,750 actual indexed clauses in batches gave 42,867 failed clauses on each word, above 40,345.3125.

At \(R=8\) a second exact draw on the same field also returned an empty pair. Both independently scrambled, parsed native printers recovered the chosen pinned parities and the same full logical word, before and after the center flip. The ordinary loss was 318. Reading every completed physical clause gave losses 3,581 on 671,460 clauses and 2,902 on 883,500 clauses. The native cutoff is 3,313.125 in both formats. All probabilities above concern the original-graph optimum after deletion. [Normalized counts and literal replays](../experiments/check_independent_field_errors_on_original_planar_sat_vertices.py)
