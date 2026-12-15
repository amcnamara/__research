# One signed violation report and one translated report

On the connected family below the best probability of preparing a verified word in a particular one-report model is

```math
\left(\frac{8+\sqrt{63}}{16}\right)^r.
```

This even grants a read of every input bit except the $r$ tested names. A second report, translated by one publicly computed vector, permits probability one. Both probabilities are **before** any selection. We give the gates, their inverse and a common bounded clock on both answers. The existing classical reader already returns the unique word more cheaply. The result rules out this one use of the full failure vector for a general inverse polynomial guarantee. It supplies no new decision algorithm for SAT.

## Public input and direct reader

The algorithm receives proper signed triples, query site one and optionally its required value. It must output a word satisfying the triples and the pin. An answer is always checked on these sites, with no supplied representation of a matching.

Use the [switched graph clauses](reading-one-forced-bit-through-private-demand-blocks.md#one-direct-signed-decision) with $`r\ge4`$ pigeons and $`r-1`$ holes. Pigeon $i$, numbered from zero, sees three consecutive holes starting at $`i\bmod (r-1)`$. Call its three edge bits $a,b,c$ and its helper $y$. The first four pigeons on three holes at $r=4$ use the archived labels. For each pigeon add one fresh bit $l$ and just two clauses

```math
 (a\lor b\lor l),\qquad (\neg c\lor y\lor\neg l).
```

This gives $`5r+4`$ sites and $`15r+13`$ clauses. The three extra hole incidences go to distinct holes. Both occurrences of each added site have different signs and their scopes meet only there. Signs of all names may be reversed independently, and all names except the query may be permuted together with the clauses and literal orders.

At the active switch, the original requests need $r$ different holes. At the inactive switch, all edges, helpers and pads are zero before sign changes. Each fresh bit is then forced to one. Consequently there is one full satisfying word. Flipping the public switch sign exchanges the two trials. A wrong pin has no word.

The [existing reader](../experiments/visible_clauses_on_two_fixed_demand_matrices.py) at `f0ef8a9ad` still certifies this. On the bad trial the two new triples stay ternary. No binary conflict contains $l$, so a resolvent of a new triple with an old binary cannot create an extra pairwise conflicting request. The old requests and hole groups survive. On the good trial the original unit propagation extends to all the new sites. For search alone it suffices to try both pins and check the full propagated word.

For the preparation, identify the set $L$ of degree-two names, all fresh. Write $R$ for the remaining sites. Remove the incident pairs of clauses and run the same two trials on $R$ alone. Keep the first complete, checked assignment $`w_R`$. In each removed pair exactly one clause has both controls false at $`w_R`$. Call it first. Check opposite signs of the tested name, disjointness of all sets of four controls and their membership in $R$. This preprocessing uses no assignment on $L$. A direct classical continuation just sets each tested site to satisfy that first literal. The comparison gives the same public information to every procedure.

A malformed print, missing word on the reduced trial or failed local check can terminate with failure, padded to the same length. For general input length $N$ with explicitly indexed names bounded by $N$, the preprocessing needs at most $`O(N^3)`$ elementary comparisons and Boolean operations by repeated scans and sorting. The direct two-residue check is optional. It uses polynomial space and time by expanding the $`8\binom n3`$ potential triples on $n$ names.

## What a single report can change

Prepare the uniform superposition on all original sites. Let $`Y(x)`$ be the vector of their actual individual clause violations. The first operation leaves the computational word unchanged. Its normalized work state, including phases, can be any function of the *other* bits $`x_R`$ and $`Y(x)`$. This allows an arbitrary number of coherent uses of this same response and a retained flag for any discarded branch. It gives no unreported read of $`x_L`$. The second operation is an arbitrary unitary on all sites and work commuting separately with Pauli $X$ on each site of $L$. This includes any joint mixer diagonal in the $X$ basis and permits unrestricted control-dependent work on $R$. Measure the actual computational word and verify it. Intermediate flags may reduce accepted mass. A postselected law must be multiplied by the probability of reaching it. Replacing the measured word by a new classical computation is outside this comparison.

Fix $`x_R=u`$ just for analysis. A fresh bit can affect the report precisely when the other two literals of at least one incident clause are false. Call the set of such bits $`A(u)`$. Its indicators are independent under uniform $u$ since all four controls per bit are disjoint. The activation probability is $`1-(3/4)^2=7/16`$. Regardless of the work, each inactive qubit is still in the plus state at this fixed $u$.

Write $S$ for the subset of minus signs in the $X$ basis on $L$. The joint probabilities $`p(u,S)`$ of a hypothetical measurement on $R$ in the computational basis and $L$ in this basis just before the mixer obey

```math
 p(u,S)\gt 0\ \Longrightarrow\ S\subseteq A(u),\qquad
 \sum_S p(u,S)=2^{-\lvert R\rvert}.
```

The mixer preserves the marginal $`p_S=\sum_u p(u,S)`$, even if it coherently changes $u$. For output $`w_L`$, all change-of-basis entries have magnitude $`2^{-r/2}`$. The triangle inequality on the remaining vectors gives the first step below. For $`t\ge1`$, Cauchy–Schwarz gives the second.

```math
\begin{aligned}
 \Pr[\text{verified}]
 &\le 2^{-r}\left(\sum_S\sqrt{p_S}\right)^2\\[0pt]
 &\le 2^{-r}\left(\sum_S p_S t^{\lvert S\rvert}\right)
              \left(\sum_S t^{-\lvert S\rvert}\right)\\[0pt]
 &\le\left(\frac{(9+7t)(1+1/t)}{32}\right)^r .
\end{aligned}
```

The last line uses $`\lvert S\rvert\le\lvert A(u)\rvert`$ and the two binomial expansions. Set $`t=3/\sqrt 7`$. This is a joint estimate. Even if the mixer can target *any* of $D$ accepted patterns on the measured sites, multiplying the displayed bound by $D$ suffices. The current instance needs only $D=1$.

## Attainment and the effect of one translation

Use $w$ to denote the required whole word in the analysis. For each fresh bit with its first clause active at $u$, phase by minus one on violation of that clause. When only its second clause is active, phase by minus one on *nonviolation* of the second. Otherwise do nothing. The choice of firing clause uses only $u$. These gates apply $`(-1)^{x_l\oplus w_l}`$ on active cells. Compute and uncompute the raw reports, without measuring. Just after the phase the $X$ label on $L$ is precisely $`A(u)`$ with scalar sign $`(-1)^{\sum_{l\in A(u)}w_l}`$.

At each cell, conditioned on its $X$ label, the four controls now occupy the normalized uniform superposition on its seven active or nine inactive addresses. Map this state to the four corresponding computational bits of $`w_R`$. A Householder reflection in the normalized difference suffices for each of these two constant-size maps. Apply Hadamards and fixed flips to set the remaining plus sites in $R$ to their bits of $`w_R`$. All the controlled maps commute with each tested $X$. They align the work without discarding information, since the separate label sectors remain orthogonal. The measured targets now have product law. For a single site the probability of the required bit is

```math
 \frac12\left(\sqrt{9/16}+\sqrt{7/16}\right)^2
 =\frac{8+3\sqrt7}{16}.
```

For the second preparation choose one of the two controls in every first clause and let $d$ flip those controls simultaneously. Use the exclusive-or of that first clause's two violation bits in $`Y(x),Y(x\oplus d)`$ for the phase. For each cell the unflipped control literal decides whether exactly one address exposes $l$ or neither does. Consequently the same sign computation works, now with exposure probability exactly one half. Conditional on the $X$ label, three controls are plus states and the last is a known bit. Map them to their required values using Hadamards, fixed flips and a flip controlled in the tested $X$ basis. The two equal amplitudes return $`w_l`$ with certainty. This is one simultaneous translation of the **original** rows. It changes the information granted at the first operation.

The circuit can be generated uniformly from the parsed input. Controlled Boolean operations, Hadamards and signs suffice exactly for the translated case. For the sharp one-pass comparison we describe the constant real unitaries explicitly. [Dawson and Nielsen, Theorem 1 and its fixed-dimension implementation](https://arxiv.org/pdf/quant-ph/0505030#page=4) permit inverse-closed finite gates with polylogarithmic synthesis cost per fixed-size gate to operator error $`\eta`$. One can compile each conditional control map on the four rest bits separately, controlling the resulting gates in the tested $X$ basis and retaining the relative scalar phases. Equivalently use a constant-size two-level decomposition and controlled single-qubit rotations. Keeping each control exact preserves the commutation premise. Telescoping adds at most the sum of gate errors to state distance. Precision exponentially small in $r$ therefore costs polynomial work, including for relative comparison with the exponentially small optimum. The exact value is in the real-unitary model.

## Time and verification

Each preparation uses one or two complete reversible clause scans and their inverses, $`O(N)`$ workspace and gates after preprocessing with named circuit wires and the fixed-size ideal gates. Copy the final truth of the original conjunction and pin into a flag and uncompute its clause scratch. The inverse of this entire attempt reverses the verifier, control maps, phases and initialization. Use the same clock on an unpinned instance or either pin. Even on the wrong pin run the preparation from the unpinned input and let the final test reject. A model that fixes only the switch initially and keeps the four controls per cell uniform has the same one-report bound.

We grant [Brassard, Høyer, Mosca and Tapp, version 1, Theorem 3](https://arxiv.org/pdf/quant-ph/0005055v1#page=8) for amplitude amplification. Its unknown-rate search can run forever at zero. That changed the test to the [bounded coherent clock](coherent-collision-testing-at-the-original-herald-rate.md#amplification-with-the-original-work-retained) from `a6869cac4`. For a power of two $B$, coherently choose $`0\le j\lt B`$ uniformly and retain the clock with all work. Use $j$ Grover steps after the initial attempt. At raw probability $p$ the measured rate is

```math
 \frac{1}{B}\sum_{j=0}^{B-1}\sin^2((2j+1)\arcsin\sqrt p)
 \ \le\ 4 B^2 p .
```

The longest branch takes $`2B-1`$ attempts or inverses and $`O(B)`$ reflections and comparisons, each with at most linear additional work on the attempt space plus clock bits. Including discarded executions, $T$ repetitions cost $`O(TB(N+\log B))`$ ideal gates after preprocessing, with success at most $`4TB^2p`$. No polynomial choice salvages the one-report rate. The translated case accepts exactly on the living side for every length. The dead pin accepts with probability zero.

## Comparison and checks

Searches included Fourier sampling of juntas, influence of a set, single-layer QAOA, phase separators, SAT amplitude amplification and coherent residual filters. The [Fourier influence argument, Proposition 25](https://inspirehep.net/files/5ad2f26ef04b0a7f59e2a836fc4042c4#page=22) suggests reading whether a single variable occurs in a Fourier sample. Here a marginal estimate loses the exponential bound. The assignment of control words to **sets** of visible names gives the required moment. [Bridi, Marquezino and Ambainis, version 3, Definition 2 and Theorem 2](https://arxiv.org/pdf/2610.30511v3#page=10) give a structural dependence condition for unbiased mixers in single-layer QAOA. Our unrestricted operations within each $X$ sector need not preserve the uniform amplitude at the target before the score. The [old residual interference bound](original-clause-interference.md) allows free conditioning and fixes the last Hadamards. Here the last operation can coherently erase the dependence on the controls. The rate is charged before conditioning. No priority claim follows.

[The checker](../experiments/preparing_a_verified_witness_from_the_signed_public_input.py) reuses the exact twenty-site source, tests the two actual affine systems on the enlarged twenty-four-site input and runs the direct signed reader on every size. It reconstructs all orientations without the printer metadata, forms each $`32\times32`$ local operation, tests its adjoint, and scores **every** possible assignment of the remaining sites against the original signed triples. It iterates the four clock bins on those same amplitudes and compares with the archived trigonometric calculation.

| Sites | Clauses | Checked patterns per sign and preparation | One report | Four bins | Translated, raw and four bins | Wrong pin |
|---:|---:|---:|---:|---:|---:|---:|
| 24 | 73 | 16 | 0.984406 | 0.728997 | 1 | 0 |
| 34 | 103 | 64 | 0.976700 | 0.631812 | 1 | 0 |
| 54 | 163 | 1,024 | 0.961469 | 0.496811 | 1 | 0 |

The four-bin comparison can lower the rate of an already good preparation. At $`r=16384`$ the analytic one-report rate is about $`1.10\cdot10^{-28}`$, and this particular four-bin rate is $`2.31\cdot10^{-27}`$. No state vector at that size was constructed.

[Lean](../lean/SignedViolationVisibility.lean) checks the joint probability inequality and its specialized coefficient from the support implication and two generating functions. The quantum argument, compiler and activation calculation are outside this formalization. Both declarations pass Lean 4.19 at trust zero with `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/preparing_a_verified_witness_from_the_signed_public_input.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SignedViolationVisibility.lean
```

This retires the one-report uniform preparation on this family. Any transfer to a general verified producer still needs a source on arbitrary formulas, obtained without the classically solved remainder. Nothing here uses or proves a consequence of the external hypothesis $P=BQP$.
