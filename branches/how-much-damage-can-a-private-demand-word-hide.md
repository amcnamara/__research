# How much damage can a private demand word hide?

Fix one satisfiable system of the [masked family](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) at `a30a794a6`. Supply all multipliers, the unmasked equations and a feasible logical solution. Only the independent ternary masks are private. Measure losses on **every numbered signed clause**, including both banks, both primes and the entire header, with their actual multiplicities.

* Allowing up to one failed clause per two million still costs $`\Theta(N^2)`$ classical or coherent clause reads in the worst case at error at most one third. Even outputs that destroy the shared pins are covered.
* At the original strict $`3/32`$ cutoff, a single blind completion succeeds on every mask with zero reads. Retire the attempted transfer to this tolerance on the base print.

These are sufficient thresholds. No claim of an optimal intervening transition or of soundness on a regularized image follows. The original [exact output result](what-every-complete-demand-word-discloses-about-the-masks.md) `113a299ee` used the fixed false header to decode one position per copy. Here we can lose the pin itself.

## A disjoint test that survives header damage

Work only at three. In each packet the source literals attach to distinct vertices in the zero color class of the cubic bipartite graph. At one such vertex take the real and shifted groups of its source edge and both other incident real groups. Retain four positive nonemptiness clauses, the six implications on the source edge, and the eighteen exclusions of nonzero sums at the vertex. None of these 28 clauses needs the common false pin. Such tests use disjoint clause positions because no edge has two endpoints in this class and each vertex has at most one source. The underlying control names can coincide.

Choose any true real color $x$ on the source edge and any true neighbors $a,b$. Vertex exclusions require every true shifted color to equal $`-a-b\bmod 3`$. The source implications require the shifted color $x$ at false or $`x-1`$ at true. No assignment to the twelve colors passes the test at both input values. For a fixed candidate output, predict a true literal exactly when the test with true succeeds. If this prediction is wrong, charge at least one failed physical clause in that test. This works even if both tests would fail. Compare the prediction to the nominal signed letter evaluated in the candidate output to get the copy orientation. This last comparison uses the candidate's own site bits and constants, even when damaged. Quinary nonemptiness through an auxiliary prefix would not give this argument after losing the pin.

For any coefficient position let $x,y$ now count predicted positive signs among the 135 letters of its first and second copies respectively. The possible positive copy counts in these first two positions are zero, one and two. A third copy in the long convention is always negative. The following lower bounds on failed clauses at this coefficient are simultaneous, in order of positive count.

```math
                       x+y,\qquad 135-x+y,\qquad 270-x-y .
```

They add across coefficients. In particular swapping the two extreme counts forces total loss at least 270 on the two prints.

## How many mask vectors can one output serve?

Use $H$ private blocks with $s$ ternary rows each and $J$ public anchors of $m$ raw coordinates. Write $`P=HsJm`$ for the number of affected positions, including possible fixed entries, and $`k=HsL`$ for the independent trits. The anchor check rank is $`L=(d+1)s-r`$. Use exactly the [public zero-right-side equations](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md#more-public-interpolation-data). Select $s$ columns in every anchor where the upper extraction $V$ has full rank. Partition the $J$ anchors into four sets differing by at most one in size. Count $`B=HJs^2`$ tested entries over the four sets.

For any one set of $a$ anchors, all $`t=Has^2`$ tested coefficients are jointly uniform under uniform masks. Indeed $`a\le d`$. A failure of surjectivity at one private row gives a nonzero word supported on those selected coordinates and orthogonal to all mask generators. Its projected values divided by the public nonzero multipliers interpolate a polynomial of degree at most $K$. It vanishes at the other $`J-a\ge K+1`$ anchors. So the polynomial vanishes everywhere and the chosen invertible columns force the word zero. Distinct rows have independent masks. The four sets themselves need no independence. Since $`2d\le K\lt 2.56d`$, $`J=K+1+d`$ and $`d\ge66`$, each set satisfies $`a\le d`$ and $`2as\ge L`$. Thus $`t\ge k/2`$.

Let $W$ be one of the three displayed loss bounds at a uniform trit. For $`0\lt u\lt1`$,

```math
   \mathbb E\,u^{W/135}\le (1+2u)/3.
```

The sum of the three exponential terms is convex separately in $x,y$, so the maximum occurs at a corner of the square. The four sums are $`1+u+u^2,\ 1+2u,\ 2u+u^2,\ 1+u+u^2`$ in the order $`(0,0),(135,0),(0,135),(135,135)`$.

If total loss is at most $`\delta B`$, some set has sum of lower bounds at most $`\delta t`$. For a fixed candidate the chance on one set is at most

```math
 \left(u^{-\delta/135}(1+2u)/3\right)^t .
```

Every fixed $`0\le\delta\lt90`$ makes the base less than one for some $u$ close enough to one, by differentiation at one. Thus every successful candidate at that tolerance excludes all but an exponentially small fraction of masks. Equivalently, under the uniform prior the logarithm of the candidate list of compatible masks drops by a linear number of trits. No coordinatewise decoding claim is needed.

For $`\delta=45`$ and $`u=1/4`$ the base is $`2^{-1/3}`$. Summing over the four sets gives at most $`4\cdot 2^{-k/6}`$. By the [character bound](what-every-complete-demand-word-discloses-about-the-masks.md#independent-input-dimension-and-the-two-read-bounds), after $T$ signed XOR clause reads each amplitude has at most

```math
 M\le 256^T(129/128)^P\le 2^{k/8}
 \qquad (128T\le k)
```

frequencies, using $`P\le4k`$ and $`(129/128)^{80}\lt2`$. At every mask the squared amplitude is at most $M$ times its uniform mean. Apply the candidate fraction separately to each basis output and sum. Average success is at most $`4\cdot 2^{-k/24}`$. For any other fixed $`\delta\lt90`$ choose a sufficiently small fixed positive substitution $v$ in $`v^{-T}(1+2v)^P`$, then a sufficiently small positive ratio $`T/k`$, to beat the corresponding exponential. Exact mask recovery still supplies the upper bound.

## Converting to the actual clause fraction

The single-body [normalization](one-private-multiplier-per-normalized-demand-row.md#which-rows-are-public) gives fewer than $N$ rows at each prime. For either copy length, the [numbering formulas](one-private-demand-block-behind-a-numbered-clause.md) give at most $`11N`$ ternary and $`17N`$ quinary packets per respective row. The two packet costs are at most 5,260 and 28,900. Header links cost at most $`118N^2`$, all other header terms at most $`40N`$ and the banks $`549900N`$. Hence $`C\le600000N^2`$ total clauses at these sizes, since $`N\ge 16`$. Also $`H=D-d-J-1\ge0.97D`$, $`s=0.99m`$ and $`D=256d`$, giving $`k\ge N^2/300`$. Because $`Js\ge2L`$,

```math
       C/2000000\le90k\le45B.
```

For the opposite comparison, complete the supplied logical word with zero mask additions. Reading no private sign, use this exact same Boolean assignment for every input. Only coefficient copy orientations can change. Each changed copy changes six signed clauses per letter, but the legal one-hot colors of this stale assignment lose **exactly one** of those clauses at each letter. At most two copies change per entry. A ternary row has at least $`270N/40`$ packets of at least 4,800 clauses each. Even counting just the $Hs$ private rows in the denominator gives

```math
 \frac{\text{stale loss}}{C}\le\frac{270P}{32400HsN}
   =\frac{J}{120D}\lt\frac1{120}\lt\frac3{32}.
```

This comparison grants the same logical solution and public data as the lower bound. It does not compute a solution to the original unmasked system.

## Finite controls

On the [three masks](what-every-complete-demand-word-discloses-about-the-masks.md#the-one-coefficient-experiment), with the same $`(1,6,6)`$ logical solution, each column below scores an actual short print of 5,533,042 clauses. Every output contains all 505,127 named bits.

| Candidate | Mask 0 | Mask 1 | Mask 2 |
|---|---:|---:|---:|
| Exact completion at zero | 0 | 135 | 135 |
| First mixed copy | 67 | 68 | 202 |
| Second mixed copy | 67 | 202 | 68 |

In the copy differing from zero, reverse 35 false and 32 true letters. The net change of three preserves the ternary sum. Recompute the links and flows in this auxiliary print and score the same word on each real input. The 135 differing letters force maximum loss at least 68 against zero and either neighbor. The two extremes force 135 jointly, achieved by the first word even on all three masks. Both lower bounds allow arbitrary shared assignments.

The [source test](../experiments/disjoint_ternary_tests_for_imperfect_demand_words.py) `97dc1f867` verifies disjointness on all relevant packet shapes. Exactly nine of the 4,096 local words realize each of the loss pairs $`(0,1),(1,0)`$. Omitting vertex conservation leaves 490 words that work on both signs. [The replay](../experiments/check_masked_demand_losses_at_common_sat_words.py) `79595c7bd` also edits three shared header bits and 67 site bits. For the first word the local estimates 138, 135, 135 lie below actual third-row losses 149, 146, 146. Every triple of five scaled anchors gave all 729 projected assignments with multiplicity three.

[ImperfectDemandReadout](../lean/ImperfectDemandReadout.lean) `79595c7bd` checks the local incompatibility and error charge, the two extremal arithmetic bounds, the set sizes, the cubed base at 45 and the final character estimate conditional on its generating bound. Lean 4.19 at trust zero reports at most `propext`, `Classical.choice` and `Quot.sound`. The layout, rank, convexity and quantum arguments above are mathematical proofs.

```sh
python3 -B experiments/check_masked_demand_losses_at_common_sat_words.py
lean --trust=0 -DwarningAsError=true lean/ImperfectDemandReadout.lean
```
