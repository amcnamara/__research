# Which colour survives the cubic equations on a signed choice

December 15, 2026. Family 947. Joint test with [the supported singleton calculation](every-supported-singleton-on-a-false-colour-choice.md).

**Decision.** On the first edge of the joint example, choose the first or the third offer. The middle one is impossible even after any number of the stated expansions. The three lists have 13, zero and 22 distinct base covers. Starting with the signed clauses alone, the algorithm returns one full word for each base cover, or it can enforce a named surviving choice first. It needs neither a supplied decomposition nor a candidate word. The binary cubic calculation succeeds even though testing each remaining offer by fractional and support-compatible signed integer equations can leave the impossible branch alive.

The result is a polynomial witness procedure on this growing family and on inputs passing the tests below. The growth comes with reducible three-edge boundaries. The cubic test has no general completeness guarantee on large irreducible instances. The external $`\mathrm P=\mathrm{BQP}`$ premise is unused and both class objectives remain open.

## What is already available

Use the [signed compact reader](rainbow-matchings-on-the-two-pure-shores-of-the-compact-sat-source.md) on $`15q`$ clauses and $`9q`$ sites. It recovers three shores of size $q$, with each element occurring three times among $`3q`$ indexed triples. Each triple has one rare site. In a satisfying assignment the true rare sites must cover the first two shores. In each group on the third shore, two true rare sites would leave a false majority clause. Consequently precisely $q$ rare sites are true and each shore is covered exactly once. Conversely set both majority sites opposite the rare site in the recovered polarities. An exact cover then satisfies every numbered clause. Thus an assertion on a particular rare literal is a genuine constraint on the original words.

A triple can be read as a coloured edge between the first two shores, with the third coordinate as colour. A compulsory colour with two offers would give a binary variable, and pair collisions would be 2-SAT once the size saturates both shores. Here each colour class has three disjoint edges. The [complete multipartite theorem and bounded exceptions argument](https://arxiv.org/pdf/2604.21025v1#page=5), Theorem 4 and Lemma 10, leave all $q$ classes exceptional. The projection to two partition constraints can be represented by selecting pairs of unit columns. [Linear matroid parity](https://arxiv.org/abs/1905.13371) on these pairs still allows repetition of the third coordinate. The exact cover problem with three-element sets includes the [bounded occurrence gap](https://arxiv.org/pdf/1412.1130#page=6) of Ostrovsky and Rosenbaum, Theorem 2.2. The compact reader already gives the regularization. We make no claim about the complexity of the more specific distortion-colouring class. In particular, the [four-colour theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p45/pdf/#page=3) of Georgakopoulos, Theorem 3.1, has a spare colour.

## Completing the selection

[Code](../experiments/complete_the_signed_triples_by_cubic_linear_algebra.py) · [Lean check](../lean/SplittingCubicTripleEvaluations.lean).

Use a bit $`x_i`$ for each indexed triple. On every row of three, require odd parity and all three pair products zero. The conjunction is exact one. The all-ones vector solves the parity part. Compute a binary nullspace basis of the incidence matrix, so that all parity solutions have the unique form

```math
 x_i=1+v_i\cdot z,\qquad z\in\mathbb F_2^d .
```

Substitute into every pair product and every specified pin. Apply the [existing bounded multiplication method](one-public-selector-before-completing-the-multiplication-table.md) in these public coordinates. At cap $`D\in\{2,3\}`$, store coefficients of square-free monomials of degree at most $D$ in increasing degree order. Each new pivot below the last degree is multiplied by every coordinate and inserted again. Reduction uses the largest pivot first. Thus lower pivots always span the current intersection with degrees below $D$, and saturation takes polynomial time. Stop with no solution on deriving one.

For clarity, the exact certificate used to list completions is this. Let $M$ be the final row space, $W$ its orthogonal space and $L$ restriction to moments below $D$. Require that $L$ is injective on $W$. It suffices to check that the number of free monomials through degree $D$ equals the number below $D$. If this fails the implementation returns outside. Every solution gives its evaluation vector in $W$, including a one in the constant position.

For each parameter $`z_j`$ split each surviving subspace by the two possible values $`b\in\{0,1\}`$. A child retains exactly the functionals $w$ satisfying

```math
 w(z_j m)=b\,w(m)\qquad(\deg m\lt D).
```

Each real evaluation stays on its branch. In the sum of a zero child and a one child, the shifted entries on the left determine the lower entries of the one child, hence that whole summand by injectivity. The other summand is then determined too. Thus child dimensions sum to at most the parent dimension. Discard zero subspaces. Including dead trials there are at most $`2d\dim W`$ calls to split off individual children. At depth $d$ check each proposed assignment against every row and pin. Spurious linear functionals cannot certify a word. This proof uses no prior equality between the number of solutions and the final dimension. The Lean checks cover exact one, survival and the unique decomposition of sums. The replay caps $d$ at 36 for memory. The mathematical running time at fixed degree is polynomial without this cap.

## Recovering the expansion from the print

[Public contraction and lift](../experiments/undoing_public_ports_before_choosing_a_signed_triple.py).

In the [joint construction](every-supported-singleton-on-a-false-colour-choice.md), the third-shore elements name edges of a cubic bipartite graph. An endpoint has three local colour labels. Each of its three labels sees exactly the same set of incident edge names. Distinct vertices on the same side have different such sets since the graph is simple. Thus each side can be partitioned by equality of incident sets, even with arbitrary independent label names. Verify this structure, simplicity and the three bijectively paired colour offers per edge.

Look for pairs of vertices with the same three neighbours. A substituted vertex gives two such internal vertices and three neighbours called ports, each with one external edge. In a full expanded layer no port can be a twin. Its two internal neighbours determine its piece and its third neighbour is a port across the external matching, different for each port. The internal vertices have only port neighbours. Hence the groups are disjoint and exhaust the layer. In the base graph a full layer is impossible by size. Failure to certify a full layer simply ends contraction.

For each piece enumerate at most $`6^2`$ assignments at the two internal vertices, retaining those with different incident colours at each port. This determines the three missing colours and therefore three specific external offers. Store a filling for each resulting boundary triple. Fix a numbering on the first port and try at most $`6^2`$ numberings on the other two. Require the stored boundary triples to be exactly the six permutations of three distinct labels in these numberings. The joint construction passes by counting the three port appearances and two internal appearances of each colour, with the converse by cyclically shifting the missing colours. Any successful numbering gives the same equality classes up to a single permutation since a pair of offers at different ports fails to extend precisely when their labels agree. This preserves recovery under iteration.

Replace each piece by its three new endpoint labels. Keep the actual external offer index attached to the edge throughout. Both endpoints must use that same index. This proves equivalence of feasibility on each layer. Reverse all tables to lift a cover, checking the indexed old rows and the actual signed clauses. Keep a layer if contraction would hide a requested internal edge. Such queries need not pass the degree or memory tests. Requests on the original first edge survive every layer. The contraction costs polynomial time even over all layers since each successful layer divides $q$ by five.

For the constructed family even an exhaustive table on the fixed base would now be possible. The separate point of the cubic calculation is to test, on the same uncontracted base, a sufficient linear-algebraic inference and charge all its failed trials.

## Direct controls and limits

[Exact coverage tests](../experiments/testing_cubic_choices_against_direct_coverage.py) · [Signed trials](../experiments/lifting_the_three_colour_trials_to_every_signed_row.py) · [Joint generator](../experiments/forcing_every_surviving_triple_in_the_twisted_colouring.py).

First, at $`q=16`$, the seed 134 fixture has a unique cover, including index 42 and excluding index 7. After selecting 7 and deleting its conflicts, the residual 42 variables admit a rational solution with all numerators positive over six, and a signed integer solution on the same columns. All three pair projections admit perfect matchings. Quadratic closure gives rank ten among eleven monomials and reads the cover. Repeated singleton LP checks also resolve this example, as the linked support audit found. On 1,200 small direct comparisons, there were 66 outside, 180 certified empty and 954 nonempty, with every returned list equal to independent enumeration.

The stronger case uses the 42-edge graph and its endpoint permutations in the joint calculation. Its middle trial survives even the [stronger singleton loop of Ciardo and Živný, Remark 19](https://arxiv.org/pdf/2107.05018#page=14). The joint replay checks 119 protected choices and then 595 in one expansion by actual support-compatible vectors. The rational solutions also certify fractional perfect matchings on all three projections. Direct matching agrees after the initial conflicts. Each probe can use a different global vector. Requiring [one nonnegative symmetric table](../experiments/excluding_a_forced_triple_by_nonnegative_pair_marginals.py) is stronger here. The independent calculation at `75c0b940e` already excludes the middle offer by a positive combination of 214 entries, with no cubic computation. Its result is a second rejection route. The following binary calculation additionally gives all the base witnesses.

In the displayed order, $`d=28`$. There are 407 monomials through degree two and 3,683 through degree three.

| Request | Quadratic rank | Cubic rank | Lower pivots at cubic cap | Child trials | Covers |
| --- | ---: | ---: | ---: | ---: | ---: |
| open | 98 | 3,648 | 372 | 1,410 | 35 |
| first | 191 | 3,670 | 394 | 534 | 13 |
| middle | 191 | 3,609 at contradiction | 383 | 0 | 0 |

At quadratic cap the middle request only fixes itself and the six collisions. At cubic cap the open instance forces exactly indices 1 and 17 to zero. The two free dimensions are both 35 since $`3683-3648=407-372`$. The enumeration agrees with the joint direct recursion. The report concerns these equations in parity coordinates. It does not lower-bound degree for a different translated clause set.

Apply signed shuffles 37 and 38 to the compact clauses, including row and literal order. The recovery sees no inverse permutation. The [kernel tests](../experiments/three_shore_exact_covers_from_equal_kernel_columns.py), [positive probes](positive-triple-probes-on-cyclic-three-shore-sat-matchings.md), [bounded parity rank](independent-color-parities-in-a-received-three-shore-sat-matching.md), component profiles and earlier rainbow search all decline on both signs at 240, 630 and 3,150 clauses. The ranks charged by the bounded parity test are 13, 15 and 71. On the last two sizes, binary and rational columns remain distinct and the positive probe has a maximum of three uses.

| Clauses | Recovered sizes | First and middle signed rare literals, seed 37 | Same, seed 38 | Open child trials by seed |
| ---: | --- | --- | --- | --- |
| 630 | 42 | 62, 316 | 181, −138 | 1,466 and 1,576 |
| 3,150 | 210 to 42 | 389, 651 | 607, −57 | 1,528 and 1,554 |
| 15,750 | 1,050 to 210 to 42 | 2121, −5396 | 4218, 7987 | 1,428 and 1,412 |

All six full lists give the same 13, zero and 22 counts when grouped by those public choices. The expanded counts refer to representatives. Internal completions and unused majority bits can multiply the number of physical words. At 3,150 clauses, separate calls imposing each of the first two signed requests yielded 13 verified representatives and a contradiction respectively. A literal request can be printed separately by adjoining all four ternaries with that literal and both signs of two fresh variables. Every first-choice witness tested this way passes its own print and loses exactly one clause on the middle request. The reader takes the compact part and the literal as separate inputs.

The original checks on the 15,754-clause first-choice prints used 9,452 names, both selector directions, the evaluation probes and explicit scoring. The separate shortened positive controls each checked 3,144,952 positions, and the heavy control declined. The fixed host with 2,048 assignments and the odd parity tests also passed. Those finite verifier controls give no new general running time for finding a word. Replay the three linked scripts directly with Python. The joint certificate generator uses Z3 and verifies its proposed witnesses by exact arithmetic.
