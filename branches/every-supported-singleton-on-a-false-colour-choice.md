# Every supported singleton on a false colour choice

December 15, 2026. Joint control for `choosing-a-triple-that-extends-across-growing-colour-demands`, family 947. [Exact replay](../experiments/forcing_every_surviving_triple_in_the_twisted_colouring.py)

A three-way exact cover has **13, zero and 22** completions at the three choices of its first edge. After imposing the impossible middle choice, 119 of the 126 variables form a closed set of supported probes. Each can separately be set to one in both a nonnegative rational solution and a signed integer solution using only its positive support. This persists under a connected expansion with a growing number of choices. The computation concerns the exact cover equations before the additional variables of a SAT translation. A different set of equations, even with the same Boolean solutions, can change this test.

## A cubic graph with three colours

Use the distortion colouring of [Georgakopoulos, Section 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p45/pdf/#page=2). We allow precisely three colours at degree three. The four-colour existence theorem there has an extra colour. [Fiala's precolouring extension theorem](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.10088) concerns prescribed colours on a subset of a cubic bipartite graph. Here the input includes an endpoint permutation on every edge, and we examine one prescribed edge. No complexity classification is needed.

All indices start at zero. Put 14 vertices on each side. Edge $`e=14t+j`$ joins left vertex $j$ to right vertex $`L_t(j)`$, for $`0\le t\le2`$. Use the three lists

```
0 1 2 3 4 5 6 7 8 9 10 11 12 13
5 4 12 13 8 9 11 2 10 6 1 0 3 7
1 0 8 10 2 6 13 4 12 3 5 9 7 11
```

For $`c\in\{0,1,2\}`$ put $`\pi_e(c)=2t-c\bmod 3`$ if bit $e$ of $511452726696$ is set, and $`\pi_e(c)=c`$ otherwise. Triple number $`3e+c`$ is

```math
 (3j+c,\ 3L_t(j)+\pi_e(c),\ e).
```

Each shore has 42 elements. Each element belongs to three triples and distinct triples meet in at most one element. An exact cover assigns a colour to each edge at the left, read through its permutation at the right. Every vertex sees each colour once. Choosing $t$ on every edge of list $t$ is one such cover, since each permutation fixes that colour.

After forcing the three possibilities on edge zero separately, the replay enumerates exact covers by choosing a still uncovered element with fewest remaining triples. Branches are disjoint and exhaustive by the unique selected triple covering that element. Selecting it deletes all intersecting choices and all three covered elements. This gives the counts above without a relaxation or a solver assertion of infeasibility. The graph remains connected after all 378 deletions of two vertices.

## A closed set for the stronger test

Use one Boolean variable per triple and one exact-one row per element. Require bit 1 to be true. Remove the six other triples meeting that triple. Remove index 30 as well, giving the set $S$ of size 119. We need only a set that survives, so no claim of maximality is necessary.

For every $`j\in S`$ the replay checks vectors $`p,z`$ with

```math
 \begin{aligned}
 &p\in\mathbb Q_{\ge0}^{126},\qquad z\in\mathbb Z^{126},
 \qquad p_1=z_1=p_j=z_j=1,\\[0pt]
 &\sum_{i\in R}p_i=\sum_{i\in R}z_i=1
 \quad\text{for every exact-one row } R,\\[0pt]
 &\mathrm{supp}(z)\subseteq\mathrm{supp}(p)\subseteq S,
 \qquad p_i=1\ \Longrightarrow\ z_i=1 .
 \end{aligned}
```

The coordinates of $p$ in a row are precisely the probabilities of the local choices. Each row containing $i$ gives the same one-bit marginal $p_i$. The signed masses work the same way. On a unary row the masses for zero are $`1-p_i`$ and $`1-z_i`$, so the support condition includes both signs.

Compare [Ciardo and Živný, Algorithm 1](https://arxiv.org/pdf/2107.05018#page=10) and [the strengthened loop in Remark 19](https://arxiv.org/pdf/2107.05018#page=14). Protect each row assignment selecting an index of $S$ and exactly the unary assignments induced by those choices. More precisely protect unary one on $S$ and unary zero wherever a row through the variable has another choice in $S$. A singleton row choice has its displayed certificate. For a protected unary zero probe, use the certificate setting such another choice to one. No certificate can require an unprotected unary zero, since if a variable has a row with no other protected choice, that row already forces it to one in every certificate. The imposed true bit has its own certificate. Every row has a protected choice by the row sums. Consequently none of these assignments can be the first one deleted, even when every probe requires both the basic linear program and a compatible affine integer solution. Passing to maximal positive support in the linear program can only allow more integer coordinates. This proves acceptance under the stronger loop and under CLAP.

The executable uses Z3 to find candidate vectors. It enlarges the rational support by averaging feasible vectors and then solves for signed integers on that support. It verifies every sum, pin and support with rational and integer arithmetic in Python. Any premature stop in the support search still has to produce the displayed certificates. The integer solution may have negative entries. If required to be nonnegative it would be a genuine cover, contradicting the count.

## A substitution with three boundary edges

Replace each vertex by a copy of $`K_{3,3}`$ with one vertex deleted, keeping the three remaining vertices on the original side as boundary vertices. Attach its old incidences bijectively to these three vertices. Use identity permutations inside the copy and retain the old permutations on edges between copies.

In any true colouring each colour occurs three times among the boundary vertices and twice at the two internal vertices. Each internal edge uses the same colour at both ends. Subtraction leaves one occurrence of each colour on the three exiting edges. Thus every true colouring contracts to a true old colouring, with the original pin preserved.

Conversely number the boundary vertices $`j=0,1,2`$, with old incident edges in that order. Number the internal vertices $`r=1,2`$. Give the internal edge $`(r,j)`$ the local colour of old incidence $`r+j\bmod 3`$. At each new vertex, the three local colours are precisely the three old local colours in some order. This extends every true colouring.

The same rule also copies variables. For the internal edge and a fixed colour take the old indicator that the indicated incidence uses that colour, reading through the old permutation at a right vertex. Every new row then maps bijectively to one old row, either the three choices for an edge or the three incidences for one colour. Let the protected choices of the expansion be the entire inverse image of $S$. For any protected probe copy the two vectors for its image. All displayed identities persist, including the support condition, so the singleton argument applies unchanged. Every old choice has five copies, its original and two at each endpoint. The first expansion therefore has 210 elements per shore and 595 protected choices. The replay checks every substitution and every copied row sum. Iteration gives arbitrary growth.

The underlying graphs remain three-vertex-connected. One replacement splices two three-vertex-connected cubic graphs by deleting a vertex of each and matching the two triples of neighbours. If one further vertex is deleted on each side, both remaining sides are connected and at least one matching edge remains. If both deletions are on one side, each remaining component there still contains a surviving neighbour of its splice vertex. This follows by restoring that vertex and using connectivity after the two deletions. The opposite side connects them. The undeleted and one-deletion cases follow likewise. Apply this argument one replacement at a time.

The construction does leave visible three-edge cuts. It supplies a test of the inference on the displayed rows. Contracting the pieces can return the finite problem. [Positive probes](positive-triple-probes-on-cyclic-three-shore-sat-matchings.md) and supported singletons also do not require one common nonnegative table of joint probabilities. Such a table, higher-degree deductions and direct solution of the original equations remain separate tests.

Run `python3 -B experiments/forcing_every_surviving_triple_in_the_twisted_colouring.py` with `z3-solver`. The checks used version 4.15.4.
