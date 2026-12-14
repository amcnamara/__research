# Choosing the first hyperplane when flags clear in order

December 14, 2026. Working result for [one public witness](../FRONTIER.md#one-witness-from-fully-mixed-equations). The [reader](../experiments/choosing_a_public_normal_before_solving_for_the_translation.py) at `bcf0e9047` can take an affine restriction even when it cannot supply the corresponding retraction. It uses a polynomial search budget on both answers. Its success guarantee needs a bound on ambiguity along one legal path. A second [projection procedure](../experiments/reading_an_inactive_quotient_from_the_active_affine_hull.py) at `7b5948092` works on a specified family irrespective of that bound. Neither procedure covers arbitrary signed clauses.

## A list guaranteed to include the right test

Use the [same primary interface and degree promise](finding-an-affine-retraction-when-the-active-forms-mix.md#claim-and-input) as `bf6e70acf`. The input may be the signed clauses accepted by the parser or their system of Boolean quadratics. Assume that, at entry, degree-three saturation followed by the static products priced through $`2+e`$ yields the entire vanishing space $`I_2(Y)`$ through degree two of the primary solutions $Y$. This is required also on NO, where it yields one. Eliminate affine equations first. We use *normal* for an affine test **including its constant**, with the inactive slice specified by setting it to zero.

Suppose a nonempty full-span set $Y$ has some affine hyperplane retraction

```math
 x\longmapsto x+g(x)v,\qquad g'(v)=1.
```

The public search of `52b4f3d4b` tries to find both $g$ and $v$. If it fails, we can still give a polynomial list containing the normal of **every** such retraction. Indeed take any one, making $g$ the flag coordinate and $v$ its unit direction in a proof-only chart. Write $P$ for the linear parts of the affine conditions on the other coordinates when $g=1$. The one slice is contained in the zero slice on those coordinates. The [invariant case](choosing-affine-retractions-from-mixed-public-equations.md) of `97a65952e` would have supplied some certified move. In every remaining case the [enlarged-space proof](finding-an-affine-retraction-when-the-active-forms-mix.md#a-polynomial-list-containing-this-space) recovers $`Q=P+\langle g'\rangle`$ among sums of two contractions. For this $Q$ the simultaneous linear tests $`p g=0`$ or $`p g=g`$ modulo the low rows, for every basis form $p$, include the true affine $g$. This part of that proof used only one retraction. Independent clearance was used later to solve for the displacement. Here we collect distinct resulting affine bits before any such solve.

Let the algorithm take a certified move whenever the previous reader offers one. When it offers none and more than $k$ independent rows remain, let $b$ be the number of distinct normals on the list. Try each at zero, dividing the current integer budget by $b$ and rounding down. Abandon a node with no proposals or fewer than $b$ units of budget. At most $k$ rows can be solved by multiplying their zero indicators and taking a term of minimum degree. The original input is checked on every reported success. A failed child after guessing a normal gives no certificate against its siblings. Exhaustion after any such guesses reports `outside`.

**Promise for success.** Start with $`(n+1)^p`$ units for fixed nonnegative integer $p$ on $n$ primary bits. Require that the terminal set of a maximal sequence of affine hyperplane retractions have at most $k$ independent relations through degree two in its own chart. By [confluence](choosing-affine-retractions-from-mixed-public-equations.md#two-moves-from-the-same-point-set) this terminal condition does not depend on the chosen sequence. Require that on some legal continuation, following the implementation's choices of certified moves, the product of the list lengths at all remaining guesses before terminal selection be at most $`(n+1)^p`$. Empty products cost one. For $p=0$ it suffices that there is a single distinct normal at every stall, however many spaces report it.

At each legal step, pull a vanishing child polynomial back by **an existing** retraction, then restrict its expansion by the child inclusion. This proves exactness of the low span on that child without computing the translation. Any given all-degree static allowance is preserved by the same argument. Affine elimination has the same property. Thus along the specified path a stall with too many relations still has a legal continuation in the list. Illegal trial restrictions need no inherited degree bound. They have the same polynomial time limit and their returned words must verify.

The budget condition survives rounding exactly. A suffix of cost $c$ receives enough budget precisely when $`c\le\lfloor B/b\rfloor`$, equivalently $`bc\le B`$ for current budget $B$. The sum of budgets at any depth never exceeds the root budget, and each visited node has positive budget. There are at most $`(n+1)^{p+1}`$ nodes. Computing the previous candidates, deduplicating the list, and applying all child charts take polynomial time per node for fixed $`e,k`$, including on unsupported systems. The algorithm is deterministic and succeeds on every covered YES. This does not bound the list product on every hidden ordered system.

## A control where the shift alone can encode a witness

We used [the prescribed-translation comparison](one-prescribed-translation-on-a-nested-active-slice.md) at `b97429f03`. Its single-clique control gives the strong static guarantee there. We change the clique to an even-parity restriction **only on activation**, to test the public discovery of the normal and a different way of reaching the inactive side.

Take positive one-in-three clauses on distinct names per triple, with separate bits $x$ for all occurrences. For the disjoint occurrence triples let $X$ be all the pair products forbidding two ones in a triple. Use the affine forms $`L_j(x)`$ comprising one plus the sum on each triple and the sum of each pair of consecutive occurrences of the same name. Their joint zeros on $X=0$ are exactly the desired selections. Write $c$ for the vector of check bits, with at least two entries. Add one bit $z$. Require all the following expressions to vanish.

```math
 X,\qquad zx_i,\qquad c_j(L_j(x)+zL_j(0)),\qquad z\sum_j c_j .
```

The active slice consists of $x=0$ and all even $c$. Its affine hull has these same directions in the checks. A common translation to $z=0$ has a fixed occurrence part $v$. It must satisfy $X(v)=0$ and every $`L_j(v)=0`$, since each check varies on the even subspace even after any translation. Conversely such a selection with unchanged checks works. Positive one-in-three is NP-complete by the [Moore and Robson restriction, section 3.1](https://arxiv.org/pdf/math/0003039#page=7) used in the earlier comparison. A deterministic polynomial clock producing this prescribed translation on all genuine positive instances would decide that problem by checking the occurrence part. Both sides of this reduction have easy parent words. A failure to translate conveys no unsatisfiability information about the parent.

The displayed equations already span $`I_2(Y)`$. Set $z=0$ and all checks to zero. Allowed occurrence monomials of size at most two have independent evaluations on the corresponding empty, singleton and pair supports, leaving only $X$ among pure occurrence relations. Activating just one check shows that its affine coefficient is a multiple of its $`L_j`$. The true triple singletons span the odd hyperplane. For an occurrence equality on two different triples use zero, all other unit vectors, and the vector selecting the two tied occurrences. Every pair of checks can be activated together. For an odd and an equality choose a singleton avoiding the tied bit. Two equalities allow zero, and two odds choose one occurrence in each triple. Hence no residual check product occurs. The remaining terms have factor $z$ and the affine equations on the active slice are precisely the occurrence zeros and even parity. These arguments also give full affine span. We use only the exact degree-two statement for this parity version.

Let $P$ be spanned by the occurrence coordinates and the sum of the checks. The derivative sending one check form to $z$ and killing the other coordinates preserves the polar space, because each new mixed term is a wedge of $z$ with an occurrence or zero. It takes the check sum outside $P$. Consequently the enlarged label list includes $z$ under arbitrary affine and row mixing. Even if no translation exists, the argument giving $Q$ still applies here. In the displayed chart the polar space splits as $`S_0\oplus z\wedge P`$ by inspection, and the active labels impose exactly those values. This proof uses the list even when a different certified move is available.

## What the public active hull gives on the opposite side

For each proposed normal $g$, compute all affine $h$ with $`gh\in I_2(Y)`$ by linear equations. These cut out exactly the affine hull of the $g=1$ solutions. Write $D$ for its direction space. Restrict the low rows to $g=0$, writing $F$ for the resulting list. Take the part $B$ of their span with $`\Delta_d f=0`$ for all $`d\in D`$. Basis directions suffice by composition of shifts. This is a linear kernel.

On the true parity trial with $g=z$, the space $B$ is exactly the disjoint triangle span $X$. All its rows are unchanged by shifts of the checks. For a linear combination of the other rows to be unchanged, a shift of any pair of checks requires

```math
 \lambda_i L_i=\lambda_j L_j.
```

The forms are distinct and nonzero, so all those coefficients vanish. The common periods $W$ of $B$ are exactly the check directions, since the triangle polars have zero common radical on the occurrences. The procedure finds $W$ by taking the common polar radical, then setting all constant differences to zero there. These last equations are linear because the restricted polars vanish.

On any transversal linear complement of $W$ the equations of $B$ are the triangle system up to an invertible affine change. The [hidden binary reader](when-the-saturated-polar-graph-suffices-for-hidden-binary-clauses.md) applies there. The full inactive equations are affine along $W$. Any chosen triangle solution lifts because all hidden checks may be set to zero. Eliminate along $W$ and validate the word on the original rows. Wrong trials require no recognition promise. The implementation checks that the remaining polars vanish on $`W\times W`$ before the lift and tests the final equations.

This gives a polynomial construction on the parity comparison with unboundedly many occurrences. The active slice itself also gives a cheaper word once its hull is known, since **every** point of that hull works. The separation is between finding a word and certifying a prescribed translation. It is not hardness of the decision problem for these inputs. Term-by-term replay of the projection with two, three and four repeated triples, and all triples on four names, gave the following dimensions.

| Primary bits | Active directions | Common periods | Binary quotient |
| ---: | ---: | ---: | ---: |
| 12 | 4 | 5 | 6 |
| 19 | 8 | 9 | 9 |
| 26 | 12 | 13 | 12 |
| 25 | 11 | 12 | 12 |

## Direct comparison at three levels of guards

[The signed experiment](../experiments/check_one_unresolved_normal_on_ordered_public_equations.py) at `602ee8732` uses a connected system. Start with old pairs $`(u_i,v_i)`$ and $`\sum_i u_i v_i=1`$. For the first $s$ pairs add flags $`c_i`$ with $`c_i u_i=0`$. On the last three pairs $w$, draw affine forms $`B_j,L_j`$ as specified by `knot`. Use guards $`a_j`$ and an upper flag $z$. Impose

```math
 a_j\left(L_j(w)+\sum_i c_i\right)=0,\qquad
 z(a_j+B_j(w))=0,\qquad
 zc_i=zu_i=zv_i=0\quad(i\le s).
```

Clearing $z$ is always safe. After that all $`a_j`$ may be cleared, followed by all $`c_i`$. A change to one of the lower bits earlier can violate an upper condition. The full form of the presentation is kept only by the experiment for scoring.

The public experiment mixes coordinates and rows with seed 37. On the following primary inputs the initial `52b4f3d4b` search, the older hidden patterns, the private pair procedure and the odd block procedure all declined. The separated quadratic filter also failed to return a word. In these charts all four initial procedures also declined on the directly restricted active child. The list returned only one distinct normal, recorded here by linear mask and constant. The node count includes the terminal call.

| Bits | Generator seed | First normal | Nodes | First word | Shift from the newer procedure |
| ---: | ---: | --- | ---: | ---: | ---: |
| 16 | 70 | 56431, 1 | 7 | 103 | 25104 |
| 17 | 8 | 43957, 1 | 8 | 96 | 116225 |
| 20 | 62 | 861588, 0 | 9 | 261 | 1018052 |

On sixteen bits there were 3,609 words, nine active. On seventeen there were 5,728 words, eight active. After the return, intersecting all valid shifts of the actual active points gave fourteen choices in each case. Comparing with independent evaluations gave the full low space at every step of those two paths. On seventeen bits the counts were

```math
\begin{aligned}
 \lvert Y\rvert &: 5728,5720,3744,2464,1632,1088,736,496,\\[0pt]
 \dim I_2 &: 17,7,6,5,4,3,2,1.
\end{aligned}
```

The twenty-bit row checks the word and the new shift directly. It was not used for an exhaustive claim about low ranks.

**Synthesis changed the comparison.** Using the public hull above, [the translation quotient](../experiments/solving_one_prescribed_translation_on_nested_public_flags.py) at `540a3cab5` followed by `contracted_flat` supplied every shift in the last column. For the two signed versions below it returned 101385 on both. This gives an alternative way to certify the very same restriction. We stopped the search for larger examples at this point. The parity projection alone did not give a word on any of these five trials. The sixteen-bit active slice has only nine words and the seventeen-bit one only eight. These controls do not exclude small-count enumeration.

**Signed inputs.** With encoder seed 13 the seventeen-bit example used 4,751 clauses per sign and 1,222 names. Only the shuffled signed triples reached `read`. The normal masks were 96915 with respective constants zero and one. Both original signs and their active children gave the four refusals just described. After successful separation with mask 4108, the indexed filter gave no word. Eight nodes returned 806 and 785 respectively. The control is sensitive to presentation. At encoder seed 37 the earlier solver already succeeded. On the sixteen-bit generator a different signed trial admitted the older pattern method on its active child.

Adding constraints $`u_i v_i=0`$ on all old pairs gives matched contradictions. The constant one lies in the row span by the old sum, even after the same operations. Both 5,871-clause versions were rejected in one visit. The parity control again rejected all 512 directions for imposing central odd parity despite twelve words with all four parities odd. The fixed-prime control checked every assignment against all 256 center patterns.

**Physical checks.** The checked source bit at name 1197 was zero on both signs. The [original selector](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) uses a newly appended forced bit, zero and one respectively. Lead and stitch probes passed on 1,953,749,891 labels. Both full checks follow by the half-chain theorem for a verified source word, with deterministic polynomial cost at the fixed order. On the separate shortened 3,144,952-row layout both endpoints were checked literally. The weights were 270,336 and 306,240 or 306,242 within 393,119. A heavy control declined at the second endpoint after three attempts.

## Replay and remaining question

From a clean archive at `364efc73a` with Python 3.14 and Lean 4.19.0 run

```sh
python3 -Bu experiments/check_one_unresolved_normal_on_ordered_public_equations.py
python3 -Bu experiments/reading_an_inactive_quotient_from_the_active_affine_hull.py
lean --trust=0 -DwarningAsError=true lean/SharingANormalSearchBudget.lean
```

[SharingANormalSearchBudget](../lean/SharingANormalSearchBudget.lean) verifies the integer path criterion, the layer budget inequality and the pairwise coefficient test. The first two declarations use `propext`. The third uses no axioms. The candidate list, search completeness on the promise and experiment comparisons are separate from these Lean checks.

When many different normals remain plausible at many successive nodes the product bound may be too large. A further obstacle occurs if a public readout forces some guards to stay active. Even a true retraction of the underlying rows can then lose every acceptable word.
