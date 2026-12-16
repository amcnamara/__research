# Can a list of different literal repairs avoid solving SAT?

For [one simultaneous substitution](what-one-safe-literal-substitution-would-have-to-find.md), every solution endangered by a ban has to be repaired by the same rule. Allow polynomially many different substitutions, assigning each threatened solution to any one of them. Nothing requires the choice to be efficient or even to be given. Can one find the list more easily?

**Result.** There is a polynomial construction of [live pair calls](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) on which a uniform deterministic polynomial procedure producing the following data would yield deterministic polynomial SAT search.

* It may select any eligible pair and any of the four patterns to prohibit.
* It returns an explicitly enumerable polynomial list of literal substitutions on the Boolean target coordinates. Each output of each substitution may read any one signed input or be a constant. Simultaneous updates permit unlimited copying.
* For each actual solution with the prohibited pattern, at least one list entry sends it to an actual solution without the pattern. We do not need any certificate of this fact.

The call is live precisely on a satisfiable source. The procedure gets all the paid earlier data and has to work at every promised live call of the family. On dead sources a timeout and output verification suffice. All eligible patterns are genuine whenever the source is satisfiable. As before, **a single affine update with at most two inputs per output can be found directly on this family**. The claimed search consequence concerns justifying a choice by a menu of literal repairs. It makes no claim that a safe choice without such a requirement must reveal a solution on these calls. It also leaves open a service required only on histories reached by its own earlier decisions.

## Three problems with using the single-substitution argument

A successful member might work on a scattered subset of the solutions. Even on a subcube, fixing logarithmically many mask positions can leave more gaps than the two directed steps of the old order argument controlled. Finally, guessing logarithmically many **positions** by an unrestricted search costs more than polynomially many trials. We use a projection count, an expanding graph and a bounded branching search in that order.

The comparison under bitwise tampering and substitution redundancy is [the direct one](what-one-safe-literal-substitution-would-have-to-find.md#why-this-test). The covering argument uses the quantifiers of [the unread-input test](when-permuting-every-site-cannot-repair-one-pair.md#count-the-lost-cube-settings) with a larger local input bound. For expansion we use [Hoory, Linial and Wigderson, 2006, Construction 8.1 and Theorem 8.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf#page=65), also [the Isabelle AFP lemma mgg_numerical_radius](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html). The same gap is used for a [punctured selector graph](adverse-cycle-orders-with-prescribed-selector-roles.md). Here the problem is to keep the **smaller side** of a partial assignment of mask names linear in the number of unavailable masks. A cyclic bound quadratic in that number would be too expensive.

## A cube of successful repairs from an arbitrary list

Use the bounded-occurrence source and the primary generators of the [one-repair construction](what-one-safe-literal-substitution-would-have-to-find.md#the-small-source-inside-the-call). Keep the same gate types, paired indices, matched pairs, landmarks and special tests. The changes to the margins and successor graph are specified below. Let $m$ be the number of primary sites and $n$ the number of masks. The public data and all old words are as in that construction.

Fix a satisfying source assignment. The independent choices in that construction can be unbiased bits. Use two per triple of shares, six private bits for each chain to select cyclically from at most 64 valid completions, and two bits to select one of the three allowed key patterns. Every requested compatible primary word over this source still occurs. A primary bit depends on at most $`r=12`$ of these bits. Each choice bit touches at most $`g=3+384\cdot 5=1923`$ primary sites. Indeed a source variable after splitting has at most five occurrences, and the original three shares and at most 384 private positions per occurrence can depend on a share choice. Private indices and keys have smaller budgets.

Each active old site depends on at most four mask indices and four primary sites. Thus it reads at most 52 independent bits in this generation. Choose one genuine threatened word and fix its at most 104 generation bits needed to hold both observations, leaving a cube entirely of threatened words. Including multiplicities of the generation poses no problem. Checking one substituted row, history ban or avoidance of the proposed pair requires at most $`t=156`$ remaining bits. We study these checks on this cube. None of these old inputs or fixed choices has to be found computationally.

Let $M$ be the positive list length. Put

```math
        h=2^t\left\lceil\log_2(M+1)\right\rceil,\qquad
        f=104+th.
```

Suppose an entry succeeds on a set whose projection, after some coordinates are fixed, is full on every choice of $t$ other bits. Then on that slice the entry succeeds on the **entire** remaining cube. A single violated condition would give a missing assignment on at most $t$ coordinates, which can be padded to $t$.

If no entry works throughout any slice fixing at most $`th`$ further bits, each success set has a missing $t$-bit projection at every stage before $h$ restrictions. Partition it by those $t$ bits and continue separately on every child. The [projection count](../lean/ReadingOtherCopies.lean) gives, for coverage,

```math
            M\ \ge\ (2^t/(2^t-1))^h > M ,
```

where the strict inequality follows by grouping $`2^t`$ factors and using the binomial inequality. The dimension requirement holds for all sufficiently large $n$, since $`\log M=O(\log n)`$. Hence one entry works everywhere after fixing at most $f$ generation bits in total. In particular this is a **single** working entry for the rest of the argument. We do not know which one.

## An image using many masks must be the identity

Set $`D_0=4f`$ and $`A=2000(D_0+100)`$. These are proof thresholds, independent of how the instance was generated. Let $`\ell`$ be the bit length of $n$. In the construction itself use

```math
        n=\big(2^{18}(m+1)\big)^2,\qquad K=4160+\ell^2 .
```

Use $`K+100`$ disjoint special gates as well as this many reserved quadruples per primary bit. Use the old landmark rule with this $K$. All margins fit by the [placement](../experiments/extracting_a_source_word_from_a_list_of_literal_repairs.py). In particular the total of reserved indices is less than a tenth of $n$. For all sufficiently large $n$ we have $`K\ge180D_0`$ for any fixed polynomial list budget. The construction does not need the exponent of that polynomial.

Use a directed successor from each index to the next modulo $n$ as before. Also take as successors the distinct non-self neighbours on the square Margulis–Gabber–Galil graph. In coordinates modulo the side, the four forward transformations add twice the other coordinate, with or without one more, to either coordinate. Include the inverses. There are at most nine distinct successors and at most nine predecessors. Put each paired right index one side plus two after its left partner, with no wrap around the full vertex set. This changes both grid coordinates and avoids the cyclic successor in both directions. No paired indices are neighbours of each other in the sense needed for a paired replacement, meaning the two partners of any one primary site.

For the working entry, keep the fixed generation bits, and complete the primary choices arbitrarily in the successful slice. Fix all masks in any special group touched by the restrictions. The resulting fixed mask set $D$ has size at most $`D_0`$. The remaining masks vary independently. Apply the [pair-sum dichotomy and large-case argument](what-one-safe-literal-substitution-would-have-to-find.md#a-set-with-all-pair-sums-available) with the new threshold $A$. All the quadratic part tests are unchanged. In particular, in the large case the new masks are a common function plus signed singletons or constants. The singleton indices give an injection $`\pi`$ on a set $I$ of size greater than $A$.

We detail the changes to the [order comparison](what-one-safe-literal-substitution-would-have-to-find.md#recognize-an-almost-complete-ordered-set), since paying for all the landmark indices at the first step would already exceed the desired bound.

* Among the images use the larger of the landmarks and nonlandmarks. Within this set the signs agree. For any two, take a third in the same set and a fourth avoiding replacements and all extra flips on the old side. The triple has either three landmarks or none. The successor exclusions cost at most 27 fourth positions. Paired and reserved replacements and the matched pair test together cost at most five more per side.
* For any active fourth index $d$ and a successor $i$, use two more members from this common-sign subset. Avoid the new and old successor sets and the possible partners and exceptional quadruples as in the single-repair proof. If the images are both landmarks no landmark flip can apply. Otherwise a landmark addition can only flip the third argument, which cannot produce the required difference of signs on the two chosen inputs. Avoid the matched partners of the at most $`D_0`$ fixed masks or of the image of $i$. To rule out a paired replacement with two different signs choose both old images in the same one of three classes, non-left or left with one of the two primary values. The exclusions cost at most $`D_0+50`$ sites before taking this class and at most one matched partner after the first choice. The available subset of size at least $`A/2`$ suffices. If $i$ is active its image must be a successor of the fourth image. Otherwise some fixed mask must be a successor of the fourth image.
* By injectivity at most $`9D_0`$ active indices have any inactive successor. In the degree-eight multigraph this bounds the number of crossing edges with multiplicity by $`72D_0`$, using the active ends. The second eigenvalue bound $`5\sqrt2`$ applied to the centered indicator gives at least $`(8-5\sqrt2)/2>2/5`$ times the size of the smaller side in crossing edges. Loops contribute nothing. Consequently the smaller side has at most $`180D_0`$ elements. It cannot be $I$. At most $K$ indices are inactive, and at most $K$ indices are missing from the image.
* Now the comparison of all signs and the increasing order test apply on the almost complete set. If the initial common-sign subset was landmarks, first compare with any nonlandmark image using two landmarks, then use the no-landmark test. To compare two positions choose the fourth and its ordinary cyclic successor both active. The extra exclusions are bounded since each position has at most nine predecessors. When reading a landmark block avoid successors of the fourth index on both sides, costing at most 18 positions in addition to the inactive ones and coincidences. The interior of length $`2K+20`$ suffices even by the crude count for large $K$. This recovers $`\pi(d)=d`$ on its domain.
* For an inactive index $i$ the matched-pair test still has many available choices. Use an even $j$, its mate $`j+1`$, and fourth index $`d=i-j`$. Avoid $d$ with a successor in $D$ or equal to $i$ in its successor set by the predecessor bound. We must also avoid $j$ or $`j+1`$ being successors of $d$. For the ordinary cyclic step these are congruences with coefficient two. For grid neighbours one coordinate must agree. If the low coordinate agrees then $`2j`$ modulo the side is fixed up to the specified unit, leaving at most twice the side length of choices for each case. For the high coordinate, fix the low digit of $j$ first. Both the borrow in $`i-j`$ and the carry in $`j+1`$ are now known. Equality of the high coordinates also leaves at most two high digits. Thus the additional exclusions cost only $`O(\sqrt n)`$ choices, which still leaves choices among the $`n/2`$ candidates.

The same matched-pair sign, special gate and primary binding tests now force the common translation to vanish and every site to be unchanged, contradicting repair. This rules out the large case. The argument used the number of fixed masks only. The extra fixed latent choices on the primary side do not affect this part.

## A short certificate on formal input bits

Fix a working member of the list and one completed primary word in its successful slice. The count of fixed generation bits so far is $f$ or less, before completing the primary word. We use the completion only to analyse which mask bits to keep.

* The small case of the [support dichotomy](what-one-safe-literal-substitution-would-have-to-find.md#a-set-with-all-pair-sums-available) lets us fix at most $`2(A+7)`$ more masks, then close these under special groups. Every new mask is now constant on the remaining mask cube at that completion.
* The new left companions $`Y_{b_t}`$ cannot be in the large case. Their pair sums are available. Three fresh singleton indices there would give a paired majority with its fourth term equal to the first one up to a constant, since $`Y_{c_s}=Y_{b_s}+Y_{x_{l_s}}+Y_{x_{r_s}}`$. This is the [unbalanced triangle](what-one-safe-literal-substitution-would-have-to-find.md#the-companions-cannot-carry-a-large-image-instead). Fix at most $`2(A+7)`$ additional masks and close as before. Altogether the number of masks fixed is bounded by $`u=D_0+16(A+7)`$.

Now treat **all** the old primary bits and masks as separate formal arguments. In particular we are ignoring their correlations. Write down the functions giving the new masks and new left companions directly from the proposed substitution, replacing the old sites by their definitions. Use zero for old forced dummies. Each table now has at most eight Boolean arguments.

An assignment to a set of formal positions is sufficient if every extension to the remaining formal positions gives the same vector of table outputs. We claim there is a sufficient assignment giving genuine new values and specifying at most

```math
       B=2u+g(f+ru)+1+gr+(gr)^2
```

formal positions. Neither the positions nor their values are given to the algorithm.

First keep the at most $u$ fixed mask bits and any primary shifts associated with them. These cost at most $`2u`$ positions. This suffices for every table output using a **masked** old site. To see this, hold the guessed inputs at their correct values. Each ordinary or modified gate can be written as a majority with an added fourth bit, each mask occurring only once and carrying at most its own associated shift. The other cases are linear positions or a special gate. Any remaining primary dependence in such a site acts only by changing some inputs among the still unrestricted masks by translations. For the chosen completion we have a constant function of those masks. Composing with any such translation is still the very same constant function. This applies even to inconsistent formal completions. More generally any masked old site constant on the remaining masks at this primary completion has its value determined this way.

Next count the different raw primary names read directly, up to sign, by the table outputs. In the independent generation over the fixed source solution, return to the successful slice. In addition to the at most $f$ fixed choices hold fixed the at most $`ru`$ choices touching primary shifts kept above. Keep the additional masks frozen as well. Every remaining setting is still threatened, and this same entry still works there. At most $`g(f+ru)`$ primary sites touch these fixed primary generation choices. Every other primary site remains nonconstant.

Join primary sites whose generation lists intersect. The degree is at most $`gr`$. Suppose two raw names outside the exceptional set are at distance more than two and both are read by outputs in our table. The two bits vary independently, and no third primary has a list touching both. But the two corresponding new positions are in $W$. Their XOR must be given by one old literal or constant because their sum is a position of the constructed matrix. A constant is impossible. A masked literal would be constant on the remaining masks and hence fixed by our guesses over all these settings. A raw literal would have to depend on both disjoint lists. These contradictions give the claimed bound by a ball of radius two. This argument uses the actual success of just **one** list entry on the slice.

Take the values of all these raw primary names from the chosen completion. This finishes the sufficient assignment. It gives the new vector corresponding to at least one actual successful update, even though some extensions of the sufficient assignment need not be actual inputs.

## How to find a correct vector

For each entry, scan the finite tables under a current partial assignment, starting empty. If all values are determined, read off

```math
                    Y_{p_t}=Y_{x_{l_t}}+Y_{b_t}
```

for every primary bit. Decode the shares, undo the occurrence splitting, and check the original formula. Otherwise take the first table which still varies, stop that branch if its budget is exhausted, and try **each** of its unset inputs with **each** bit value. Use depth bound $B$.

There are at most 16 children. Along a branch still contained in the sufficient assignment, the unresolved table must use an unset position of that assignment. Otherwise extend each of two conflicting settings on that table by the specified certificate values outside the table. Both extensions would have to give the same value. Therefore some branch stays within the sufficient assignment all the way to a genuine vector.

For every fixed polynomial list bound, $`B=O(\log n)`$. Thus even $`16^{B+1}`$ times a polynomial per node and per entry is polynomial. This deals with unknown positions. A blind enumeration of sets of $B$ names would not give that conclusion. The constants from the covering argument are far too large for the bound to be a practical algorithm.

The caller can construct the signed data and earlier words by the [previous preparation](what-one-safe-literal-substitution-would-have-to-find.md#mask-positions-and-pair-sums). Apply the putative procedure once, with a fixed polynomial clock, reject timeouts and malformed replies, and do the bounded search. The one successful member yields an accepted source solution. On a dead input we can never accept. For a concrete finite-size rule, when the margin or padding hypotheses fail use direct exhaustive search on the original source. For a fixed procedure and its polynomial bound there are only finitely many such sizes. If the bound is checked on the returned list, first enforce the clock and its size bound even on dead instances. This completes the search implication.

One consequence allows each substitution to have a specified set of logarithmically many exceptional outputs with arbitrary behaviour. Expand that entry by trying both constants at each exceptional output. The larger list is polynomial, and any solution covered before is still covered by some member. Arbitrarily many exceptional outputs, or outputs reading two bits each, are outside this implication.

## Tests and proof coverage

The [bounded search](../experiments/extracting_a_source_word_from_a_list_of_literal_repairs.py) and [test cases](../experiments/checking_a_cover_that_needs_more_than_one_repair.py) are at [558237388](https://github.com/amcnamara/__research/commit/558237388). Use the same decoded input convention as in the single-substitution test. The caller of the reduction knows the layout it built. The positive two-input procedure still uses only the actual decoded clauses, history and eligible-neighbour lookup.

```sh
python3 -B experiments/checking_one_affine_repair_without_repeated_bits.py
python3 -B experiments/checking_a_cover_that_needs_more_than_one_repair.py
```

* In the small signed split test, prohibit simultaneous zeros on two masks whose signed names were $`(343,-479)`$ and $`(389,269)`$ respectively. An old paired gate takes each value on 48 of the 96 threatened words. One substitution succeeds exactly at zero and one exactly at one, with the other entry failing the key condition each time. No single **listed** repair works on the whole set. The search from the restored expressions with a depth cap of seven visited 17 nodes and three leaves in total on each signing.
* On the same six-mask model the restricted inventory gave 144,990 affine functions, 4,320 with one quadratic term, 2,106 with three, and 54 with five, counted with multiplicities. All triangles were balanced. The placement test examined all 32,767 nontrivial unoriented cuts at side four and 2,000 sampled marker configurations at side 2,097,152. The latter used $`K=6009`$. The proof uses the general expansion theorem, independently of these counts.
* On the 16-mask placement with the grid successor rule, 68,450 targets, 68,105 clauses and 113,947 history bans, the positive reader selected $`(2,222)`$ or $`(4,855)`$ for the two signs. The tests checked a real input and its updated output at all four settings on both signs. These are finite controls using smaller placements. They do not attain the asymptotic margin.
* A separate extraction test kept just the queried expressions in a matrix with 1,547 primary sites and opposite forced first bits. The two runs obtained respectively zero and one. The unsatisfiable variant with 3,083 primary sites gave no accepted word after 4,374 nodes. This test constructs proposed expressions using known witnesses on the live cases. It checks the extraction step, with no claim of a public constructor for such substitutions.

The [local mask identities](../lean/MaskOrientations.lean) and [cover and search lemmas](../lean/LocalRepairLists.lean) are signed at [cdd158694](https://github.com/amcnamara/__research/commit/cdd158694). `MaskOrientations` verifies the orientation, derivative, balance and common translation tests without axioms. `LocalRepairLists.slice` derives the slice from locality, coverage and the displayed numerical inequalities. `LocalRepairLists.recover` verifies a successful search branch for **any** order of pending tables under a short sufficient assignment. These use only `propext`, `Classical.choice` and `Quot.sound`. Both Python replays were byte-identical from a clean archive. Ruff and the three Lean files including `ReadingOtherCopies` passed with Lean 4.19.0 at trust zero and warnings as errors, using the same [mathlib revision](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b). Keep the local compiled modules in a directory separate from the source tree when adding them to `LEAN_PATH`.

The structural incidence argument, application of the spectral estimate, generation bounds, certificate count and polynomial reductions are handwritten. The large asymptotic instances and the whole physical signed expansions were not materialized. The [caller from the clauses](https://github.com/amcnamara/__research/commit/501f28af1) independently studies a rule on the histories of a single search. The present list test requires the repair guarantee at the constructed promises. Neither establishes a safe rule for arbitrary formulas.
