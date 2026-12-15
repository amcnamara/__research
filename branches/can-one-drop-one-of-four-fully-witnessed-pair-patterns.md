# Can one drop one of four fully witnessed pair patterns?

December 15, 2026 · Family 947 · FIND · `r1854`

On the [signed strip with all releases zero](when-one-more-request-restores-an-arbitrary-formula.md), a rule choosing the next Boolean value at a given position whenever it is forced would suffice for SAT. We can ask much less per call. **Let the rule choose its own pair and prohibit one pattern. It need only avoid the unique viable pattern if there is just one.** All four patterns must have explicit earlier witnesses. Each prohibition adds one signed literal of the existing strip to the request list.

There is a deterministic polynomial reduction from SAT search to this rule. It can use any fixed polynomial number of distinct earlier targets per pattern. It only invokes the rule on a dense part of the remaining pair graph. All preparation and final reconstruction below are unconditional. Finding the safe prohibition on every required live input remains open.

## Public input and one actual signed name

Use the programmed three-literal clauses $D$, including all swap requests, for the source $F$ on $H$ Boolean target positions. The requested $Z$ literals set the $L$ release trits to zero. The [public recovery](programming-one-strip-of-disjoint-ternary-requests.md) gives the coordinates from the clauses. Equivalently the reduction can supply the signed measurement table it computes. No unknown target or assignment-dependent change of names is needed.

Write $`a_i`$ for the first Boolean digit of target $`T_i`$. When the release requests hold, the second digit is zero, and the possible $a$ are exactly the satisfying assignments of $F$. Each extension to the signed input has such a vector. Each satisfying vector lifts in polynomial time. If any one release request is removed, **every** Boolean vector lifts with the second digits still zero. Just use value one at the removed release, make every payment one and complete the edge labels by a tree. This includes the case that $F$ is unsatisfiable.

For $`i\lt j`$, two different disabled entries in the positive complement rows give all four exclusions. In the first row the rail for $`a_j`$ lies between the two rails for $`a_i`$. In the second, the complementary rail for $`a_i`$ lies between the two for $`a_j`$. The [forced flag calculation](../lean/ProgrammedMatchingStrip.lean) gives the following table, with the colour converted back to the ordinary sum. Take the **negation** of the rare literal for the indicated value.

| Pattern to delete | Reading | Value to exclude |
|---|---|---|
| `00` | $`a_i+a_j`$ | $0$ |
| `11` | $`a_i+a_j`$ | $2$ |
| `01` | $`a_j+1-a_i`$ | $2$ |
| `10` | $`a_j+1-a_i`$ | $0$ |

These are four distinct raw names. Different pairs use different entries. The same signed literal works in every private lift, both before and after the last release. A prohibition can also be printed with four proper ternary clauses and two fresh private bits. All earlier restrictions are retained.

## What the rule sees and owes

The history consists of these prohibitions, at most one per unordered pair. Ignore $F$ temporarily and let $A$ be the Boolean vectors respecting just the history. This is a binary CNF, since a prohibition of $`(u,v)`$ is the clause

```math
                       (a_i\ne u)\lor(a_j\ne v).
```

A pair is **full** when all four patterns occur in $A$. Join its positions by an edge. In particular a previously used pair is never full again. Write $`Y=A\cap F^{-1}(1)`$. This is the true target set under the zero releases.

Fix any positive polynomially bounded integer $s$ and any nonnegative $`d=O(\log H)`$ given by fixed computable schedules of polynomial cost. Repeatedly remove vertices with at most $d$ current neighbours from a copy of the full-pair graph. Use as eligible pairs the edges of the remaining graph. The rule is needed only on inputs with all of the following properties.

1. The eligible set is nonempty. Each remaining endpoint has more than $d$ neighbours there.
2. At **every full pair** each pattern has at least $s$ distinct completions in $A$. The rule can see $s$ such target vectors per pattern. For any one removed release it can have the corresponding checked earlier words of $D$ with the entire history, including for the pattern it proposes to delete. These witnesses require no solving of $F$.
3. The live promise for a correct answer is $`Y\ne\varnothing`$. There is no live-set membership oracle.

The rule may choose any eligible pair and any pattern on it, subject to a single obligation. If **every** member of $Y$ has the same pattern there, the returned pattern must be different. It need not identify the common pattern, say whether it exists, fix either coordinate or give any witness at zero release. With two or more true patterns on the chosen pair, every reply on it is safe. This is a question about two simultaneous backbone values on the **current** formula including the earlier prohibitions.

## Algorithm and cost on both cases

At each iteration use implication graphs to list up to $s$ vectors in $A$ for each pattern on each pair. A depth-first traversal tests prefix feasibility by binary satisfiability before continuing, so the work for $m$ outputs up to cutoff is at most $`O(H(m+1))`$ feasibility tests per traversal. Each visited live prefix is on a reported path, and a dead child is charged to its parent. A list shorter than the cutoff is complete.

1. If peeling removes all vertices, enumerate $A$ by the same traversal. Check every candidate against $F$ until one verifies. The bound below makes this polynomial.
2. Otherwise, if some full pair has a pattern occurring fewer than $s$ times, check that entire list against $F$. Stop on a verified answer. If none works, append this prohibition without calling the rule.
3. Otherwise call the rule once. Append the signed prohibition for the returned pair and pattern.

Any appended prohibition removes a full pair from further use. Hence there are at most $`\binom H2`$ updates **in total**, including steps without the rule. If initially live, either we already found a witness or $Y$ stays nonempty by induction. Verify the final word on the original source, and lift and verify on the signed clauses when solving the strip. All preprocessing and statement lengths including every earlier example are polynomial. Each call is on the original instance with its list, with no recursive creation of larger instances by this reduction.

Use a single fixed polynomial clock bounding the proposed rule on the required live inputs, including its preparation and internal calls. Stop and reject on timeout or a malformed reply. The bound is a hypothesis. On a dead input a deceptive sequence of valid-looking replies still pays for at most the displayed number of updates and cannot make a false word pass. This proves the deterministic search implication without assuming that dead branches can be recognized. Conversely deterministic SAT search would give such a rule by obtaining a real assignment and returning any eligible pattern it avoids. An arbitrary proposal implementation is **not** a certificate of infeasibility.

### Size of the terminal list

A set of positions is shattered if every Boolean assignment there occurs in $A$. Every shattered set is a clique of the full-pair graph. By [the shattering inequality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/Shatter.html#Finset.card_le_card_shatterer), $`|A|`$ is at most the number of shattered sets. Order positions by the peeling time when every vertex is removed. For a nonempty shattered set, after its first position there are at most $d$ available later neighbours. Thus

```math
                         |A|\le 1+H\,2^d .
```

This argument counts all possible extensions, including those failing $F$. At $`d=0`$ one gets $`H+1`$, attained by deleting `11` on every pair. No exponential list is traversed in order to establish the stopping test.

### Why small views do not spare the call

For every pattern offered to the rule, fix any of its exhibited targets. At zero release, the [common local proof](when-every-small-view-of-a-false-trial-still-extends.md) still gives the supports for this whole target, even if it violates $F$. In that section the payments are one and these particular pair readings are constants with the prescribed digits. Every history literal is therefore true on its support. Private pads for those literals can be set to zero. The same holds on either side of the proposed prohibition, using distinct exhibited targets for the two sides.

The [earlier-equation argument](which-earlier-polynomial-answers-survive-the-last-request.md) still works under its budgets. At a fixed exhibited target the canonical digits do not change during the interpolation, so every history literal holds throughout. The [binary analogue](when-one-binary-question-picks-out-a-ternary-release.md) uses its own separator criterion. This is a survival result for importing rejections. It does not grant an efficient solver for arbitrary conjunctions of binary clauses with other previous tests. The witnesses the reduction actually supplies use only $A$ and the relaxed release.

A test that uses only the four earlier-list sizes can be made to fail at the first move. For a concrete pair, in one source force `00` and in the other force `11` as below. In both, every earlier count is the same. More generally any proposed first deletion based only on the earlier **target sets** can be made the uniquely bad one by forcing that pattern on its chosen pair. The public programs themselves differ. Nothing in this comparison excludes a rule reading their clauses or inspecting the earlier words.

## Checks on the decision

I compared SAT selectors, membership comparability, backbones and shattering. [Hemaspaandra and Narváez, version 8, Theorem 4.3 and Corollary 4.4](https://arxiv.org/pdf/1706.04582v8#page=10) give hardness for deciding backbone existence on recognizable families. [Ogihara's membership comparability](https://epubs.siam.org/doi/10.1137/S0097539793258131) concerns excluding patterns of membership answers on lists of inputs. Here one may choose the pair on a single changing solution set. There is no need to recognize forced pairs. I grant the general selection comparisons and the Sauer–Shelah bound. They directed the check to preserving the same history on actual signed clauses and charging the construction of all four lists. Priority is open.

[The implementation](../experiments/keeping_one_solution_by_deleting_a_single_pair_pattern.py) at `dd8449473` has an explicit callback. Without its guarantee a failure is inconclusive. The direct binary-source implementation uses one binary satisfiability check on the source together with the history and a proposed prohibition. If the proposal destroys all witnesses on a live source, the opposite pattern is safe.

* The unmarked signed test programs contain just the complementary rows for three bits. For each of two shuffles on 479,520 clauses, all twelve exclusion names were recovered and checked on all eight words. Deleting `11` on the three pairs left exactly the four words of weight at most one. Each verified on 479,532 clauses with padding. The relevant names for `11` were `205747, −87349, 51309` and `−1436, −155669, 228653`.
* In the compact arithmetic model, seven successive implication edges in a cycle and one disjunction of the first two bits, either both positive or both negative, forced opposite patterns. The eighth bit was free. The relaxed release supplied all 256 Boolean targets per source, 64 for every pattern at the first pair. Deleting `11` at every pair without reading the source lost all solutions on the positive source. The direct binary reader preserved a solution on both. At $`(s,d)=(1,0)`$ it made 28 and 22 calls respectively on the negative and positive cases. At $`(6,2)`$ it used ten calls each. These arithmetic checks are separate from the physical pair-name test. The combined arithmetic-sized print was not generated.
* For four positions the check enumerated all 15,625 lists with at most one prohibition per pair. The peak list sizes at minimum peeling widths zero through three were 5, 8, 12, 16. [DeletingOneMeasuredPair](../lean/DeletingOneMeasuredPair.lean) at `e92f854c3` checks the live step, the distinct-pair call count and the terminal bound using Mathlib's shatterer. Lean 4.19.0, Mathlib `c44e0c8ee`, trust zero with warnings as errors, reports only `propext`, `Classical.choice` and `Quot.sound`. The time bound, physical decoding, exposure of the earlier words and composition with the local obstruction are handwritten.

**Main proof unchanged.** The still missing operation for FIND on this family is a uniformly polynomial safe deletion on the live inputs above, or a different means of assembling a witness. Two-variable projections, the returned earlier words and the tested local inference rules supply no such selection argument here.
