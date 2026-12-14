# Recovering mixed fork starts after a serial prism cycle merge

[The signed matching test](signed-exact-one-choices-at-a-merged-serial-prism-marker.md) proves the nonstart elimination works for every pattern under this promise. Translate each nonaffine three-choice table to its signed incidence bits and use the two-ended matching solver when applicable.

**Result.** The [received reader](../experiments/recovering_mixed_fork_starts_from_a_merged_prism_guard.py) can decide survival and recover a priced core on a growing family where both constant trials and all their bounded-radius variants miss. The [original two-name sampler](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md) then works exactly in expected polynomial time. The criterion below is sufficient. Unrestricted survival on this [single-transposition promise](a-single-merged-cycle-at-the-original-serial-prism-tap.md) remains NP-complete.

## Decide existence from the received clauses

Keep the ordered unpadded six-use serial promise, both tap polarities, fourteen internal comparisons and one last-to-first successor transposition preserving the independent default. Reuse the numbered inverse and [at most 64 disjoint activation patterns](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#recover-two-small-tests). A case records a compatible lock count, prescribed private contacts, and clauses on the core $V$ with every other private site ordinary. These clauses characterize existence at a fixed core. The prior two uniform trials are still tried first.

Here is the new fallback on a surviving case. Its input contains neither an upstream formula nor a choice of truth orientation.

1. From the [two directed paths](which-prism-guard-words-use-the-same-two-paths.md), force the names dominating the exit in each color to the value of that color. Every nonconstant primary word has both paths, so a conflict rules the case out. Use units and pure literals, saving the commitments. The two successors at each blue fork form its private start pair. These pairs are disjoint.
2. Eliminate the nonstart names by [bounded variable elimination](https://cca.informatik.uni-freiburg.de/bounded-variable-elimination/). Take the resolvents between the positive and negative uses, dropping tautologies and duplicates. Require at most one use of some polarity at the elimination step and new width at most three. Existence at the remaining bits is exact. Conflicting demands on the deleted bit would violate their resolvent. The number of clauses never increases. Simplify units and pure literals again.
3. Require all residual clauses positive except for exclusions $`(\neg x\lor\neg y)`$ on actual start pairs. A remaining positive use must still have its negative mate clause by purity. Each unfixed such pair can be oriented with exactly one true entry. If both were zero, raising either preserves every positive requirement and the exclusion. For pairs absent altogether, respect saved choices and assign unused bits freely. Represent each free pair by one bit in increasing name order and its complement.
4. In this signed projection additionally eliminate variables with at most one use of each polarity whenever the new width is at most three. Save their deleted clauses. Group by unsigned scope, intersect the legal tables on each scope and require each result [exactly affine](../experiments/intersecting_signed_attachments_on_the_same_three_guard_selectors.py). All tables have at most eight entries. Solve the resulting linear system over $`\mathbb F_2`$. In reverse order set an eliminated bit high if a positive clause demands it, low otherwise. Free bits lost through tautologies can be zero. Recover both starts of each pair.
5. Return to the original case clauses with just these starts fixed. All negative pairs at blue forks are resolved. Take the greatest dual-Horn completion on all remaining core names and check every clause. Existence follows from the preceding steps, even though this completion need not reproduce earlier pure-literal choices.

A positive case suffices. A negative requires all cases decided negative. Otherwise the reader declines. The work to this point is polynomial, including all scans of the signed input. Each elimination removes a name and generates at most as many rows as were removed. No estimate of the number of oriented solutions is used.

## Pay the complete group once

For a returned pattern and core with $l$ compatible locks, the initial credit $M$ is the [folded private count](which-prism-guard-words-use-the-same-two-paths.md) with those private pins times $l/4$, when the count includes all four locks. The reader can also unrank a legal full primary word and close its service labels. It restarts the inherited scan on **all** original projected masks including starts that are both zero. Only the exact pattern and core paid initially are skipped. In particular elimination, orientation and pure assignments are for discovery alone.

With $c$ surviving constants and one independent default, start at total $1+c+M$. Only the default outcome needs the scan. For each new positive group weight $h$, if current total is $T$ the scan continues with conditional probability $T/(T+h)$. The probability still scanning remains the reciprocal of the running total. Thus for $W$ surviving primary words, including constants, the floor XOR is one with probability $W/(1+W)$. On certified absence simply use $W=c$.

With $b$ forks and $L$ shared literal sites each positive group still pays at least $`\max(1,2^{b+1+\lfloor L/5\rfloor-38})`$. The [expected delay and thermal correction](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#pay-for-the-empty-masks-after-the-swap) apply without change. They include scans of empty masks, positive-gap proposals from the edited comparisons, and all retries. This produces the requested pair with an independent fair first bit. It makes no claim about an efficient draw of every internal spin.

## An unbounded obstruction to both uniform starts

Use $`s=2^k\ge4`$ and variables $`X_{ij}`$ on an $s$-by-$`s`$ torus. Write $`b_{ij}=(i+j)\bmod 2`$. In addition to one check at every site, include a distant check with requested bit $e$:
```math
 X_{ij}+X_{i+1,j}+X_{i,j+1}=b_{ij},\qquad
 X_{00}+X_{s/2,0}+X_{0,s/2}=e
 \quad\text{over }\mathbb F_2.
```
These are distinct three-site scopes. The first system has the checkerboard solution $X=b$. For commuting cyclic shifts $R,C$, squaring $I+R+C$ doubles the offsets, so $(I+R+C)^s=I$. The solution is unique. [MixedForkTorus.unique](../lean/MixedForkTorus.lean) verifies injectivity directly on periodic Boolean arrays. The last check accepts exactly at $e=0$.

For each check print four signed clauses forbidding its wrong inputs. Apply the [switched constructor](../experiments/check_exact_prism_sampling_across_late_sat_branches.py). Introduce $z$ and one new variable $t$ per clause $(a,b,c)$, replacing that clause by
```math
 (z\lor a\lor\neg t),\qquad(t\lor b\lor c).
```
Append $`(\neg z\lor j)`$ on every other variable $j$, including auxiliaries. Use the [six-use guard](two-directed-choices-at-the-six-regular-guarded-prism.md) with no additional variables. Before editing, the all-one upstream assignment works in both versions. As in the [branch activation](a-single-merged-cycle-at-the-original-serial-prism-tap.md), transpose the marker image with the signed slot testing the negative private start of $z$. Use the complementary rail with the inverted marker so that the default agrees. On activation the negative start must be one, hence the positive start zero.

Here is what the reader obtains without the original coordinates.

* At the forced entries and exits the blue clauses give one exclusion on the two starts of each unfixed fork. Along each arm an occurrence can be true only if its predecessor is true. The clause path forces the disjunction of the occurrence bits. In a ternary clause it gives $`(u\lor d),(\neg d\lor v\lor w)`$ with a private split $d$ and occurrence sites $u,v,w$. The internal merge can be set true by purity since its exit is true. Padding chains on either path are fixed by domination.
* On the positive $z$ arm all occurrences become zero. On the negative arm the occurrences are pure positive in order starting at the pinned end. Setting them true satisfies the appended clauses. The now unused final occurrences for their other literals can be set false by purity. Each of the first split clauses now requests the two occurrences for $`a,\neg t`$, and the second uses a split for $t,b,c$.
* Each remaining occurrence along an arm has one negative use, in the implication to its predecessor. Resolving it transfers any positive request to the preceding site, including the request from the next occurrence on the chain. Its unique negative clause stays binary until eliminated. Resolving a red split makes one positive triple. These operations work in either order, since the only substitutions into the red clauses are replacements of individual literals by their predecessors. Width never exceeds three. Both signs of each original variable are used, and both signs of each auxiliary still occur. Hence the positive requests at the start pairs are exactly the two- and three-term requests above. No other pure literal can remove a needed pair.
* Orient each pair. In the generator order the smaller name is the positive start. Reversing a pair just changes a variable sign. Every auxiliary occurs once with each sign. Eliminating these gives exactly the original parity groups. Each original variable has repeated uses of each polarity throughout. Thus the reader accepts the class, with a core if and only if $e=0$.

On the positive side, a pair of starts both zero on any original variable would permit either orientation in an upstream solution. Indeed every positive request already holds and promoting either start preserves it. This contradicts uniqueness. Consequently **every** surviving nonconstant has the original starts forced by the checkerboard. In the generator's numbering, any successful assignment on the smaller starts has distance at least $s^2/2$ from each uniform trial, irrespective of auxiliary choices. The numbering qualifier matters for the distance statement.

Even after path pins, units and pure literals the search cannot split into only small components. Resolution cannot connect previously separate components. Orientation only identifies names already linked by an exclusion. The final torus is connected on $s^2$ variables, so one earlier component had at least that many names. The number of primary sites grows polynomially in $s$. This defeats the [earlier logarithmic component test](../experiments/reading_a_single_viable_pair_in_an_unpadded_six_use_prism_guard.py).

There is also no direct q-Horn weighting on that simplified component. Literal weights are nonnegative, complementary literal weights sum to one and a clause has weight at most one. These inequalities survive resolution, since the two pivot literals use one unit in total. At the paired stage an exclusion implies that the two positive weights sum to at least one. Decrease them to sum to one. This respects the positive requests and the exclusion. They now define complementary weights on the oriented variable. Resolving the auxiliaries would give such weights to four parity exclusions, but their mean weight is $3/2$ by balanced signs.

## Signed tests

[Checker](../experiments/check_mixed_fork_starts_on_merged_prism_guards.py) at d18ea147, rechecked from its archive. The two 141-primary guards use one upstream variable and two unit clauses, either repeated or opposed. On their complete small cores all 1,848 two-site pin patterns agreed with enumeration, 588 feasible and 1,260 infeasible. There were no declines. On the actual service labels the twelve transpositions gave these numbers of **nonconstant** words for either tap polarity.

| Activated requirement | Repeated | Opposed | Prior uniform witness on the repeated input |
|---|---:|---:|---|
| Private start 74 high | 717,120 | 0 | No |
| Pool contact 83 high | 145,152 | 62,208 | Yes |
| Pool contact 83 low | 1,465,920 | 93,312 | Yes |

The low test compares the ordinary primary against the fixed zero. The high tests compare the marker and the appropriately oriented rail. Each adds one accepted constant and the separate default. For site 74 the only surviving smaller-start mask is $(1,0)$ on the repeated input. Its three groups have masses 181,440, 259,200 and 276,480. The reader pays the first and the stopping test checks the remaining alternatives, including the default. The ten positive edits all returned genuine label sets. On this small activation propagation after the dominator pins suffices, and small component enumeration is affordable too.

At $s=4$ both signed primary lists have 11,439 names and 85 forks. After the recovered activation unit and simplification the largest component has 576 names with 628 clauses overall. The earlier [pair orientation](../experiments/quadratic_horn_weights_on_signed_pivot_clauses.py) drops 68 rows. The new projection gives 84 exclusions and 68 positive rows of each width two and three. The 17 resulting parity groups give a restored primary word with 1,307-bit group mass for $e=0$ and certify no nonconstant for $e=1$. This test starts at the signed primary and pattern interface. The 141-primary tests start with edited service triples. Neither materializes a new microscopic print.

Run from the repository root with NetworkX available. The Lean result at 3a8ded15 uses the standard library alone and reports only `Quot.sound`. It checks the grid identity. The projection, inverse and probability arguments are separate.

```sh
PYTHONPATH=experiments python3 experiments/check_mixed_fork_starts_on_merged_prism_guards.py
lean +leanprover/lean4:v4.19.0 --trust=0 lean/MixedForkTorus.lean
```
