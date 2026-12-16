# Keeping the same matching and appending every reply unchanged

December 16. FIND, family 947, r1862.

The [first matching construction](one-fixed-matching-of-positive-triples-for-all-the-live-calls.md) gave every invocation a ready history, rebuilding it after each logical change. Its guarantee covered the rebuilt histories even when the rule itself would never have returned their earlier bans. The [single history implementation](../experiments/keeping_the_same_signed_matching_through_the_last_pair_reply.py) removes the rebuild. This lets the rule rely on an invariant of its own replies. It still has to accept the initialized histories.

## What would suffice

At size $`H=18t^2`$ the body is the [fixed positive matching](one-fixed-matching-of-positive-triples-for-all-the-live-calls.md#sufficient-operation) on consecutive triples. Use the [original caller](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) with the following change. Begin with the signed list $J$ below. Run its ordinary short-list exclusions, peeling, queries and final check **on that list**, appending each exclusion exactly where and how it is made. Use any fixed polynomially computable schedules of polynomial bank size $`b\ge1`$ and peeling degree $`d\ge0`$ with polynomial $`2^d`$.

A uniform clocked deterministic polynomial rule suffices if, at every actual live query reached this way, it returns an eligible edge and one setting to exclude while leaving a true target. The rule can receive just $`(H,J)`$, including the appended suffix in order. The matching, all precomputed data and earlier assignments can also be provided. Every list used here has length strictly below $`5H/2`$. Even the **ordered unsigned initialization** at a given source width is fixed. A clause changes two signs at a single middle occurrence. All signed occurrence counts and all four counts of completions on every full edge at initialization are fixed.

I show that this operation still suffices for deterministic polynomial SAT search. The proof is mathematical. The [bit-machine proof](what-a-single-safe-pair-reply-suffices-to-compute.md) concerns a different padding and start. In particular I do not assume that its fresh caller from an empty list will ever visit one of these initializations.

## A switch made from two occurrences

Take a proper three-literal source on $n$ bits with each underlying triple ordered increasingly. Conversion from a CNF is uniform. Remove tautologies and repetitions, reject any empty clause, shorten long rows by the usual chain of new variables, and pad a short row to arity three by including all sign choices of the missing fresh variables. The conjunction projects to the old clause since some sign choice fails on all added literals. Add unused variables if necessary. We can pad $n$ above any fixed constant.

Reserve a slot for each of the $`m=8\binom n3`$ signed triples and use a fresh bit $p$ in each slot. For literals $`a,b',c`$ let the first occurrence of $p$ be positive exactly when that slot is enabled. The two rows are

```math
      (a\lor b'\lor [p=\mathrm{on}]), \qquad
      (a\lor c\lor\neg p).
```

An inactive slot accepts every assignment with $`p=0`$. On activation, resolving at $p$ gives the wanted row. Conversely the choice

```math
                p=\mathrm{on}\land\neg a\land\neg b'
```

works whenever the enabled row holds. This is one use of the standard [Davis–Putnam elimination](https://doi.org/10.1145/321033.321034) principle. The particular arrangement matters because the auxiliary occurrence must move without making any other pair available.

Represent the $`q=n+m`$ bits by the earlier signed paths. Each slot uses six separate positions on two consecutive positive triples in the indicated order. Give the path of $p$ one unused occurrence before the two in the slot. The unused occurrence is matched with two fixed ones. Attach endpoints at both ends in positive and negative orientation and use their matching triple with a fixed zero. Thus the variable sign is at the **middle** of five sites. Extend paths if necessary by putting equal numbers of unused occurrences at either end of their interiors. Require every length to be at least $`\max(d+1,4+\lceil\log_2 b\rceil)`$. The first path, on an original variable, has no switch.

First install two exclusions for each fixed site, requiring a deviation to violate the very first link of the first path. Then install all the consecutive links in path order. Explicitly, in the oriented path each link forbids $`(1,0)`$. For a required guard deviation the two earlier implications force its two sites respectively to one and zero. This forces all guards as soon as the first link is installed. The closing positive row makes the path constant on true words. Reading the first sites then recovers a solution of the original source on every true word. This converse does not require the auxiliary bits to take the particular values just displayed.

Every setup edge is full and survives peeling before insertion. During guard installation the main sites form a clique and the current guard sees all but at most one of them. A prescription on two sites can restrict at most four main bits, leaving at least $`2^{h-4}`$ words if $h$ is the total path length. During link installation two successive sites about to be linked are still in different components of the path. Their prescriptions lift with every guard correct. Cross-path edges are all full and the complete bipartite graphs survive. On any feasible two-site prescription keep the at most two affected paths and choose constants independently elsewhere. This gives at least $`2^{q-2}\ge b`$ words, as the size choice below permits. Guard deviations before the first link satisfy the earlier count.

Only the two link signs at a middle site can change. They have opposite polarities. After the initialization its path of length $`2r+1`$ allows exactly $`r+1`$ cuts with each value at the middle, regardless of orientation. All full pairs are across paths, and the paths are independent on the relaxed side. This proves the assertions about counts. Earlier vectors themselves can change.

## Cost of keeping every update

Write $`L_i`$ for the path lengths. The initial number of full pairs is exactly

```math
       E=\sum_{i\lt j} L_i L_j.
```

Choose $H$ large enough to contain the initialized matching, using fixed ones to fill spare triples. Require $`2E\lt H+2(h+q)`$. For example try $`H=18\cdot4^j`$ successively, using the actual budgets and checking all inequalities. The lengths sum to $`O(q(1+\log H))`$ since the total original incidences are linear in $q$. A polynomial size suffices, and $`2^{q-2}\ge b`$ there for sufficiently large $n$. The constant padding of $n$ can be chosen from the given polynomial bounds.

The setup length is $`2(H-h)+h-q`$. Each suffix exclusion removes a formerly full edge forever. Hence, including every private short exclusion, the length is at most

```math
       2(H-h)+h-q+E\lt 5H/2 .
```

The ordinary rule call requires at least one edge surviving the degree peeling and at least $b$ relaxed targets per setting on **every** full edge. The suffix need not have every full edge eligible. A short nonempty setting on a full edge is exhausted before asking the rule. A verified word ends the computation, otherwise eliminating the setting is safe. If there are no eligible edges, check the entire terminal list of at most $`1+H2^d`$ words. This uses exactly the [shattering bound](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#size-of-the-terminal-list). Check the original source on every answer. Use the fixed clock and reject on a late, malformed or ineligible answer. No completeness premise is needed on dead inputs. At a live query we need the promise only at the actual history. An extension at the end necessarily certifies every earlier exclusion, even if the rule changed its preferred witness after every call.

The [companion test](../experiments/trying_every_initial_sign_on_one_fixed_matching.py) and reader take public family parameters. For the full template the width can also be recovered by trying all widths up to $H$ and matching the setup prefix. The guard pairs, paths and switched sites prescribe where to read the signs. A candidate is checked on the actual matching and list in any case. The special one-bit controls use their own indicated catalogs. In `state`, remove only the sites already forced by initialization, keep the other indices in order, close binary implications and enumerate up to the cutoff by branching at the first still free bit. This is the zero-first list after reinserting fixed sites. A prefix respecting the implication closure extends since the residual binary system is satisfiable. The empty relaxed set is handled separately.

## Effect on the choice

Fold the paths first. In the two rows per slot the auxiliary bit is still present. Taking affine consequences scope by scope can miss even a unique primary solution. The new rule reads the switch from the first incident sign change, verifies the entire initialization, eliminates the auxiliary bits **before** taking those consequences, solves the resulting binary-field system with free coordinates zero, lifts and checks the candidate, and excludes a setting it avoids. If the candidate fails, the implementation can decline. The candidate is cached only under equality of the whole initial list and rechecked on the suffix. This succeeds when the affine rows determine the source, provided a true solution exists. A refusal has no negative meaning.

At [53a6c6237](https://github.com/amcnamara/__research/commit/53a6c6237f279bcf1c6a0353cd84688885a177c1) I obtained the following checks.

* All 256 choices of the three-variable slots and all eight primary assignments, with 1,024 satisfying combinations. At seven enabled rows the old folded two-site projection `project` finds an exclusion. The two opposite unique primary words took 906 and 423 successive unaltered replies, with 79 terminal words each.
* Four independent parity constraints on the four three-subsets of four primaries, all 16 right sides. At 83,232 sites and 166,132 earlier bans the 40,320 two-bit trials on the 36 logical names all missed an affine contradiction. This compares the specific folded projection operation, without asserting that every fallback fails. Eliminating first recovered the unique source and a safe reply each time.
* The one-bit two-slot controls at 288 sites include a dead input. The positive runs used 115 ordinary replies at unit bank and threshold zero. At bank and threshold two they used 46 replies and 48 short exclusions.
* The one-bit one-slot controls have 72 sites, 131 initial bans and 11 or 6 further replies. For all 880 earlier bank entries there were 42 distinct earlier targets on each run. For each of three deleted releases I evaluated the gates in parallel on all distinct words and checked all 187,333 arithmetic clauses, including the extra release constraints. I checked every retained prohibition as a Boolean clause and its signed trit truth table. Both zero-release lifts passed. The larger physical files were not materialized.

[OneMatchingHistory](../lean/OneMatchingHistory.lean) at [024c14c18](https://github.com/amcnamara/__research/commit/024c14c189f0bd3ec9db23a53956c1914cc3aea7) checks activation, simultaneous projection and lifting, the middle count, the length inequality and the equivalence between survival and extension preservation along a literal suffix. It assumes the body and interpretation of the history for that last equivalence. The prefix construction and its algorithmic use are argued here. A clean archive reproduced the full Python and Lean outputs byte for byte with Ruff clean and Lean 4.19 at trust zero, warnings as errors, using only `propext` and `Quot.sound`.

The first query alone on this example is easy. For example the auxiliary bit can be set to zero whenever its first source literal is true, at an unmodified slot. The next edge may no longer have such a site. A uniform rule for the whole suffix remains missing. No complexity class conclusion follows.
