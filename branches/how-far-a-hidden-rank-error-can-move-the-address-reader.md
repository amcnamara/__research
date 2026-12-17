# How far a hidden rank error can move the address reader

**Automatic acquisition for [BIAS](../OBLIGATIONS.md#claims).** The visible set in the [remaining rank test](which-hidden-clauses-survive-the-visible-choices.md) may be completely unknown here. Even the decomposition into visible blocks is unnecessary. The cost will instead depend on how many old names are near the exceptional sites, and on a public count of ambiguous signs. No universal bound on these quantities is known.

Use proper old ternaries with a unique solution, ignoring duplicate clauses. Join names appearing together in a clause. For any set $V$ of names, let $`B_j(V)`$ consist of sites at graph distance at most $j$ from $V$. Suppose the true values on $V$ leave signed rank exactly $`n-|V|`$ on the remaining names after dropping hit rows. Let $d$ be a nonnegative integer. The test below takes polynomial preprocessing for fixed $d$, and then at most

```math
              3^{|B_{d+2}(V)|+a_d}\mathrm{poly}(L)                       \qquad (1)
```

bit operations to find the word. Here $L$ is old length and $`a_d`$ is the number of sites with **both** signs still proposed after $d$ rounds. The same bound works with $V$ replaced by the unknown support of the [signed surplus](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives), since setting that support correctly also gives the stated rank. Thus for fixed maximum occurrence and fixed $d$ the exponent costs at most a constant times the rank surplus plus the ambiguity. The value of $`a_d`$ need not be small even when the surplus is small.

## Candidates from the printed old clauses

A candidate for a name is a signed literal $t$ on it and an incident row $p$ containing $t$. It claims $t$ is true and is the sole hit of $p$. The other rows containing $t$ must have **all** their literals true in this prediction. Keep the candidate initially only if those demands agree, including the two false partners on $p$.

For each subsequent round use only the previous lists.

* A sole hit $v$ of row $j$ is available if $`(v,j)`$ is present and each other literal of $j$ has its opposite sign present somewhere as a candidate at its own name.
* For $`(t,p)`$ require availability of its own sole hit. Also require some available sole hit on each row containing the opposite of $t$, with that opposite marked false.
* For each other row $j$ containing $t$ write $`a,b`$ for its other two literals. Require some candidates $`(a,i),(b,h)`$ with $`i,h\ne j`$ such that the four signed incidence rows at $`p,j,i,h`$ sum to zero over the binary field. The identities are tested separately. There is no request for a consistent global list of pivots.

## Why the true candidate persists

For every site outside $V$ select an original clause on which it alone hits. Its visible literals are all false. After fixing $V$, these critical rows form a basis, since they restrict to distinct units on the true columns and the signed rank is minimal. On every surviving row, the signed vector is the sum of the critical rows of its true literals. This also proves the assertion about the surplus support. In that case the [old elimination residuals](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives) are zero off the support, and each surviving row still has all its true indices outside that support.

At distance greater than two from $V$, consider any incident row. It and all critical rows of its three sites still have their original three entries. Its number of true literals is odd, by summing the coordinates of the expansion. If just one, the clause is exactly that site's critical row. Thus the selected candidate is initially present, including agreement on every partner. At distance greater than $`j+3`$ the selected candidates at the site and all its neighbors survive $j$ rounds by induction. A clause on the opposite literal has only one hit since it cannot have three. That hit is available. On a different clause with the same signed literal, all three sites hit and the four-row identity is exactly the signed expansion. This proves survival through $`j+1`$.

Predict the unique sign when present and make any deterministic prediction elsewhere. Every prediction error belongs to $`B_{d+2}(V)`$ or to a site counted by $`a_d`$. To search to radius $r$, take the first failed clause and branch on flipping one of its three not yet flipped sites, freezing that change. A failed clause has some literal true in the original solution. Along a path flipping only erroneous sites this gives an available correction. At most $r$ such changes are needed if the prediction error is at most $r$. Increasing $r$ one at a time gives (1). One can use only the initial predictions at each radius. No correctness test on $V$ is needed.

For a polynomial clock stop at a fixed multiple of log length in radius. The generating side verifies the whole old assignment before using it. Compute its actual measured address and test equality against the proposal, giving signed difference $`1-2^{-t'}`$ with $`t'`$ measured bits on covered unique sources. Score zero on every proposal on failure. The [receiving test](recovering-the-old-word-from-shifted-address-pairs.md) needs exactly this uniformity of the caller on unsuccessful trials. This gives no NO acceptance and no general guarantee above the genuine threshold.

## On the same signed word

[The executable](../experiments/reading_the_critical_partners_before_the_genuine_address.py) at `02bcbe835` receives only the old clauses and arity for its predictions and search, with depth and radius budgets. The earlier [overlap test](when-two-clean-patterns-keep-the-genuine-address.md) uses a list of templates, exterior clauses and field evaluations. Here the only partner test beyond literal consistency is cancellation of four rows. No template, center or decomposition goes to this reader.

On the identical 28-name input, the following results use radius 22 to compare the three search paths. A blank site gets the negative default and a site with both proposals gets the positive default.

| Rounds | Blank | One sign | Both | Prediction errors | Search calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 3 | 11 | 14 | 9 | 462 |
| 1 | 10 | 17 | 1 | 7 | 8 |
| 2 | 16 | 12 | 0 | 9 | 12 |

The two-round reader with radius 16 recovered the same word 74229306. Only **after** recovery, enumeration found a smallest sufficient visible set of four sites, namely 1, 2, 5 and 23. The same seed 4101 again gave forecast 24. In the clean archive I also passed that recovered word to [`signed`](../experiments/choosing_several_right_sides_at_the_genuine_address.py) with the same seed. Both genuine endpoints passed 4,782,732 signed ternaries on 1,152,924 names. The conditioned loop parity scored one against $`9/16`$ over the 32 replacement addresses.

For 8, 16, 32 and 64 added layers the two-round test still left 16 blanks, no doubles, and correct signs at all nonblank sites. It visited 15, 176, 86 and 205 nodes respectively at radius 16. The largest input had 394 old names. The constant number of blanks persists beyond eight layers. In the [layer construction](../experiments/retaining_two_centres_of_the_measured_clause_overlap.py) every clause joins only the same or adjacent layers. Initial options depend on incident rows, and one update examines options only at neighbors, including the two partner pivots in each cancellation. Thus after two rounds the signed neighborhood through three layers suffices. Renaming and sign changes preserve the number of choices and correctness relative to the transformed word. Extension beyond eight layers retains the two end neighborhoods and repeats an interior neighborhood. The 8- and 16-layer results have equal blank counts and no doubles. Each extra translated layer therefore has zero blanks and doubles, and the verified signs on it persist.

There is also a direct failure of the ambiguity bound. In the [stretched chains](when-a-parity-contradiction-finds-another-false-literal.md#a-long-minimum-with-two-decisions) the signed surplus is two and maximum occurrence is bounded. Every internal chain site occurs once in each sign. A long segment avoiding the constant-radius neighborhoods of the surplus support and endpoints retains **both** options for any fixed number of rounds. In fact the correct false guard signs persist by the radius argument. At initialization either chain sign can use its only incident row in that sign. At the next round the local readings corresponding to a constant chain of either value give a sole hit in both adjacent clauses using those same guard signs. Induct from both-sign survival on a segment to its interior, losing one site per end per round. Thus the public ambiguity count can grow linearly. This says nothing against a reader using the earlier long parity test or trying a different global orientation.

The clean Python replay was identical. [Lean](../lean/CriticalPartnerRadius.lean) checks `twoHits` for the parity step and `survives` for radius propagation given the local retention implication. Lean 4.19.0 with Mathlib `c44e0c8ee` at `-t 0` used `propext` and `Quot.sound` on the first and no axioms on the second. The identification of critical clauses, the algorithm and the signed comparison are mathematical arguments with the recorded finite checks.
