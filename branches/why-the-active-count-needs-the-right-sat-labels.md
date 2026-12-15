# Why the active count needs the right SAT labels

**SIZE remains open.** The true SAT answer on a single extra family matters even if we preserve all YES answers, every affine packet test and all NO answers with small polynomial calculus refutations. On the same ordinary permission cube we can change just a table of maximal NO answers. The changed function is monotone and can require exponentially many general Boolean gates. The changed answers are all false positives. In fact two stronger queries to this function recover exact SAT, and the entire table domain has a cheap circuit recognizing it.

This control also gives simultaneous sharpness for the [shared and private sample bounds](how-many-rows-support-an-active-gate-count.md). A second comparison, making the same changes to a cheap relaxation, separates the strength of the active counting rule from the actual circuit cost. Neither comparison supplies a law whose positive rows are genuine SAT positives.

## Parameters and conclusions

Take ordinary signed clauses on $v$ names and $`n=8\binom v3`$ permission bits. A zero requires the clause. Consider an integer gate budget $`s\ge n^2`$, $`L=s^2\ln s`$ and $`\tau\ge1`$ with $`\log_2(s\tau)\le\gamma v`$ for a sufficiently small absolute $`\gamma>0`$. For every sufficiently large $v$ we obtain the following.

1. A rectangular table $U$ of $`\Theta(\tau L)`$ maximal negatives. Each input permission on that table depends on at most one address bit. The table is recognizable with $`O(n)`$ gates. Every member needs degree $`\Omega(v)`$ and size $`\exp(\Omega(v))`$ for ordinary polynomial calculus refutation, even allowing formal literal complements, over any field. None contains a complete affine packet.
2. A subset $`E\subset U`$ of size $`\Theta(L/\ln(2+\tau))`$. Change the answer on just $E$ to positive. The resulting function admits the [fixed active rule](charging-only-true-gates-on-sat-permissions.md) at budget $s$ with **one exact witness for each changed word**. Its law uses $`O(s\tau)`$ negatives per positive, all from $`U\setminus E`$. At $`\tau=1`$ this attains the three necessary orders $`\Theta(L)`$ distinct negatives, $`\Theta(L)`$ positives and $`\Theta(sL)`$ positive-negative incidences simultaneously.
3. The law works for **any** labeling off $U$ with that same table. Taking $s$ exponential in $v$ at $`\tau=1`$ gives the exponential general circuit bound on the altered language. Taking any fixed polynomial budget at least quadratic in $n$ changes only polynomially many inputs to obtain that active certificate.
4. Starting instead from the cheap relaxation below, when $`\tau=1`$ changing $`o(L)`$ table entries cannot earn this certificate at budget $s$. For a typical random change as in the proof the largest certifiable budget is $`\Theta(s)`$ while the binary circuit size is $`\Theta(s^2)`$.

No membership in NP is asserted for the arbitrary table. In particular this is a test of what semantic promises and what cost measure one may use when arguing about SAT. The construction can choose a different table at each length and budget.

## Maximal negatives with hard ordinary refutations

Use the [three-permutation calculation](what-the-cubic-matching-transfer-costs-on-formal-literals.md#a-direct-count-after-deleting-one-hole) up to and including the source lower bound. We need no subsequent matching transformation. Take the union of three permutations on $h$ vertices per shore, remove one right vertex and merge duplicates. Both degrees are at most three. For all large $h$ one can ensure at least $`|A|/2`$ unique neighbors for every nonempty set $A$ of at most $`ch`$ pigeons, for a fixed $`c>0`$. By [Mikša and Nordström, JACM, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38), the graph functional pigeonhole formula needs ordinary degree $`\Omega(h)`$ and exponential size. Its edge variables give a demand per pigeon and negative pair clauses at both shores. We retain the original signs and clause convention.

Take any inclusion-minimal unsatisfiable subset of these clauses. Every remaining pair clause can mention only variables whose pigeon demand remains, since otherwise setting the unused variable false satisfies the pair without harming any other retained clause. More explicitly, an assignment satisfying the other clauses exists by minimality. Setting the variable false only helps the remaining negative literals. There are more than $`ch`$ remaining demands. Otherwise repeatedly give one pigeon a unique neighbor in the current set and remove that pigeon. This assigns distinct holes to all the remaining pigeons and satisfies the subformula. Every retained demand touches at least one pair clause, or it could be met independently. Thus at least $`ch/2`$ negative pairs remain.

Pad a clause with fewer than three names to proper triples by using fresh private names and all sign choices on them. This is equivalent to the clause. Even minimality is preserved. On removal of one padded row, satisfy all old clauses except its source clause. That clause must be false. Set its private bits to falsify exactly the removed choice of signs. Every remaining padded row is then true. Hence releasing any single compulsory permission gives a genuine positive. The resulting vector is a maximal negative for SAT.

For a linear number of the negative pairs give the private padding name **two** possible fresh names, chosen by a single bit, still using both signs of the chosen name. Allocate all these names in advance. Different pairs use disjoint private names. All other names and rows are fixed. Every address yields a different maximal negative. Every physical permission is a literal of an address bit or a constant. A padded unit has four rows on one triple, two of each parity. A padded pair has one of each parity. Unpadded demands have disjoint triples. No address contains a complete parity packet.

Restriction of every private variable to zero sends the padded formula back to the minimal subformula, dropping satisfied axioms and retaining each old clause. This restriction can only decrease the degree and the number of monomials in a refutation, including a proof with both signs as formal variables. Multiplication by a restricted name becomes zero or the original line, and the complementary name gets the opposite constant. The old proof could simply be run on the original functional formula. This proves the claimed lower bounds on the padded set. The [formal PC comparison](what-the-cubic-matching-transfer-costs-on-formal-literals.md#why-degree-transfers-before-size) also explains the Boolean quotient and size conventions. Here no affine expansion of a monomial is needed.

The number of names used is $`O(h)`$ uniformly. Take $h$ a small fixed fraction of $v$, leaving at least three unused names. With $K$ a large fixed constant take a power of two $m$ satisfying
```math
K s\sqrt{\tau\ln s}\le m\lt 2K s\sqrt{\tau\ln s}.
```
For sufficiently small $`\gamma`$ there are enough choices for $`2\log_2 m`$ address bits. Freeze all other choices. Read the first and second halves as the row and column of the $`m\times m`$ table $U$. Equality to the template, allowing either permitted bundle of bits per switch, is an $`O(n)`$ test.

## What the two decision functions see

Let $B$ be the following relaxation. Reject on inconsistency of the extracted complete parity packets. Also reject if the required clauses include every compulsory row of **some** table cell. The latter is a conjunction of the fixed requirements and one disjunction per switch, testing that either its first or its second bundle is wholly required. There is no enumeration over addresses. These two rejection tests are preserved under adding clauses, and each is sound. Thus $B$ is monotone in permissions, equals one on every SAT positive, rejects $U$, and is correct on every union of complete packets. The [shared elimination cost](charging-only-true-gates-on-sat-permissions.md#what-a-successful-law-must-hide-from-elimination) bounds its size by $`O(nv^2)`$. The monotonicity is semantic. The implementation uses arbitrary negations.

For $`f\in\{\mathrm{SAT},B\}`$ write $`f_E=f\lor 1_E`$. The result remains monotone because every strict increase of a changed cell is SAT. Both functions still agree with SAT on all positives, on complete packets, and on every instance with an inconsistent set of extracted packets. The variant $`\mathrm{SAT}_E`$ in addition agrees on **all** negatives having ordinary refutations below the degree or size lower bounds above. The variant $`B_E`$ makes no such additional claim.

There is a short test that separates the altered answers from real SAT. On the three spare names require a clause of three positive literals in one query and a clause of three negative literals in the other. No table entry occurs among the resulting inputs. A satisfying assignment satisfies at least one of these clauses. So exact SAT is the OR of two calls to $`\mathrm{SAT}_E`$ on the strengthened words. A fake positive fails this consistency test even though it can pass the indicated proof-cost promises. Conversely an exact SAT oracle together with the table-domain predicate does not specify which arbitrary subset to accept. A lower bound on the altered answers supplies no lower bound on the cost of the two-query composition, whose logic might simplify.

## Choosing the changed cells and the witnesses together

The following argument uses only the projection of each permission to a constant or one address literal. All probabilities describe a way to choose a finite table and finite samples. The circuits eventually challenged are allowed to inspect all those choices.

Write $`\ell=\ln(2+\tau)`$ and change each cell independently with probability
```math
p=\frac{1}{10^4\tau\ell}.
```
Let $`P_* = p m^2`$ and $`a=\ell/4`$. With probability tending to one the number of changed cells lies between $`P_*/2`$ and $`2P_*`$. Also, for each fixed row, every column bit takes **both** values on unaltered cells of that row, and likewise with rows and columns interchanged. A union bound for failure of this latter property costs at most $`4m\log_2(m)\,p^{m/2}`$.

At every changed cell choose two samples, one of unaltered cells in its row and one in its column. Include enough representatives in each for both values of every varying bit. These cost $`O(\log m)`$ rows locally. Further entries will be specified below. The semi-filter accepts a trace if it hits **each** sample. It is upward closed, accepts the whole negative space and excludes the empty set. A literal true at the changed cell is seen in both samples. An opposite literal is absent from at least one since that axis is fixed. This proves exactness on all physical input positions.

For an AND with output $g$, an active loss requires that $g$ be true at the marked cell and miss at least one sample there. It is enough to bound these misses simultaneously for all signals $g$ computable in size $s$. The number of circuit descriptions with one indicated signal is at most $`\exp(C_0 s\ln s)`$ for an absolute $`C_0`$. Use the uniform law over the changed cells, with one eventual choice of samples at each.

Fix one such $g$ before the random choices. In row $i$ it takes value one in $`d_i`$ places. Write $`X_i`$ for the number of these changed and $`N_i=d_i-X_i`$ for the number unaltered. The $`X_i`$ are independent binomials of parameters $`d_i,p`$. Column statements below use the same argument and a union bound.

### When the density parameter is small

Assume $`1\le\tau\le\ln s`$. Set $`\theta=100p\sqrt{\tau}`$, which is less than one half. On exceptional rows with $`X_i\gt\theta d_i`$, charge every changed hit of $g$. Let $`Z_i`$ be that charge, zero on the other rows. Then
```math
\mathbb E e^{a Z_i}
\le 1+\sum_{\substack{t\ge1\\ t\gt\theta d_i}}
       (e p e^a d_i/t)^t
\le 2.
```
Indeed $`e p e^a/\theta\le e\,3^{1/4}/100`$. Thus the chance that $`\sum_i Z_i\ge P_*/(100s)`$ is at most
```math
\exp\big(m\ln 2-aP_*/(100s)\big).
```
Here $`m\le 2Ks\ln s`$, while $`aP_*/(100s)\ge K^2s\ln s/(4\cdot10^6)`$. Fix $K$ sufficiently large to union bound over all signals and both orientations. This gives a table with few exceptional hits simultaneously.

For each changed cell independently add $`b=\lceil10^6s\tau\rceil`$ uniform draws with replacement from the unaltered cells of its row, and as many from its column. The necessary cells exist by the bit condition. Repeated draws are allowed and can be collapsed. On ordinary rows the expected count of marked hits missed by this row sample is at most
```math
\sum_{i:\ X_i\le\theta d_i} X_i e^{-b N_i/m}
\le \sum_i \theta d_i e^{-b(1-\theta)d_i/m}
\le \theta m^2/b
\le \frac{P_*}{10^4s\sqrt\tau}.
```
Use $`\max_{u\ge0}u e^{-u}=1/e`$ in the third step. Conditional on the table, for fixed $g$ the indicators here are independent across marked cells. The chance of $`P_*/(100s)`$ or more ordinary misses is at most $`(e/(100\sqrt\tau))^{P_*/(100s)}`$. The negative logarithm is at least a constant times $`\ell P_*/s`$. Increasing $K$ initially gives simultaneous success for all signals and both orientations. The deterministic bit representatives can only reduce misses.

### When the density parameter is large

If $`\tau\gt\ln s`$, take all the unaltered cells in each of the two directions. This costs at most $`2m=O(s\tau)`$. A row miss requires all $`d_i`$ cells to be changed. Its total charge $`Z_i=d_i1_{\{X_i=d_i\}}`$ satisfies
```math
\mathbb E e^{aZ_i}\le 1+p e^a
```
by treating $`d_i=0`$ separately and using $`(p e^a)^{d_i}\le p e^a`$ otherwise. The chance of row charge at least $`P_*/(100s)`$ is at most
```math
\exp\big(m p e^a-aP_*/(100s)\big).
```
The ratio of the positive exponent term to the subtracted term is $`100s e^a/(a m)=o(1)`$ uniformly here. The same choice of a sufficiently large $K$ works.

In either case total misses are below $`4P_*/(100s)`$ on at least $`P_*/2`$ positive cells. Thus every designated AND has active loss probability less than $`1/s`$. This is a certificate against arbitrary circuits, including circuits using internal negations after the constant-factor conversion to two rails. Completeness of the certificate as a lower bound uses the [topological gate induction](how-many-distributions-are-needed-to-count-boolean-gates.md#the-counting-rule-and-the-gap-in-the-earlier-objection).

## A quantitative limit of the counting rule

Take $`\tau=1`$. The table size is $`\Theta(L)`$. For **any** changes on $U$ to the cheap $B$, suppose an active law works at a budget $`S\ge s`$. Condition once as in the [one-sided test reduction](charging-only-true-gates-on-sat-permissions.md#extracting-one-positive-law-from-arbitrary-witnesses). The circuit $B$ vanishes on all remaining negatives and uses $`o(s)`$ gates. Thus the conditioned positive law gives at most $`2048/S`$ mass off $E$. Restrict to $E$. A test vanishing just on the unaltered table cells can be conjoined with recognition of $U$ for $`O(n)`$ gates. On $E$ it therefore has hit rate at most $`4096/S`$ for every size up to $`S/3`$.

Apply the [necessary row bounds](how-many-rows-support-an-active-gate-count.md#a-counting-lemma-with-some-private-negatives) with these constant changes. The proof there uses just the one-sided condition, and allowances of any fixed multiple of $`1/S`$ and any fixed positive fraction of $S$ gates only change constants. The negative count must be $`\Omega(S^2\ln S)`$, so $`S=O(s)`$. Since the available table has $`O(s^2\ln s)`$ entries, the positive count must also be $`\Omega(s^2\ln s)`$. This proves the necessary number of actual changes and bounds the largest budget this rule can ever certify here.

In contrast, typical $`B_E`$ requires $`\Omega(s^2)`$ gates. At $`\tau=1`$ the marking probability is a fixed constant in $`(0,1/2)`$. A specified truth table has probability at most $`(1-p)^{m^2}`$, exponentially small in $`s^2\ln s`$. Count all circuits with at most $`c_1s^2`$ binary gates, choosing $`c_1`$ sufficiently small. With probability tending to one, none agrees on $U$. The matching upper bound uses recognition of $U$, the cheap $B$, and one hardwired bit per address evaluated by the [table construction](how-many-rows-support-an-active-gate-count.md#the-verifier-also-costs-positive-support) in $`O(m^2/\log m)=O(s^2)`$ gates. Hence even with optimal supports and arbitrary exact witnesses, a fixed active count can lose a square in the certified gate budget.

This does not change the polynomial quantifiers for SIZE. The difference is where a successful law may place its mass. Here it uses only rows with the wrong SAT answer. Requiring a verified satisfying assignment at every marked cell precludes the whole construction, as does requiring the two-query consistency above. In the other direction an under-approximation of SAT that is monotone and correct on every minimal positive is already SAT, by upward closure. In particular the [tested seed-zero procedure](charging-only-true-gates-on-sat-permissions.md#what-a-successful-law-must-hide-from-elimination) gets those positives, although it need not extend correctly upward.

## Scope of the checks

[The permission replay](../experiments/changing_only_maximal_negative_sat_permissions.py) uses the public signed-clause indices and an independent inverse. With $14$ pigeons, three permutations drawn from seed $883$ give $38$ edges. Minimum unique-neighbor counts through five pigeons are $`1,2,2,2,2`$. This small graph checks the construction only. It does not certify the asymptotic degree. A minimal subformula with one unit, $39$ binary clauses and $11$ ternary clauses pads to $93$ rows. The full words use $98$ names and $1216768$ bits. All $65536$ switch settings have distinct required-row sets and pass the detector. The script also serializes $24$ full words. On three of them Z3 confirms unsatisfiability, all $279$ individual releases and the positive branch check after each release.

For a finite test use independent fair labels in place of the asymptotic density. Sample $64$ unaltered cells on each axis without replacement for each changed cell. The script checks that these lists already have the required one-bit matches. For any set of five address positions, count the marked words with a missing axis match to their entire five-position restriction. A gate in a four-binary-gate circuit sees at most five distinct physical input positions in its cone. This follows by counting the incoming edges of its connected cone, including shared children. Every physical position is constant or a signed copy of one address position. Thus the maximum over the $4368$ restrictions bounds losses **uniformly** over those circuits, regardless of the function they compute. The count bounds the losses of each AND from above. It need not be attained at any AND.

| Seed | Marked words | Distinct negatives used | Positive-negative incidences | Largest five-position miss |
| --- | ---: | ---: | ---: | ---: |
| 37 | 32823 | 32713 | 4201344 | 4460 |
| 38 | 32766 | 32770 | 4194048 | 4389 |

Both miss fractions are below $`1/4`$. The finite budget is deliberately small. The proof for growing budgets uses concentration over actual circuit descriptions.

[MaximalPermissionChanges.lean](../lean/MaximalPermissionChanges.lean) checks upward closure, the exact locus of changes, two-query recovery, literal exactness under the one-axis hypothesis, and containment of active losses in the two missed-sample events. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` checked these declarations after [CompactFusionMasks.lean](../lean/CompactFusionMasks.lean). Printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The random-table argument, embedding and transfer from the published degree theorem are handwritten.

The general lower bound by counting possible tables is elementary. The specific tests here are simultaneous shared and private support at one fixed law, maximality on the original permission cube, and pricing the consequence of changing the labels. The [anti-checker comparisons](how-many-rows-support-an-active-gate-count.md#checks-and-remaining-burden) apply. The expander transfer uses [Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) directly. None of this puts a lower bound on a circuit deciding the genuine answers. The unrestricted SAT law and priority beyond those comparisons remain open.
