# Branching on a binary component in a measured prism

December 13 UTC · Family 947 · [Receiver](../experiments/branching_on_few_assignments_of_a_binary_prism_component.py) · [Growth and baselines](../experiments/check_few_assignments_of_a_binary_prism_component.py) · [Correct pins](../experiments/check_correct_pins_before_single_variable_prism_search.py) · [Numbered names](../experiments/named_pair_checks_for_binary_components_of_prism_guards.py) · [Lean](../lean/ProtectedPrismBanks.lean)

**Result.** The receiver can branch jointly on many variables of a signed guard when their binary constraints admit few assignments. It acquires the variables, the settings and a polynomial-delay extension test. The resulting two-name draw is exact in expected polynomial time. There is a growing connected example where one sign determines whether any marked word exists. Every individual branch fails the [previous budget](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md), even with unit propagation. The positive inputs retain this obstruction after a logarithmic number of correct advance pins.

## The test and what is sampled

Use the numbered guard and disjoint comparisons of the previous result, including the two possible marker signs. Grant its signed parse, q-Horn charts, the supplied component-tree calculation, the [single-name construction](../experiments/paying_for_unbalanced_branches_of_a_signed_prism_guard.py) and the [treatment of names that disappear](when-a-pinned-primary-disappears-from-the-guard.md). Try the earlier constructor first. Restart the following search on the parsed CNF only on a branch refusal. All variables here are **primary** names, with any padding retained.

Let $e$ be the sum over clauses of the excess of their lengths over two, counting zero for short clauses, and write $P(e)=e(2e-1)$. An empty clause closes a false case. Separate incidence components. On each component try the single-name search once more and keep successes. On a refusal, let $L$ be its literal volume.

1. Take all unit and binary rows in this component and form their own incidence components. Try each in decreasing row count, breaking ties lexicographically. A candidate consists of the actual names on those short rows.
2. Enumerate the candidate's satisfying assignments by binary prefix search and 2-SAT extension. Charge each full assignment, even when different assignments give equal residuals. Abandon after the first $L+1$ assignments. An inconsistent candidate certifies the component false.
3. For each setting restrict the entire component and separate it again. Closed false cases have no children. Require the sum of $P$ over **all** children of **all** settings to be strictly below $P(e)$. Stop early if the sum reaches that bound. Otherwise require the earlier single-name forest constructor to succeed below every surviving setting. A failed candidate permits trying the next. There is only one new joint branch per original component along any path.

Each 2-SAT prefix traversal takes polynomial work to find the next setting or declare exhaustion. There are at most $L$ candidates per component, with at most $L+1$ settings examined on each. Constructing, restricting and pricing the temporary residuals therefore costs polynomial work including on failed searches. The accepted joint branches charge at most $P(E)$ internal decisions including all their single-name descendants, for total initial excess $E$. For a candidate that passes the price test but fails during construction the same bound applies to the attempted descendants by the [partial-forest bound](../lean/UnbalancedGuardBudget.lean). The setting cap controls even the binary-only residuals. Each setting introduces at most $L$ literals before ordinary branching. No multiplication of setting counts from different original components is needed for one extension query.

Given arbitrary pins, skip incompatible settings. Pass both external pins and the entire chosen setting into the child test. Require a feasible setting independently in every original component, restore only its own coordinates, retain external pins and fill any remaining unspecified entries. Thus an accepted test returns a true extension or proves that none exists. Enumeration by prefixes of the **whole input list** has polynomial delay and retains all multiplicities.

Apply [first replacement with the exact thermal correction](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count). The two parity sectors have floor weights proportional to $(1,W)$ where $W$ is the number of marked words. The probability of passing the first $j$ alternatives without replacement is $1/(j+1)$. Expected visits are at most $`1+\log(1+W)`$, with a possible exhaustion check. The off-floor proposal requires a fresh floor zero, contributing precisely $1/(1+W)$ before the excess-energy acceptance. This yields the normalized two-name law at the original registered positive temperature. Under the inherited short-coin tail check there is also a fixed-time draw within strict joint total variation $1/4$. Neither result requires the numeric count or a uniform full-word sampler.

## Two banks on the same signed rows

Take $`k\ge2`$. Use two banks of $k$ switches each, denoted $`s_i,t_i`$ starting at zero, and one further switch $z$. Print negative binary exclusions on every pair within a bank, on $`(s_0,t_0)`$ and on $`(s_0,z)`$. This is one connected binary component with $2k+1$ names. At $z=0$ it has $(k+1)^2-1$ settings and at $z=1$ it has $k(k+1)$. Let $m=3k+2$. Use $m$ disjoint [tripartite cells](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale), each with 27 ternary clauses on groups $A,B,C$ of three names each. Recall that all 42 cell words have a constant zero group and a constant one group.

Every switch has three ternary contacts with every cell. The ordinary contact of switch $s$ chooses one cell bit $x$ and two fresh private bits $u,v$. Its three clauses are
```math
 (s,-x,u),\qquad(s,-u,v),\qquad(s,-v,x).
```
A minus sign denotes negation. At zero these two private bits copy $x$, at one they are free. For switch ordinal $i$ and cell ordinal $j$ choose local bit $i(1+3j)+5j$ modulo nine. The multiplier is invertible modulo nine, so in an entirely ordinary cell the contacts use at least three distinct anchors. Replace individual contacts as follows.

* Give each bank switch a different private cell among the first $2k$. In its own cell the switch has three negative rows $`(-s,-X_0,-X_1)`$, one per group $X$. The all-one group forces $s=0$.
* Give $z$ three positive rows $`(z,X_0,X_1)`$ in the penultimate cell. The all-zero group forces $z=1$. In the final cell give $z$ the three negative rows. This is impossible. Reverse just the sign on $`A_0`$ in that last contact for the positive instance.

All clauses are proper with distinct scopes and every name occurs in both polarities. Contracting each cell and its contact interiors gives a complete bipartite minor between the switches and the cells in the primal graph. In particular width is unbounded. The construction and all length measurements are polynomial in $k$.

In the edited cell the all-one group must be $A$. A constant zero group is still required. This leaves one choice with both other groups zero, or either group mixed with five allowed patterns apiece. All other cells keep all 42 words. Precisely $3k$ ordinary contacts of $z$ are active, each freeing two private bits. The marked counts are therefore
```math
 W_+=11\cdot42^{3k+1}4^{3k},\qquad W_-=0.
```
These formulas use knowledge of the example. The receiver never identifies the two banks, the special contacts or the sign edit.

The initial excess is $E=3m(2k+10)$. Each binary setting leaves $m$ separate cells with excess 27 each. The restricted contacts add only binary rows inside cells, or vanish. The previous cell argument permits any single-name tie order on these components. The $2k^2+3k$ settings fit the literal cap, and
```math
 P(E)-(2k^2+3k)mP(27)
 =m(216k^3-558k^2+2541k+3570)>0.
```
The desired joint branch is the sole binary component. The test is unchanged by signed renaming or reordering. The cell calculation works also on the unedited guard where every setting fails somewhere.

## Price of an individual variable

First grant the earlier algorithm unit propagation on either sign, even though its actual price uses literal restriction alone. At a switch, zero leaves all the other switches. One sets at most $k+1$ others to zero, with the worst case at $`s_0`$. The contacts become binary or vanish, without further unit clauses. Every surviving cell and switch remains joined to the others. Hence the two largest child excesses, one per sign, are at least $3m(2k+9)$ and $3m(k+8)$. Their combined price already exceeds $P(E)$.

At a private or cell bit, no units arise. At most $9+2(2k+1)$ triples disappear. In an ordinary contact one of its triples still joins the switch to the cell if a private bit was deleted. If the anchor itself was deleted, the surviving triple still meets the switch. A special contact survives on two pairs or more. The remaining cores stay connected to the switches, since even entirely ordinary cells use multiple anchors. Thus each sign retains more than three quarters of $E$ together, again above the price limit in sum.

### Correct guesses and unit propagation

More strongly take $`k\ge64`$, and grant $t$ arbitrary correct primary guesses with $`20t\le k`$ on a positive input. Follow any satisfying continuation. Charge a private bit to the cell of its contact. Protect the first $3k$ cells except any touched by a guess. Protect the bank switches other than $`s_0,t_0`$, except switches guessed directly or owning a touched private cell. This leaves at least $3k-t$ cells and $2k-2-t$ switches. On a satisfying path the unprotected names may even be set freely to their correct values before any test in the protected part.

Consider the first proposed split on a protected name. Until then, no assignment outside can force a protected cell bit by unit propagation. Each ordinary cell still has all its 42 choices. A private bit there either copies a cell bit or is free. Both values are possible, independently of outside choices compatible with a solution. For a protected switch the following stronger observation prevents propagation to its forced value.

Set one protected switch to one, its impossible value, keeping all other switches at their true values. Outside its untouched private cell this is consistent, since its ordinary contacts have only been relaxed and its binary exclusions are satisfied. In that cell the negative contact becomes three binary rows and all remaining contacts are ternary or binary with no units. There is no connection to the exterior except via switches. In detail, fix the outside fully and leave all names local to that cell unset. This partial assignment has no false clause or residual unit. By induction any unit forced from a subset must agree with it. This shows why the impossible sign still costs a large connected child. To see that cells other than this one are not inadvertently fixed, vary their satisfying choices independently in these partial assignments. To see which other switches stay live, the same argument permits one additional protected switch in the opposite bank to be one, leaving both private cells unset. Neither switch is a cross endpoint. All ordinary contacts of the two changed switches are relaxed. Thus unit propagation can remove one bank on the impossible sign, but no protected switch from the opposite bank. On the true sign either bank remains available except for the tested switch itself.

For a split on a protected cell or private name, either value occurs in a true continuation. Discard that entire cell and its possible owner in the count. Each remaining protected switch can again be tested at its impossible value by leaving its own cell unset. The tested bit is in a different cell. The new contact values only relax clauses there. Moreover, no protected cell except the tested one can have a forced bit, by independent variation. These arguments also preclude a unit contradiction before the proposed split. The intact cores rule out a q-Horn chart. Throughout, the protected subgraph belongs to a single component because every protected switch meets every protected cell.

Consequently two surviving components, one per sign in suitable order, have excesses at least
```math
 a=3(3k-1-t)(2k+6-t),\qquad b=3(3k-1-t)(k+8-t).
```
Here we retain at least $3k-1-t$ cells, count their nine groups of three core rows and at least $2k-3-t$ or $k-1-t$ whole switch contacts per cell. The switch case can discard its own private cell too. Then $`10a\ge9E`$ and $`20b\ge9E`$. These imply $`P(a)+P(b)>P(E)`$, even though the actual parent may have shrunk. A successful full single-name tree would have to make such a first split. This excludes the previous price even after logarithmic correct guesses. For $t=o(k)$ the two retained fractions are at least $1-o(1)$ and $1/2-o(1)$, so any fixed positive power of the excess gives the same refusal for large $k$.

This argument grants unit propagation. It does not bound a solver which independently infers all the forced switches. In particular the forcing contacts are simple given their roles. The affirmative result is discovery of an affordable branch from the actual short rows.

## Other earlier solvers

* In the genuine binary background all singleton patterns of any individual ternary row are feasible. For a contact fix its one switch as needed and the others to zero. The initial [implication-chain cleanup](adaptive-implication-pins.md) does nothing. More generally every path to an exact bijunctive residual on a satisfying branch must touch each of the first $3k$ cells, counting a private bit in its own cell. Otherwise hold the outside fixed and take the three words with exactly one group all one and the other two zero in that cell, copying or freely fixing the private bits. Their majority violates a positive cell row. This survives adding arbitrary valid binary consequences and allowing projections of auxiliary binary formulas. It addresses a full residual description, not decision with unrestricted preprocessing.
* All bank switches are forced and $z$ is forced oppositely. No sign gauge supplies two complementary true primary words. The [two-constant guarantee](the-guarded-prism-when-both-constant-words-satisfy.md) does not apply.
* The [free-half test](../experiments/reaching_a_late_exhaustive_search_on_the_guarded_prism.py) would give an affine subset of at least half the accepting choices, by its determining bits for the opposite branch. Project that subset onto primary words, which determine the other choices uniquely. Each ordinary cell projection has at most 32 words because a nonempty affine projection has power-of-two size and at most 42 possibilities. The last has at most eight. The free private bits can contribute at most their full factor. The proportion is bounded by $`(32/42)^{3k+1}(8/11)<1/2`$.

## Received evidence and boundaries

At width two the [scrambled checks](../experiments/check_few_assignments_of_a_binary_prism_component.py) recovered 145 primary bits, 340 clauses and 55,719 actual service labels on either sign. The older pin test needed 168 against 16. Direct and unit-closed minimum prices were 388,752 and 309,336. The fourteen joint settings cost 160,272 against 225,456. The restored full labelled cover passed all three classes and the named marker on the positive input, with an independent marked count of 10,387,180,198,821,888. The negative instance has no marked cover. Widths three and four began at signed clauses. An overflow trial stopped at setting 32 for cap 31, and 21 distinct settings produced the same empty residual. An independent truth table checked 1,548 binary solutions. At width 64 the [pin replay](../experiments/check_correct_pins_before_single_variable_prism_search.py) used 51,667 primary bits and 80,316 triples. It tested both banks, a cell bit and two private bits on three correct guesses, then after 1,066 correct exposures including all unprotected coordinates. Even the sampled pair of child sizes 74,670 and 39,330 exceeded the parent budget in combination.

For the [compact numbered replay](../experiments/named_pair_checks_for_binary_components_of_prism_guards.py) take two switches with one exclusion and three cells. Keep their two private negative contacts. Replace the third cell's contact with the first switch by three positive rows, changing the first bit in the $B$ pair to negative on the positive instance. Both switches must be zero. This gives $`42^2\cdot11=19{,}404`$ marked choices or none. On all four streams, including both marker signs, the free-half and single-variable readers declined. The previous pin test required 32 against 14. Even after unit propagation a single split costs at least 20,403 against 19,503. The new three arms cost 12,879. The receiver used the canonical predecoded bundle count, 17,486,354 shuffled measured pairs and the two unobserved addresses. It recovered 16,191 labels. The default and an obtained marked word when present were lifted and verified on 166,120,800 free physical names. The repeated native templates were implicit. The short coin retained its positive-temperature guarantee. The rare thermal race was not run. The large example above uses the recovered triples or the CNF, without a large physical acquisition claim.

The [Lean check](../lean/ProtectedPrismBanks.lean) covers `joined`, `unitBound`, `afterPins` and `refuses` in namespace `ProtectedPrismBanks`. It proves the integer price comparison from the component sizes. The structural and propagation arguments remain mathematical proofs with Python tests. Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, prints only `propext`, `Classical.choice` and `Quot.sound` for those declarations.

```sh
python3 -B experiments/check_few_assignments_of_a_binary_prism_component.py
python3 -B experiments/check_correct_pins_before_single_variable_prism_search.py
python3 -B experiments/named_pair_checks_for_binary_components_of_prism_guards.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ProtectedPrismBanks.lean
```

Exponential settings can exceed this acquisition budget even with few distinct effects on external clauses. Preserving their feasibility at every prefix is the next test. Arbitrary guards and the conditional complexity question remain open.
