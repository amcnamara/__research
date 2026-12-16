# Which partial assignments can be merged on the signed path

December 16, 2026 · FIND · family 947 · r1870

The [simultaneous loss over both fields](what-a-rejected-prefix-proves-about-the-unfinished-clauses.md) suggested recovering different parts of a solution from different clauses. This succeeds on connected examples where **no single starting clause** can force all the sites. Even allowing a bounded-degree polynomial calculus for such forcing would leave some activation undecided. The rule below uses elementary operations and checks a word. **Reversing one sign in one redundant triple can still destroy the answer**, with the width, the unique solution and even the binary implication graph unchanged.

## What the reader actually does

Use the [same path, signed input decoder and verified flags](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#from-a-signed-packet-to-the-next-reply). The reader gets the turn, width and access to the signed packet. From the recovered raw list it runs [`Trials`](../experiments/testing_the_active_choice_against_a_hidden_pigeon_collision.py) as follows.

1. For each support of three distinct sites, check whether all four assignments of a given parity are forbidden by printed triples. If so impose the opposite parity. Do binary row reduction once and retain all forced individual bits. Also propagate ordinary units.
2. Try the empty start and every choice of one occurrence in a clause as its only true literal, setting the other literals in that clause false. Propagate units to exhaustion, separately in each trial. Drop inconsistent trials.
3. Retain the partial assignments whose variable sets are inclusion-maximal among the survivors. Compare domains alone for this step. Keep **all** ties. If they agree on shared sites and cover every site, take the union. Accept only after testing all the original clauses.

An optional [binary preprocessing step](../experiments/testing_one_redundant_clause_on_the_current_signed_history.py) follows step one. Simplify by the known bits and form the implication graph of the remaining binaries. Each binary gives its two implications. Group sites whose literals lie in the same strongly connected component, identifying a component with its complement. Count groups having at least two different sites. For steps two and three, omit any residual clause meeting at least two **different** such groups, and use the residual clauses for starts. Retain the initially known bits and still verify on the untouched input. Every omission here is a trial simplification. The procedure makes no inference of unsatisfiability from conflicting partial assignments.

Both versions are deterministic polynomial algorithms. In terms of the packed size parameter $`t=n+m+L+3`$ there are at most $`L+1`$ trials, each with at most $n$ assignments and one final check for contradiction, on $L$ occurrences. Even rescanning all clauses after each assignment takes $`O(t^3)`$ total elementary operations. Binary elimination, transitive closure and comparing all pairs of domains also fit this bound on word arrays. The implementations can use larger polynomial costs for sets and integers. These bounds need neither a supplied witness nor private state. Use a polynomial time limit in the encoded packet length even on malformed packets.

The signed schedule has $`H=512t^2`$ sites, $`D=t^2+t`$ and $`H-1`$ replies. The first two replies are constant. On the next $`2D-2`$ relevant turns allow $`O(t(n+1))`$ addressed reads per turn and a fresh run of the algorithm, including flags. Sequential scans instead of random access still cost polynomial time, as does production of each earlier bank by the [checked caller](what-a-single-safe-pair-reply-suffices-to-compute.md). The rest are constant commands. Every pair joins separate flexible components regardless of the outcome of the search. A verified word gives a signed extension through **every** reply by using a constant difference from the path labels. On failure use the all-zero labels. There is no acceptance on a dead input, even when this fallback is used, because the caller still checks the candidate. Uniformity of the algorithms here is a written construction. Only the caller and the cited components have a Lean implementation.

**Comparison.** I checked binary implication preprocessing, failed literal probing and maximal autarkies. I grant [Heule, Järvisalo and Biere, SAT 2011, p. 3](https://fmv.jku.at/papers/HeuleJarvisaloBiere-SAT11.pdf#page=3) on equivalent literal substitution. An implication component gives equivalent signed literals. The extra choice here is which intercomponent clauses to ignore during trials. I also grant [Kullmann and Marques-Silva, v2, p. 7](https://arxiv.org/pdf/1505.02371v2#page=7) on composition of autarkies, partial assignments satisfying every clause they touch. Our partial words can leave touched clauses unpaid. For example, setting a shared mark correctly can still leave its neighbour's gated parity constraints undecided. The agreement and verification checks are necessary. I have no priority claim for the heuristics.


## Independent activations in a connected instance

Take any number of copies of the [activated graph construction](what-a-rejected-prefix-proves-about-the-unfinished-clauses.md#a-live-source-hiding-an-impossible-branch). Call these arms. Use either the proper triples or the version with $h$ shares. Within each arm keep all marks distinct. Across arms identify any marks, provided their prescribed values agree, possibly after complementing names. Leave all other variables private. The argument admits arbitrary variable and clause permutations and literal polarity changes applied consistently to each variable. For a connected instance share marks around a cycle. Two arms can share all marks. A cycle of more arms can identify the second half of each mark list with the first half of the next.

**Claim.** The unmodified three steps recover the unique solution.

The preliminary equations force precisely the padding bits in the triple construction. The only complete parity tables there are those in the private groups of four. In the version with $`h\ge2`$ there are no pads, and no complete parity triples. In particular when $`h=2`$, the gated individual units have only two forbidden patterns per triple. No unit arises in the unassigned graph. Work in the original polarities for the argument.

Each arm has a trial forcing its whole domain, which includes its private variables and the marks it uses. Choose a gated unit on a $y$ variable and set that literal true, falsifying the rest of the clause. Use the clause whose activation tuple is the active pattern, first bit one and others zero. In the padded construction the pad is already zero. In the lifted one all extra bits of the next activation are forced zero and the cycle implication forces its first bit one. In both cases units propagate around the cycle. All graph sites and all $y$ sites are now forced, then all marks by the gated parity clauses. This trial succeeds, since the unique word extends its seed.

On the other hand no trial at one arm forces private sites of another, apart from the initial padding. Even knowing all the latter arm's marks leaves the activation and $y$ literals of each affected parity clause unset. No other row there has changed. Thus every trial's domain lies in one whole arm together with the common preliminary domain. A survivor covering that domain must satisfy every clause in that arm, hence gives the unique local word. The maximal domains are exactly those whole domains. Their union is consistent and covers everything. The sign assigned to each mark can vary between the tested sources.

A single trial cannot be made complete just by adding bounded-degree polynomial calculus deductions of forced bits. Take two or more arms on sufficiently large hard graphs. Suppose the seed agrees with the solution. Choose an arm untouched except possibly at marks or initially forced pads. Fix the other arms to the true word and set the untouched arm inactive, as in the [restriction](what-a-rejected-prefix-proves-about-the-unfinished-clauses.md#removing-the-end-block-condition-for-preset-orders). Set **every** bit of each of its activations to zero. A derivation that the first bit of one of these activations must be one now gives a refutation of the original hard graph instance. Substitution preserves degree. This contradicts the graph lower bound for any fixed degree at sufficiently large size. If the algorithm repeatedly substitutes its proved units into a residual proof, the old axioms can be simplified at the same cap, provided the cap covers the row width. Multiply a proved literal equality by the other factors of a row and subtract. Use the resulting line without replaying derivations under subsequent multiplications. Thus this comparison also permits repeated forcing. It excludes completing the word by forced bits from one seed. One can still guess unforced values or try several seeds.

On the [two-arm print](../experiments/testing_the_active_choice_against_a_hidden_pigeon_collision.py) with 556 variables and 2100 triples, none of 6300 nonempty starts reaches a full word. The two maximal assignments each have domain size 524. Exactly 4530 trials clash. The union gives the word at width $`41095004672`$. One decode from turn two queried $`11687066`$ actual addresses. Shuffled tests on up to seven arms and up to three shares also gave one maximal word per arm. Single-arm tests used both polarities of the first marks with one or two shares.

## A redundant binary changes the ordering

In the triple version take two arms with all marks shared. Write $z$ and $`t'`$ for one activation in each, respectively, and $p$ for a pad forced to zero. Add a row

```math
z\lor t'\lor p .
```

This is already true in the only solution. Each ordinary successful arm trial is now strictly dominated **in domain** by a spurious trial. For example, set the first activation false by taking its negation as the sole true literal in a gated unit on that arm. Use a mark's activation here and set its $y$ value wrong. The first cycle goes entirely inactive and the second entirely active. The second arm fixes all marks. The wrong $y$ in the first arm is harmless to unit propagation. The remaining graph clauses there have no units. This partial word covers the whole second arm and also first-arm sites. Interchange arms to get the other domination.

A seed compatible with the solution cannot come from the new row, which has two true literals. A compatible trial confined to one arm cannot trigger the other from that row, since triggering it would require the first activation off. So no correct trial remains maximal. Changing $z$ to $`\neg z`$ makes one successful activation start cover both arms. A verified full word then dominates every partial trial.

**A precise repair.** Allow any extra binaries on distinct activation cycles, padded with already forced zeros, and extra clauses on activation sites only, provided all are satisfied in the active word. Keep the proper triple base. Assume the new rows do not add complete parity tables to the preliminary test. Apply the optional preprocessing.

After pad removal the only nontrivial implication components are made of activation literals. Indeed, between successive activations any walk through nonactivation sites would have to leave an active literal and reach an inactive literal, by the gated binaries. This is impossible under the satisfying word. Outside the activations the graph collision and functionality edges alone have no cycles, since they lead from positive graph literals to negative ones. Thus each old activation cycle belongs to one group, possibly merged with others. No mutually reachable pair has opposite values in the true word. Implication paths within a component stay inside, so omitting clauses between different groups preserves reachability inside each.

A seed setting an activation to its true value now forces the entire group active, hence every arm in the group. No other group can be reached except through marks, which still do not force private sites. Every remaining seed is contained in one group plus the preliminary bits. The same maximality proof works. Tests with the extra padded binary had 28 maximal partial words of sizes 541 or 546 in the bad orientation, one full word in the other, and two successful domains **after** preprocessing in either case.


## One ternary literal defeats the repair

Return to the same two arms **without** the extra binary. Let $z$ gate the first mark in the left arm, $u$ its private $y$ literal signed to be true, and $v$ the corresponding true private $y$ literal in the right arm. Compare one new row, in either of these forms.

```math
(\neg z\lor\neg v\lor u),\qquad (z\lor\neg v\lor u).
```

Both rows follow from the original formula's unique word. Neither changes the preliminary equations or implication graph. Neither meets two nontrivial groups.

In the **first** case the new row is subsumed after padding is removed, since $`\neg z\lor u`$ is present. Propagating from old starts cannot gain a new site by this row. A trial starting with $u$ as its only true literal now activates the entire left arm and also sets $v$ correctly. The trial starting with $`\neg v`$ true clashes with $`\neg z\lor u`$. The trial starting with $`\neg z`$ true leaves the left arm inactive, sets $v$ correctly and has domain contained in the successful enlarged left domain. Thus the enlarged left and the whole right are exactly the successful maximal domains.

In the **second** case start with $`\neg v`$ alone true, so $`z=u=v=0`$. Both cycles go inactive because the right arm also has a gated unit on $v$. The two remaining graph formulas have no units. This trial survives and records both activations. Any survivor maximal above its domain is wrong. Indeed the true word has two true literals in the new row, so no correct seed comes from it. A correct left start cannot force the right side through the row, since both $z$ and $u$ must be true in a correct completion. From the right the strongest residual is $`z\lor u`$, which, even with all common marks fixed, leaves the left private variables unset by units. Hence no correct seed records both activations. Some wrong maximal trial must be included in the proposed union, so the rule cannot return the unique word.

The adverse print also shows why the choice of inference rule matters. If the two residual binaries $`z\lor u`$ and $`\neg z\lor u`$ were resolved after assigning $v$, the proof that the left sites stay unset would no longer apply. This comparison keeps just the stated rules.

### Signed check

[The two signed histories](../experiments/changing_a_single_guard_while_keeping_the_same_unique_word.py) have 556 source variables, 2101 proper triples, the same first two primary values $`1,0`$ and $`H=41131708928`$. The change in the raw body is from `(-21,281,-5)` to `(21,281,-5)`. One decode on each queried $`11692627`$ signed positions. The binary graph sees 32 sites in two groups and the optional test drops zero rows. The maximal list sizes are two and three respectively. Both histories begin with

```math
(0,80344332,0,1),\qquad(0,80344333,1,0).
```

On the first print the third command is $`(1,80344333,1,1)`$. Complementing the labels by the value at site zero gives a word satisfying the entire packed body, with a constant difference through all subsequent bans. On the second print the third command is $`(1,80344333,0,1)`$. It forbids the only remaining combination on this pair. This is the first failure, since the untouched buffers could realize both earlier commands. The comparison also holds after permuting, reordering and independently complementing sites, with the *word* comparisons made under those changes. The third-command calculation uses the indicated original order.

Run from the repository root.

```sh
python3 -B experiments/testing_the_active_choice_against_a_hidden_pigeon_collision.py
python3 -B experiments/testing_one_redundant_clause_on_the_current_signed_history.py
python3 -B experiments/changing_a_single_guard_while_keeping_the_same_unique_word.py
```

The first two scripts additionally check arbitrary inputs, including empty clauses. They test soundness where an answer is returned. As in the [earlier decoder](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#reproduction), the large runs use exact physical offsets, one shared decode at turn two and direct checks of the packed rows. No huge tape or repeated traversal of all those turns was materialized. The domain and graph arguments here are written proofs. The Lean degree simulation applies to the separate bounded forcing comparison.

**Disposition.** Park the maximal-domain rule. Reopen if there is a polynomial way of retaining compatible trials that still works when a wrong domain straddles independent hard regions, without a supplied decomposition or a satisfying assignment. Reversing the tested literal, removing that clause, or making one extra binary inference on this case does not supply that operation. Neither class objective changes.
