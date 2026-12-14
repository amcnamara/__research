# Which Hall names must survive the extra switch?

The finite test in the [one-switch result](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md) survives an independent test with no top report, height, or designated winning block fixed. On its specific residual face, even retaining the correct block at every equal-height switch deletion is insufficient to refute the proposed cap. Which individual names are compared matters.

For two ordered four-by-four permission blocks and one independent final cell, the upper bound is **19 positive runs**. The exact **five shared NOTs** follow already from the eighteen-run lower bound with the final cell absent and from the circuit below. The extra run in the lower bound depends on a two-double lemma. In particular, the claimed global embedding in revisions `589f0051` and `4ea6ff55` cannot supply that lemma as written. The four-by-four mask `0800` has one edge and cannot support a five-set. A singleton permission considered as its own block would already be positive. I leave the needed rooted lemma as an explicit hypothesis here. The classification below is unconditional for the finite system itself. A passing weakened table asserts no extension to a complete selector.

## Start from the actual ten names

There are nine vertices per shore, cliques on the shores, and block sizes $4,4,1$. Take cross permissions present below the diagonal, absent above it, arbitrary on the diagonal. On every input admitting a ten-clique, report its ten vertices. Allow arbitrary values on negative inputs. For a descending chain of positive inputs count maximal constant runs of that report. Let $L$ at an input be the largest such count downwards from there. On restriction $L$ cannot rise, and any change of report must strictly lower it.

A report can exceed the local quota. Nevertheless, the earliest row block used must equal the latest column block used. An earlier row would forbid a required cross edge. A later one allows at most nine vertices altogether. If the common block has side $k$, at most $9-k$ names lie outside, so extract the first $k+1$ in that block in public order. This fixed map preserves equality. One can also reconstruct a ten-clique by adding the earlier columns and later rows. A single local word may have different overfull origins, which poses no problem for this necessary condition.

The [direct census](../experiments/check_the_last_two_distinct_hall_words_before_the_switch_is_lost.py) checks every one of the 43,758 ten-sets. For each large tag, 56, 140, 80 and 10 reports with 5, 6, 7 and 8 local names respectively occur at the top. Switching on adds exactly one more ten-set, `3ff00` in hexadecimal with zero-based row bits followed by column bits. On the 2,077 retained mask pairs, the two menus across each switch have 257,204 equal report pairs in total. They also have 33,829,268 unequal pairs using the old reports and 257,204 with the switch report. A switch deletion need only pay if the actual word changes.

## Common face and residual constraints

Assume the aligned double floor $`L(D,E,z)\ge 14+z`$ for $z=0,1$ throughout this deduction. Use the [top argument](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md#what-the-two-top-reports-must-do), the [two-block contradiction](when-all-neighboring-hall-reports-still-fail-to-glue.md) and the [double-root bound](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md). In particular a putative 18-run selector must offer a first local rectangle and then a common second rectangle in the other block on its required punctures. A top singleton would spend a run immediately on deletion, leaving cap 17 on two free blocks. If instead the second common report were the singleton, its deletion leaves cap 16 below every puncture of the first rectangle. Keeping the first report while that rectangle survives and then using the switch-off selector would also give cap 17. These steps do not require a fixed order of subsequent returns.

After restricting to masks missing a position of each rectangle, both layers have cap 16. Use any collinear triple from each rectangle as the normalized punctures at rows $0,1,2$ of column zero. These operations concern the extracted local games. They require no symmetry of the selector. Only the following finite consequences are used.

* A one bit now means a **hole**, at position $4i+j$. Take all missing rectangles meeting the chosen triple and having shapes $1$ by $1$, $1$ by $2$, $1$ by $3$ or $2$ by $2$, including transposes. There are respectively 3 punctures, 15 doubles, 13 triples and 18 squares. Keep all pairs except two squares. For the inherited price $v$, punctures cost seven and all other retained shapes cost six.
* At $(x,y,z)$ with switch $z$ use the floor
```math
v(x)+v(y)+z+[\text{a double or triple occurs}]+[\text{both are doubles}].
```
* Against a fixed square in either block, at least one of the three opposite punctures has level strictly above $13+z$. This is the [connected cheap-puncture exclusion](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#three-connected-cheap-punctures-cannot-coexist), using lower continuations outside the face.
* Keep all level inequalities. Within each layer require equality of the entire extracted report on equal levels. On switching off at equal levels require the same tag and agreement just on a fixed set of local coordinates, using that same set in either block. The singleton can be selected only when enabled. This last comparison is the only relaxation under study.

A chain of immediate comparisons suffices. Its endpoint levels agree only if every intervening level agrees. A cross-layer comparison can first turn off the switch and then move within a layer. This justifies projecting names only on the vertical edges.

## Exactly which comparisons decide this face

Number local rows $0,1,2,3$ and columns $4,5,6,7$. Let $d$ count the watched rows among $0,1,2$, let $c$ indicate watching column $4$, and let $e$ count watched columns among $5,6,7$. The equations above admit **no table** exactly when

```math
(d=3\ \land\ e\ge1)\quad\text{or}\quad(d\ge2\ \land\ c=1\ \land\ e\ge2).
```

Thus 52 of the 256 coordinate subsets expose the contradiction. Four watched names suffice, and the minimum choices are precisely the three designated rows with one outside column. Watching *all* rows alone or all columns alone permits a table.

Here is the finite certificate. The [independent encoding](../experiments/check_which_hall_names_must_survive_the_extra_switch.py) uses order thresholds from the actual floor through 16, a singleton bit, a second-block bit and eight local **omission** bits. No four omissions can all be true. Every six must contain one. These conditions choose precisely three omissions. A selected hole requires one of its endpoints omitted. At the singleton use any one canonical padding. As redundant propagation, if a local restriction has floor $k$ and the current level is at most $k$, the current report already covers all its additional holes. This follows from equal levels. For each retained downward edge $`p\to q`$ and level $k$, a current level at most $k$ forces the child at most $k$. Unless it is at most $k-1$, equate the specified report bits. Searching all 4,154 points costs 49,045 variables. No other height is assigned.

| Watched indices | Clauses | Certified outcome |
|---|---:|---|
| 0125 | 1,391,917 | 324,694 RUP additions, 9,906,966 hints, contradiction |
| 01456 | 1,403,575 | 256,033 RUP additions, 8,689,585 hints, contradiction |
| 234567 | 1,415,233 | Legal table, 46 equal-level vertical changes hidden |
| 123567 | 1,415,233 | Legal table, 36 hidden |
| 01345 | 1,403,575 | Legal table, 44 hidden |
| 01234 | 1,403,575 | Legal table, 37 hidden |

Reordering the three designated rows and, independently, the three outside columns simultaneously in both blocks preserves the restricted problem. Table existence is downward closed in the watched coordinates. The two impossible profiles generate the displayed upper set. Every other profile is covered by one of the four allowed ones, including both possibilities for watching the remaining row. This argument uses permutations of the **whole** test, without pinning a single top report.

For a surviving table the checker reconstructs each full ten-set, checks its 45 required edges directly, and verifies 80,607 ordered comparisons including identities, plus every cheap-puncture exclusion. For example at hole masks $(21760,4112)$ in the first surviving table, both levels are 14. Switching off replaces vertex 4 by 5 in the ten-set $(4,7,8,9,10,11,12,14,15,16)$. The selected block and its six observed coordinates remain unchanged.

The additional full comparison even allows *at most* three omissions, keeping overfull reports. There are 1,322,237 clauses, with SHA-256 `20515e2ce48098fc16b1050e73859951e7cc2e9ef2051e20c5b8ed89b343a132`. The independent positive-hint checker validated 334,559 additions and 10,274,065 hints through the empty clause. No symmetry choice or simultaneous top-layer increase was needed.

## Two legal reports before either deletion

The direct census reinterpreted the candidate circuit's raw gate arrays. A separate longest-path dynamic program recomputed the starting local chain backwards from complete output words. It found a positive chain with 19 runs. The priority of the [two nine-run selectors](checking-positive-only-side-four-hall-witnesses-on-the-whole-permission-lattice.md) before the singleton attains that upper bound. The 4,393 evaluated inputs include both layers of the entire retained face. There are 33 independent inputs, 47,511 entries, and 48,231 entries with the additional opposite outputs. Exactly five gates invert a bit. Four inversions could give at most sixteen constant runs of the equal-cardinality positive word. Indeed on a chain each new inversion can split each existing constant-pattern interval into at most two, and positive gates with that pattern fixed are monotone. Equal-weight comparable words coincide.

For this last check use **present** masks in decimal, put the first at zero and take the following second mask and switch. The menus list every ten-set, in hexadecimal. The two extra isolated vertices of the ordinary printer cannot be used.

| Second | Switch | Legal ten-sets | Circuit |
|---:|---:|---|---|
| 823 | 0 | 7f70 | 7f70 |
| 823 | 1 | 7f70, 3ff00 | 7f70 |
| 311 | 0 | none | 0 |
| 311 | 1 | 3ff00 | 3ff00 |

The [actual printer](../experiments/clique_permissions_on_a_three_occurrence_cover.py) and the [packed completion](../experiments/packed_words_on_fixed_half_clique_permissions.py) agree on every one of the 1,917,210 sites of each candidate. Direct sign checks covered every distinct fixed clause and all four permission tails, 4,920,896 clauses per input. A missing edge $(6,14)$ invalidates `7f70` at one-based clause 4,920,232 only. Turning off edge $(8,17)$ invalidates `3ff00` at 4,920,440 only. Both reports work before either deletion. Thus the last mandatory change for this implementation deletes the former edge while the switch stays enabled. The lower bound needs other inputs to exclude changing one's choice earlier.

Only the ten-set output is priced by the five inversions. The physical completion, the behavior of an arbitrary circuit on negatives, and the effect of several independent switches are separate issues.

## Checks

Run the direct census with assertions on and the subset checker with `--full`. The latter uses CaDiCaL 2.1.2 from Lean 4.19.0 and the [positive-hint verifier](../experiments/check_three_inversions_for_optional_joint_certificates.py). Each proof line must end in an actual propagation conflict. The counts in the table refer to this run. Three exploratory larger supersets reached a short time limit. Their answers follow from the smaller impossible sets by monotonicity.

[Lean 4.19.0](../lean/WatchedHallNames.lean), `--trust=0 -DwarningAsError=true`, checks preservation of a fixed projection at equal levels with no axioms. It also checks the classification from monotonicity and the six profile decisions, and the minimum size, using `propext`, `Classical.choice` and `Quot.sound`. The finite decisions, the simultaneous relabeling and the inherited Hall bounds are premises to these last calculations.
