# One lookahead at a sorted demand link

**Given the marker and ordered site assignment, failed literals suffice to produce the unique signed word or refute the trial.** On the raw [one-completion formula](one-signed-sat-word-per-cover-on-the-original-variables.md) the exact worst-case nesting depth beyond unit propagation is two. Only the header needs the second level. Adding one redundant proper ternary clause drops the worst case to one. To use ordinary unit propagation alone on a growing family of $t$ independent pairs, the number of extra clauses needed lies between $`12t+1`$ and $`219t+2`$.

On each indexed input with at least one site pool give the marker and all 133 signed sites per pool, with an initial segment of $`60\le T\le73`$ positive. Site totals need not satisfy the field equations. There are no link weights, torus colors, earlier header assignments or pad units supplied to the derivation. The receiver knows which ordered clauses form each packet. The problem is to verify and extend supplied site values. It leaves finding those values open.

## Inference convention and header

Depth zero means unit propagation. At depth one, try a literal. A unit contradiction under that literal allows asserting its opposite. Repeat to closure as needed, retaining no information from a nonconflicting trial. Depth two permits depth one inside the trial. These are the operations $`r_1,r_2,r_3`$ of [Gwynne and Kullmann, Definition 4.3](https://arxiv.org/pdf/1204.6529#page=17). We give a schedule, so only a sufficient subset of failed literals needs to be tested. A local conflict on any subset of the supplied clauses is sound.

Write $`a,b,c`$ for wires three, four and five. The first seven clauses exclude the seven nonzero assignments. Under $a=1$ either value of $b$ leads by units to a contradiction on $c$. Thus depth two proves $a=0$. With $a=0$, the guess $b=1$ unit-refutes and $c=0$ follows by units. Alternatively write $s$ for the signed first site in the first pool. Append

```math
 \neg a\ \lor\ b\ \lor\ \neg s.
```

This clause is implied even without site assumptions. Given the promised sites, $s=1$ and testing $a=1$ now forces $b=1$ by units. Depth one establishes all pads. The marker copy, false control and the clause activation pins follow by units, as do the multiplexers on a live or earlier answer.

## Why a packet needs only its two extreme tests

Grant the [one-completion pins](one-signed-sat-word-per-cover-on-the-original-variables.md#a-fixed-choice-at-each-source-of-multiplicity). First fix all packet drivers, temporarily including its output link if present. A pin on a non-tree edge selects a real color. At-most-one clauses exclude every other color. The quinary prefix clauses are ORs in both directions. If all colors but one are excluded, forward propagation over a false initial segment and backward propagation from the final disjunction select the remaining color. At three the direct disjunction suffices. Given the driver, the shift clauses take a known real color to its shifted color. Conversely a known shifted color rules out every inconsistent real value.

Now peel tree leaves. When two incident alphabets are known, each incorrect third color is excluded by an actual ternary row, one for the wrong triple. The one remaining color is forced. This fixes all edge, shift and prefix wires, or gives a unit contradiction. The last vertex agrees exactly for the correct packet total, since adding the vertex equations cancels all internal edges. This argument uses the [printed shift and forbidden-triple gates](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py) and the [original component and link equations](how-many-signed-words-lift-one-demand-cover.md#original-factors).

Process packets in row order. Every incoming link has already been fixed. A nonterminal packet has a single correct outgoing weight among $`0,\ldots,q-1`$. Its order implications and fixed last zero leave an interval of possible weights $`[l,h]`$ after any unit consequences, with a forced prefix of ones and suffix of zeros. Index the link from zero. If $`l\lt h`$, assuming bit $l$ is zero forces the whole weight $l$ by units. Assuming bit $`h-1`$ is one forces weight $h$. At least one test must unit-refute, because distinct weights in this range have different residues. Its failed literal removes that endpoint. After a nonconflicting low test, use only high tests. Their subsequent conflicts justify every deduction separately. This needs at most $`q-1`$ failures and one nonconflicting test per cut. The argument still works if ordinary propagation fixes extra bits first, since it cannot remove the packet's local solution.

A terminal packet needs no temporary assignment. A wrong field total yields a unit contradiction there. Otherwise all packets are filled. The forced token leaves fix all prefixes and competitors in each token's OR and disjointness chain, by forward ORs above the hit, backward exclusions below it and the final disjunction. The prescribed ordered sites make every selected destination legal. These local derivations concatenate and cover every original variable. Verify every input clause on the returned word.

The [implementation](../experiments/failed_literals_for_selected_demand_sites.py) rolls back only names of the tested block. The header costs a constant number of propagation sweeps on the public layouts. Every packet and bank has bounded size, and each link undergoes at most five trials. A unit queue, or scans over the fixed local tables, gives linear work in the indexed print on a machine with word-size indices. Emitting the verification and charging the bits of indices adds only polynomial cost. There is no search for a satisfying trial hidden in this clock.

## A strict failure before reading any computed value

Use two pools with a single row at each prime, comparing their digits by coefficients $`(1,-1)`$ at zero right hand side. The smaller [numbered test](../experiments/check_failed_literals_for_selected_demand_sites.py) has 90,387 variables and 1,340,052 proper clauses. At marker one give first digit one and second digit one, two, four or six. These cover a true input, disagreement at both primes, disagreement only at five and disagreement only at three. Each digit $d$ means $`T=59+d`$.

With only these 267 assumptions the unsatisfied residual contains 18,089 binary and 1,303,850 ternary clauses, no units. Only variable three occurs in more than one binary, always positively, with 15,961 occurrences. For each ordered binary $`(x\lor y)`$ with $x$ other than positive three, no remaining ternary contains both $x$ and $`\neg y`$. The test checks this directly in both orders.

A single assumption other than negative three can thus trigger at most one new assignment. If it falsifies $x$, it forces $y$. Any further binary sharing the latter must contain positive three and is satisfied. No ternary can become unit. Negative three was checked separately and leaves 58,318 unknowns without a conflict. There is no first failed literal, on either the good or the bad inputs. Even externally fixing all three pads leaves 2,312 unknowns under ordinary propagation. With the extra redundant clause alone there are still 90,120 unknowns at depth zero. This proves the two exact worst-case depth statements.

## Ordinary propagation costs linearly many additions

Take $t$ copies of this pair in a single print, in order within each prime, with disjoint site pools and the common header. Extra clauses must preserve the projected outcomes and allow ordinary unit propagation from the original site and marker assumptions. For the lower bound fix digit three in all pools and marker zero. There is just one old completion.

A stopping set here is a nonempty set of unprovided wires with this property at the surviving word. Even after revealing every outside value, no old clause can force a member. One can check it by inspecting only clauses with a unique true literal. If that literal is in the set, there must be at least one more name in the set. Indeed the clause would otherwise force that literal on the outside restriction. With several true literals either an outside one satisfies the clause or several unknowns remain.

Here are reproducible disjoint stopping sets. The three pads are one set. For each adjacent packet pair sharing a link, start from the complete word. Erase the private names of the two packets and the two link bits beginning at the zero-based position

```math
 \min(\max(0,h-1),q-3),
```

where $h$ is the actual link weight. Propagate on just the two packets with their selector clauses. Take the remaining unknowns. The [checker](../experiments/check_failed_literals_for_selected_demand_sites.py) then checks disjointness, the original assumptions and the unique-true-literal condition on the **entire** input, independently of this recipe. The twelve sets in one pair have sizes

| Prime | First cut | Remaining five cuts, each |
| --- | ---: | ---: |
| 3 | 32 | 47 |
| 5 | 82 | 218 |

The twelve sizes sum to 1,439. The two-copy test finds 25 sets including the pads. For arbitrary $t$, the repeated signed visits read identical ordered bits at these totals. Every private module, forest order, internal link and adjacent-packet cut is a renamed copy. The only additional outside occurrences of the links are the vacuous padding clauses with negative wire three and positive wire four. They have both pads together, and a true outside literal for each packet set. The marker and other controls only supply fixed inputs to the copies. Bank and site clauses use no packet-private names. Thus the certificates repeat under any of the site sign and permutation choices. No supplied bit belongs to any set.

Consider the first wire learned in each set. An old clause cannot force it even with more outside information. Any addition deriving that wire is now satisfied forever, so two disjoint sets need distinct additions. At least $`12t+1`$ new clauses are required even allowing mixed clauses or fresh initially unassigned auxiliaries. This bound concerns only derivations of the actual word by unit propagation.

For an upper bound on these pair inputs append two ternaries forcing the first two pads to zero under the supplied sites. In each of the two clauses the other disjuncts are the negative of site 60 and the positive of site 74 in the first signed pool, counted from one. For each pair and each of the fourteen possible left totals $T$, the guard is the positive value of site $T$ and the negative value of site $`T+1`$ on the left. Exactly one guard is true. Every solution has the same right total, since two allowed digits agreeing modulo both primes coincide. Precompute the outgoing weights on this equal pair only. At weight $h$, use one implication to the last one when $`h\gt0`$ and one to the first zero when $`h\lt q-1`$. Each is a proper ternary on the two guard names and one link bit. Those implications force the full link by order. They preserve all valid words. If the two totals are unequal, the resulting link and site values cannot satisfy all packet totals. Unit peeling detects the failure.

For exact costs, take the initial $q$ header signals followed by the ordered 133 sites, one, zero, and the complement of this 135-bit visit. At each of the six forty-signal cuts, negate the prefix weight modulo $q$. Summing the required implications over all left totals gives 101 at three and 118 at five per pair. The script checks both against the actual separate additions. Thus $`219t+2`$ proper clauses suffice without fresh variables. These upper and lower bounds are for the repeated pairs. The depth-two construction applies to the entire indexed selector family.

## Replays

```sh
python3 -B experiments/check_failed_literals_for_selected_demand_sites.py
lean --trust=0 -DwarningAsError=true lean/SortedDemandLink.lean
```

All fourteen equal digits with both marker choices passed using the single extra clause. There were 672 failed link trials and 132 nonconflicting probes across these 28 runs. With the original header, wrong second digits four and six first failed at zero-based packets 13 and six respectively. The no-link controls separately rejected an incorrect total at either prime.

On the 50-pool tests the two actual histories produced the same 3,062,660 bits as the independent old unranking computation, with 1,352 forced link assignments apiece. The single-sign input at mask 251 used depth two on 40,702,154 clauses. The four-sign input at mask 223 after two earlier answers used the redundant clause and depth one on 40,702,205 clauses. Nonconflicting trials numbered 325 and 321.

[Lean](../lean/SortedDemandLink.lean) checks the endpoint arithmetic, strict shrinkage and failure budget, and the distinct-new-reason argument given the stopping and propagation hypotheses. The last implication is axiom-free. At trust zero the arithmetic uses at most propositional extensionality, classical choice and quotient soundness. The packet argument, certificate repetition and clause costs are mathematical with literal checks in Python.
