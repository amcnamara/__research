# Opposite-polarity nominations at the signed Horn region boundary

Selecting one literal per old SAT clause is enough to obtain a fixed native hardness gap if a Horn region may forbid nominations of opposite polarities of the same variable. Each nontrivial projected conflict graph is complete bipartite on at most five exposed bits. Every individual region has a polynomial-time solver, an ordinary tree of signed one-way forks and a binary Horn description. The global task of finding a strictly passing native word on every satisfiable print of this kind is equivalent to SAT in BQP at calibrated fixed parameters. Its constructive counterpart recovers named perfect words when these conflict graphs are disjoint unions of cliques, and also for the matching interfaces of genuinely ternary Horn regions. [Constructive interface theorem](matching-the-full-boundary-of-a-dense-signed-horn-region.md) · [Literal fork and nomination printer](../experiments/fork_trees_for_signed_horn_matching_regions.py)

## The full relation carried by one variable

Give each occurrence in a proper ternary SAT formula $F$ its own nomination bit. A good ternary work table on each clause requires exactly one of its three occurrences to be nominated. For a variable $v$, let $`P_v,N_v`$ be its positive and negative nomination sites. A region enforces that no pair in $`P_v\times N_v`$ can both be one. This is the independent-set relation of $`K_{|P_v|,|N_v|}`$. With an empty shore all nominations are free. With both shores nonempty the relation can be implemented entirely by signed copies of a single ternary relation
```math
                    p\Rightarrow(a\wedge b).
```
Reverse the signs on all three positions to merge: $`a\Rightarrow p,\ b\Rightarrow p`$. Use one binary merging tree per polarity. Oppositely signed readings of the same wire serve as the roots of the two trees. A shore of size one uses its occurrence itself as the relevant root. Two singleton shores can instead use one implication to the opposite nomination with a second free output. This last case is unnecessary at exact old degree five.

Every asserted occurrence forces its shore root. If both shores have an asserted occurrence the prescribed wire values conflict. Conversely, for any independent choice of nominees, choose a legal root orientation and set each lower internal bit to the OR of its descendant nominations. At a tree root with extra slack an asserted input still implies the chosen root. Every gate is satisfied. Thus the projection is exactly the complete bipartite conflict system. All local gates are renamably Horn and each is a genuine nonexchange table. Its signed clauses are the three forbidden corners. The reconstructed binary conflict graph has an induced three-vertex path whenever both shores are nonempty and one has size at least two. This gives an explicit failed exchange in every such region: the two endpoints form an independent set, and the central site cannot be inserted with a single deletion. [Exhaustive five-port fibers](../experiments/check_opposite_polarity_boundaries_in_the_signed_horn_reduction.py)

## Read out an arbitrary work assignment

A consistent exact selection yields a satisfying old word by setting each variable to its nominated polarity. The comparison also survives arbitrary local failures. Given a work word $Y$, set $v$ to satisfy the larger number of its asserted positive or negative nominations, breaking ties consistently. If an old clause has exactly one nominee and still fails under this readout, that nominee lost its polarity vote. If it has another number of nominees, charge it to its own failed exactly-one table. A variable with nominees of both signs has at least one failed gate in its region, since its port pattern has no legal extension there. Charging all minority nominees loses at most $`\lfloor d_v/2\rfloor`$ for a variable of occurrence $`d_v`$, whether or not the corresponding old clauses had additional nominees. Therefore
```math
     L_F(X)\ \le\ L_{\rm clause}(Y)+
                  \lfloor\Delta/2\rfloor L_{\rm region}(Y).
```
Each failed table costs precisely one signed work clause. At degree at most five the bound is at most $`2L_W(Y)`$. It attains the ratio two: choose three positive and two negative occurrences of $v$ in five clauses with fresh otherwise-positive partners. Nominate $v$ in all five and set the partners' nomination bits to zero. One failed gate at the root of the two-negative tree supports both wrong nominations. The majority read sets $v=1$ and all partners to zero, losing exactly the two negative clauses. In the other direction, each old assignment extends at work loss $`L_F`$ by nominating one true literal in every satisfied clause and none in the failed ones. Its regions then see no opposite-sign conflict.

## The gap through both literal splits

Start with the established proper exact-five gap source with $`m_0`$ clauses, $`n_0=3m_0/5`$ variables and old NO loss fraction $`\alpha>0`$. The $`m_0`$ exactly-one tables have five forbidden corners apiece. A mixed variable has $5-2=3$ merging gates, each with three forbidden corners. A pure variable requires no gate. Thus the number of work clauses is at most
```math
                    e=5m_0+9\,\#\{\text{mixed variables}\}
                        \ \le\ 52m_0/5 .
```
Every nomination site lies in one clause table and at most one gate, giving at most eight work occurrences. Every internal wire lies in two gates, giving six. The direct exact-five split has $10e$ clauses. Rounding a mixed work-copy cycle to its majority changes at most four work literals, and at least one padded implication was already false. Thus any split word yields $`L_W\le4L_S`$. The consistency ring on this exact-five parent has $200e$ raw clauses and its pointwise decoder satisfies $`L_S\le2L_{\widehat S}`$. Combining with the minority read gives
```math
       \frac{\mathop{\mathrm{OPT}}\nolimits(\widehat S)}{200e}
                     \ \ge\ \frac{\alpha m_0}{3200e}
                     \ \ge\ \frac{\alpha}{33{,}280}.
```
An old YES word extends perfectly through all layers. The pad cycle connects the two-use direct split. The verifier comparison refers to a received signed input, so it does not require opposite source promises to have identical work multiplicities. The separate positive interface family has a same-scope opposite-sign control. [Direct split and ring inequalities](a-fixed-native-sat-gap-for-each-extra-ternary-table.md) · [Feige, JACM 1998, §2.1, Proposition 2](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=7)

Calibrate the full strictly folded reduction once for this constant gap, including its hard Pauli width. On a far input no complete output passes the original threshold in its sound law. On a satisfiable one, a producer of a named passing word permits a polynomial-time verified decision, with the standard bounded-error amplification when the input transformation is randomized. Conversely SAT in BQP gives amplified search for a passing assignment to the explicit verifier on YES. This proves the stated equivalence. Under the external premise $`P=\mathrm{BQP}`$, construction on all YES in this enlarged region family would give $P=NP$. The established constructor covers matching interfaces. All-YES construction with opposite-polarity groups remains open. [Complete hard-width soundness](the-xor-of-repeated-strict-two-qubit-lines.md)

The literal control compared all 192 projected five-site words across the six polarity splits and 2,304 arbitrary full nomination assignments, including the two-for-one pointwise obstruction. Each of the two 80-clause exact-five old inputs compiled to 224 tables, 832 work clauses, 8,320 split clauses and 166,400 signed raw rows. The honest lifts lost one and zero raw clauses, respectively. Eight independent perturbation sizes across the two controls satisfied each decoder inequality. The fixed NO fraction is established by the pointwise proof and the gap source. [Checker](../experiments/check_opposite_polarity_boundaries_in_the_signed_horn_reduction.py)
