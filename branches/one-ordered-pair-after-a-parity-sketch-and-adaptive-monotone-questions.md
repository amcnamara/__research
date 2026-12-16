# One ordered pair after a parity sketch and adaptive monotone questions

The [fixed sketch bound](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md) let a shared computation process many dense parities before meeting the original permissions in a monotone circuit. The [negation bound](near-logarithmic-negations-for-proper-affine-sat-decision.md) let negations interact with the original permissions at any depth. Here we allow both at once. We need the same sketch throughout a recursive restriction, including its two extreme inputs. We also get a collision in the **entire transcript**, even if the computation was allowed to make errors.

## Statement

Use $`n=8\binom v3`$ proper signed SAT permissions. A zero makes the clause compulsory. Fix a polynomial bound on the size of any individual test and constants $`\varepsilon,\delta>0`$. Give the computation an arbitrary fixed binary affine sketch of rank $r$ on all $n$ permissions. For each sketch value let it use an arbitrary adaptive tree of $`j+1`$ questions. Each question tests a polynomial-size monotone Boolean circuit on the **full original permissions**. There is no charge for the number of different circuits at different histories or for processing the sketch value. We allow arbitrary output decisions from these observations.

Put $`m=2^{j+1}-1`$. Suppose
```math
2^j\le\frac{v}{(\ln v)^{3+\varepsilon}},\qquad
3mr\le (7/8-\delta)n.
```
At all sufficiently large $v$, some satisfiable $x$ and unsatisfiable $`y\le x`$ have identical sketch and identical answers to every question on their common path. No decision rule on the transcript separates them.

In particular, after arbitrary Boolean processing of the sketch, allow a polynomial-size AND/OR circuit on the computed bits and all raw positive permissions, with **$j$ additional shared NOTs anywhere** and either output polarity. Take the inputs of the NOTs in topological order as the first $j$ questions. With their earlier answers and the sketch fixed, each is a monotone test. The last test is the unsigned output with the same substitutions. For an exact decision at a depth $j$ in this range the sketch rank must therefore be $`\Omega(n/2^j)`$. For instance a rank at most $`n^{1-\gamma}`$ for fixed $`0\lt\gamma\lt 1/3`$ requires $`j\ge\gamma\log_2 n-O(1)`$.

If the actual circuit only has to cover all satisfiable inputs, there is a proof at $x$ supported throughout by **seven actual unsatisfiable inputs** under the signed implementation below. Every visited signal, including the output and intermediate parity gates, has a supporter. This is still a restriction of [SIZE](../OBLIGATIONS.md). With the identity sketch even zero additional negations would put arbitrary Boolean computation in the unrestricted initial bank.

## Two hard layers in a small SAT module

Take the binary matrix from [Cavalar, Fabris, Mukhopadhyay, Srinivasan and Yehudayoff, Theorem 4.16, version one](https://arxiv.org/pdf/2512.19515v1#page=30), with $s$ columns and $d$ independent rows. We use the [binary evaluation programme and size calculation](the-first-degree-three-rank-test-on-proper-sat-permissions.md#the-size-of-the-explicit-generator). Select
```math
s\asymp(\ln v)^{3+\varepsilon/2}.
```
The available lengths have consecutive ratios tending to one. The monotone full-rank lower bound $`2^{s^{1/3-o(1)}}`$ exceeds every polynomial in $v$. By monotone duality the same holds for rank deficiency as a function of **absence** bits.

For a vector $u$ of $s$ absences, let $`f_i(u)`$ ask if some binary row of coefficients annihilates all present columns and has coefficient $i$ equal to one. Rank deficiency is the OR of these $d$ tests. Hence some $f=f_i$ still has superpolynomial monotone complexity. It is increasing, false at zero and true at one. A binary linear programme of size $`O(s\log^3 s)`$ computes all column forms on the coefficient bits. Give this module a terminal equal to coefficient $i$. A present column requires its form to be zero. The module always admits terminal zero, and admits one precisely when $f$ holds. This is the same [terminal interpretation](near-logarithmic-negations-for-proper-affine-sat-decision.md#one-named-bit-tests-satisfiability) used without a sketch.

There are weights $`0\lt a\lt b\lt s`$ such that accepting the $f$-positives of weight $a$ and rejecting the $f$-negatives of weight $b$ already needs superpolynomial monotone size. Indeed take a smallest separator for each ordered weight pair, allowing constants for empty cases. If a positive weight is larger than the negative one use a threshold. At equal weights use the ordinary polynomial-time rank calculation unrolled as a Boolean circuit. Supply each complemented input on weight $a$ by testing at least $a$ of the other bits, using dual rails at internal gates. If every remaining pair were cheap, AND the separators for fixed positive weight over all negative weights, then OR over positive weights. This computes $f$, with at most a quadratic factor in $s$ on the largest cost. Taking a maximizing pair gives the asserted growth even if the maximizing weights depend on $v$.

We only need $u$ on the two layers $a,b$ and the two corners. This four-weight observation avoids paying for one independent set of corrections per possible weight.

## A fixed sketch on all the modules at once

We need $m$ modules. Join them recursively as in [Kardeş, Section 2 and Lemma 2.1](https://arxiv.org/pdf/2612.00464v1#page=4), starting with $`T_0=f`$ and using
```math
T_i(X,Y,Z)=T_{i-1}(X)\land(T_{i-1}(Y)\lor f(Z)).
```
With three terminals $x',y',z'$, require $`x'+y'+z'=0`$ over the binary field and expose $x'$ as terminal. If $x'$ is one, exactly one of the other two terminals is one. Zero always works throughout. Pin the ultimate terminal to one. The data of different modules are independent except for the joins. The [earlier formal identities](../lean/AffineTerminalRestrictions.lean) check these truth conditions.

Reserve $`O(ms\log^3 s)+O(1)=o(v)`$ variables for the programmes, terminal equations, three fixed pads and six names held out entirely. Use the first $`N=v-o(v)`$ variables for data. The three pads can all be pinned false by the seven clauses forbidding the other assignments. Print each proper ternary parity by its four forbidden corners. Use fresh wires or simplify repeated inputs and use the false pads for copies. Give each column a fresh output wire. To condition its vanishing on a switch $p$, require $`\neg p\lor\neg L\lor u_0`$, with $L$ the output wire and $`u_0`$ a false pad. Each data name to be fixed later needs only one clause with its literal and two false pads, so these pins need no further names.

### Simultaneous safe sets

Write $L_c$ for the sketch column of a data clause $c$. Put $`h=4ms`$ and $`p=3m`$. For large $v$ we have $`N\ge h`$ and
```math
7\binom N3>pr+6hN^2.
```
As data names are frozen true, call a position safe as soon as some frozen literal satisfies it. Maintain $p$ disjoint independent sets of safe columns, with nested spans. The last set spans every safe column.

Here are the changes needed in the [two-set construction](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#two-disjoint-sets-of-safe-corrections). To restore nesting, move a column outside the next span one set to the right. This preserves independence and increases the sum of the set indices of held columns. Also add unspanned safe columns to the last set. These operations terminate without ever decreasing total cardinality.

At a batch of $h$ unassigned variables take for each $w$ the unsafe clauses containing positive $w$ and no other batch variable. Look for a nonempty sublist whose sum lies in **every** span. If no such sublist exists for $w$, embed the old sets in the separate summands of a direct sum of $p$ copies. Append the new columns diagonally. This enlarged list is independent, since any dependence using new columns would pass the test. Replace each diagonal vector by a single component in turn, retaining independence. At least one component is outside the span of all the other current vectors, because their candidate diagonal vector is the sum of its components. Freeze $w$ to true and restore nesting. As in the two-set proof the new positions skipped each time involve another batch variable. Their total plus the final incomplete batch costs at most $`6hN^2`$. A fully frozen assignment satisfies exactly $`7\binom N3`$ data clauses, whereas at most $pr$ positions can be held. Thus some batch passes at every variable.

Choose one passing sublist per batch member. They are disjoint. In each pick a representative. Assigning the still free nonbatch variables randomly makes both other literals of a representative false with probability at least one fourth. Choose a common assignment achieving at least $ms$ such representatives and keep their switches. Pin the nonbatch names to these assignments, including the earlier frozen values. Unused batch names may be pinned arbitrarily. Each selected sublist, when required, now forces its switch true. Conversely that value satisfies the entire sublist. When unrequired take the switch false. Every safe position remains satisfied. The pins and conditional programme clauses use reserved names, so they do not coincide with the moved data clauses.

### Three corrections per module

Give each module $s$ distinct switches and three successive safe sets $`A,B,D`$. Their spans are nested in that order. The required switch sublists are exactly those of the present columns. In increasing order of presence weight use the following three special layers.
```math
s-b,\quad s-a,\quad s.
```
Below its own layer require none of a safe set and above its own layer require all of it. At its layer use a subset cancelling the sum of all currently required switch columns in the module and all earlier safe sets assigned to it. This is possible by nesting and the simultaneous test. A fixed binary linear section gives the subset as an affine function of the presence bits on that layer. The empty case also changes the sketch by zero. These cancellations concern the switch sublists and safe sets only. All static permissions, including the terminal join, contribute a single fixed offset.

Each permission is an increasing function of the absences, computable with polynomial monotone size. For a correction bit of presence weight $w$, implement its affine rule using the exact-layer complement trick. AND with the threshold at $w$ and OR with that at $`w+1`$. This gives an increasing **requirement** on presence bits. Dualize to obtain the permission. The rule is defined on all weights, even though we use its cancellation only at four weights. Thus substitution into a polynomial monotone test on raw permissions is legal. On the product of the four-weight domains the sketch is constant, the restricted SAT predicate is $`T_j`$, and each module has ordered bottom and top.


## Following the first mistaken answer

Throughout the recursion, fix completed modules and use the same bound for each individual question on the original domain. At a live $`T_i`$, with $i$ positive, set $X$ at its top, $Y$ at its bottom and leave $Z$ free. The target on this slice is $f$. Whatever question $g$ is given next, it disagrees somewhere on this slice. Otherwise composing the monotone substitutions would give a polynomial monotone separator on the two hard layers.

* If $f$ says one and $g$ says zero, fix the mistaken $Z$ and free $X$ downwards. The new domain keeps the answer zero and the target is $`T_{i-1}(X)`$.
* If $f$ says zero and $g$ says one, fix $Z$ and free $Y$ upwards. The answer stays one and the target is $`T_{i-1}(Y)`$.

Answer accordingly and repeat at the selected child. At $`T_0`$ there is still one question. Take a mistake. In the first case the negative bottom gives the same answer, in the second case the positive top gives the same answer. The two resulting physical inputs are ordered and preserve every previous answer. [OrderedQueries.transcript](../lean/AnOrderedPairAfterEveryAdaptiveQuery.lean) checks this induction from the recursive mistake and endpoint conditions. It assumes these conditions and monotonicity, with no formalized matrix lower bound.

This is the first-inversion argument of Kardeş with the input sketch frozen *before* selecting any of the branches. See also [Cruz, Lemma 1 and Theorem 2](https://eccc.weizmann.ac.il/report/2026/361/download/#page=2) for a gate-count reduction for disjunctions of independent copies. Cruz allows up to $`\max(q-1,0)`$ added binary gates with $q$ NOTs, including a possible output OR that reconstitutes a block function. Here the transcript of the original gates and the order of the colliding inputs matter. The restrictions use the same physical sketch for the whole tree.

## Supporting the actual signed gates

Implement the sketch by a shared binary XOR network of affine names on the raw bits. Local gates computing either polarity of an XOR use only the two operands. After the affine network, use any Boolean processing of the sketch alone. Supply the raw positive bits and the bank outputs to the AND/OR circuit with $j$ extra NOTs. Use both rails of signed computations, so a NOT chooses the other rail and a negative AND is an OR of the negative inputs, and conversely. The permitted output inversion is included. Each proof uses both inputs of a true AND and one true input of a true OR.

After fixing sketch outputs and extra NOT values to their common answers, every ordinary positive rail in the last part is increasing, and its dual decreasing. For a true output at both $x$ and $y$, take a proof on $y$ on a positive rail or on $x$ on a negative rail. All its visited gates are true at both inputs. At an earlier NOT boundary the requested value of its source is again correct at both inputs. Recursing backwards discharges all such requests in topological order. This works with fan-out since at a shared true OR one common valid continuation suffices. The sketch-only processing also has a common proof with the sketch outputs treated as constants. At each affine boundary now take a true proof in the actual XOR implementation on $x$.

Use the three disjoint deletion directions from $x$ consisting of the move to $y$ and the two moves that require every sign on one of the two untouched triples. Each nonempty subset of moves gives a genuine negative, by the negative $y$ or by a completely forbidden triple. There are seven such inputs. Every visited gate above the affine network is supported by $y$. For a visited local gate in the network, preserving both its affine operands gives at most two homogeneous binary equations on the three directions. Some nonempty subset works. The same argument covers a raw input rail. It is immaterial that the subsets might differ between visits. No step assumes the whole network stays the same on the six auxiliary inputs.

Thus even an erroneous cover has the desired proof, using this signed implementation. The transcript statement by itself applies more generally. An arbitrary semantic replacement of a parity gate may contain intermediate signals with no such local description.

## Signed check

[The check](../experiments/following_an_adaptive_monotone_query_with_all_parities_fixed.py) uses 113,520 permission bits on 45 variables. Three copies use the seven nonzero binary columns of height three, a first coefficient terminal, absence weights four and five, and the two extremes. Five dense parity rows include the all-ones row. Nine disjoint sets of five safe columns handle their corrections. These small copies test the construction only. Of 390 signed join checks, 132 were satisfiable and 258 unsatisfiable.

One actual query switches between an AND on the pivot absences with a left switch, and an OR on the pivot absences with a right switch. A test for the fixed sketch selects which is active. The answer selects one of two eight-permission ORs, each mandatory on a satisfiable input. Demanding a whole residual triple while independently restoring the sketch checks that the selected OR matters. The joint implementation charges 2,043,988 binary gates including duals for both versions. With pivot absence masks 45 and 15, the two error directions give 965,191 and 965,184 visited signals, respectively, following *all* true OR inputs. Each trace includes at least one sign of every input. Four of the seven negatives suffice and are necessary within the displayed pool for each of these unions. A single accepting proof may visit fewer signals.

Clean archive replay used Lean 4.19.0 at trust zero, with only `propext` reported for `transcript`, and Python with Z3.

```sh
set -eu -o pipefail
export PATH=$HOME/.elan/bin:$PATH ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
export LEAN_PATH=$(python3 - <<'PY'
from pathlib import Path
import subprocess
base=Path("../math").resolve()
deps=subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=base,text=True).strip().split(":")
print(":".join([str(base/p) for p in deps]))
PY
)
test "$(git -C ../math/.lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version
here=$(mktemp -d)
git archive c28109ee0e3487894f5c8d892df927b9b6ba4f28 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in AnOrderedPairAfterEveryAdaptiveQuery
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in following_an_adaptive_monotone_query_with_all_parities_fixed
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
