# How much an affine condition must reveal to support a SAT proof

The [adaptive parity argument](adaptive-parity-questions-with-a-shared-monotone-circuit-at-each-answer.md) followed one deterministic path. Here **the conditions may overlap arbitrarily**. Any of them can be chosen after seeing the whole input. They can have full rank, and the same monotone gates may serve as many conditions as desired.

There is also a conclusion about **arbitrary polynomial shared circuits**, including candidates that are wrong on some unsatisfiable inputs. It concerns the information needed to choose a set on which certain internal names can be taken for free. The remaining step would be to force a sufficiently cheap choice. Neither [SIZE](../OBLIGATIONS.md) nor the objective conditional on the external equality of classical and quantum polynomial time is resolved.

## Statement for a shared circuit

Use $`n=8\binom v3`$ permissions for all signed proper three-variable clauses, zero requiring the clause. Fix any polynomial bound on binary AND/OR gate count. Both signs at inputs are available, constants are free, and there are no depth or fan-out restrictions. For each original gate or input $g$ take the [pruned function](which-shared-gates-meet-every-accepting-proof.md) $`P_g`$. A name survives exactly when its original function is true somewhere on genuinely unsatisfiable inputs. Compute with all failed names set to zero, without updating the survival constants. Thus $`P_g(x)=1`$ means there is a proof of $g$ at $x$ with a genuine unsatisfiable supporter for each visited name, possibly different supporters.

Given a nonempty affine subspace $H$ of the binary permission space, make an auxiliary monotone circuit $`M_H`$ as follows.

* Replace **any** name whose $`P_g`$ is one everywhere on $H$ by the constant one. Use all these replacements together, even when their cones overlap.
* Keep raw positive inputs and put all remaining complemented inputs to zero. Keep all remaining AND and OR operations and the original constants.

Only the first step looks at the pruning. In particular even gates with empty negative support still compute in the second step. This definition is semantic and nonuniform. It adds no gates. A basic literal tautology can disappear even when its proof fixes every permission.

**Claim.** There is one explicit distribution of satisfiable $X$, independent of the circuit, and an absolute $`c>0`$ such that the following holds for all sufficiently large $v$ at the fixed polynomial bound. Suppose $C$ accepts every satisfiable input. Either some satisfiable input has a supported proof at the output of $C$, **or** every affine $H$ satisfies
```math
\Pr[X\in H,\ M_H(X)=1]\le \exp\left(-c\frac{v}{(\ln v)^{30}}\right).
```
The distribution uses independent random colourings on disjoint sets of names. The supported proof in the first alternative may be at a different satisfiable input from the random sample.

In the second case any rule, even randomized, that always gives $`H\ni X`$ with $`M_H(X)=1`$ must have
```math
I(X;H)=\Omega\left(\frac{v}{(\ln v)^{30}}\right)
```
bits of mutual information. Such a choice is always possible. Take the singleton of $X$. Every true negative literal is supported by deleting every permission on a different triple, so all required true sources still hold. The information conclusion follows from the probability bound. Under the product of the two marginals the displayed event has at most the stated probability, and under the joint law it is certain. Grouping the relative entropy sum by the event gives the result. More generally success probability $p$ gives at least $`pcv/((\ln 2)(\ln v)^{30})-1`$ bits by the binary entropy bound.

In particular a list covering the distribution needs exponentially many choices in $`v/(\ln v)^{30}`$. With a fixed polynomial library of affine subspaces, even intersections of library members must sometimes use $`\Omega(v/(\ln v)^{31})`$ members, regardless of their individual ranks. Take a union bound over every shorter description with a sufficiently small constant. This conclusion holds with probability tending to one. It applies to using the negative leaves of a proof as a list of coordinate conditions, and also after discharging entire supported subcomputations as above.

### Why a negative gives a proof

Suppose $`x,y\in H`$, $x$ is satisfiable, $y$ is unsatisfiable, $`y\le x`$, and $`M_H(y)=1`$. Take an accepting proof of the auxiliary circuit there. Every ordinary visited name is true in the original circuit at $y$ by induction from the replacements. Use **this very negative** to support all those names. The proof above the replacements works at $x$, since its remaining sources are monotone. At each replacement resume a supported proof at $x$, possible by the defining property of $`P_g`$. At a shared name retain any one valid continuation. The [Lean proof](../lean/UsingConstantSupportedGatesOnOneCell.lean) gives the transfer for arbitrary sets $H$ and original DAGs. Pruned truth is important. A gate that is merely true throughout $H$ need not have a supported proof at $x$.

It is therefore enough to prove the following more general statement. Fix a monotone circuit $M$ of polynomial size and an affine $H$. If **no** such ordered pair exists with $`M(y)=1`$, then the probability of $`X\in H`$ and $`M(X)=1`$ is at most the claimed bound. The circuit can depend on $H$.

### Overlapping conditions

This also bounds any OR of branches of the form $`H_i\land M_i`$, where $`H_i`$ tests membership in an affine subspace and $`M_i`$ is a polynomial monotone circuit. Correct SAT decision needs at least $`\exp(\Omega(v/(\ln v)^{30}))`$ branches. Even an erroneous cover by fewer branches has an ordered pair in one of them. Implement every guard as an AND of affine equations computed by shared binary XORs expanded in the signed basis. That pair then yields a proof in the original implementation with at most seven negative supporters. On the common affine equations and upper circuit use $y$. Inside XORs use the [three independent deletions](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#returning-an-actual-proof-to-the-positive-input) from $x$ including the change to $y$ and two further full triples outside the graph blocks. Reserve six variables for this purpose. The seven bound concerns this implementation only.

One consequence is a lower bound on the number of leaves of any parity decision tree with polynomial monotone circuits at its leaves. For trees the previous deterministic path argument gives the stronger exponent linear in $v$. The point here is that no partition, decision order, rank bound or limit on overlap is assumed.

## A common distribution on actual SAT inputs

Use integers
```math
t=\lceil(\ln v)^8\rceil,\qquad k=\lfloor t^{1/4}\rfloor,\qquad q=k-1,
\qquad m=\binom t2,\qquad B=8\left\lfloor\frac{v-6}{16tq}\right\rfloor.
```
Build $B$ disjoint graph programmes on $t$ vertices each. The $q$ colour bits at a vertex are required to have a nonempty true set by a proper ternary chain with $`q-3`$ private auxiliaries. Each graph edge conditionally forbids simultaneous use of each colour at its two ends. Pad this binary conflict by both signs of a third variable, for example another colour bit of the first endpoint. Even if a pad value is prescribed elsewhere, requiring both clauses enforces exactly the conflict. The triples for different edges and colours do not coincide since the singleton endpoint identifies its vertex and colour. There are fewer than $`2tq`$ variables per graph. No cross-block requirements are imposed.

Write $`z=(z_1,\ldots,z_B)`$ for the edge sets, viewed as a bit vector, and $`\pi(z)`$ for the original permissions. Each permission is constant or the complement of a single edge bit. Thus $`\pi`$ reverses the coordinatewise order and sends the empty list of edges to the input with just the static programme. Satisfiability means every block is $q$-colourable. A witness can choose one colour per vertex, and conversely adjacent true sets are disjoint. In particular this statement still holds after *removing* any edges of independently colourable blocks.

Choose independent uniform labels in $`\{1,\ldots,q\}`$ for all vertices. In each block include exactly the edges between unlike labels. Let $Z$ be the edge list and $`X=\pi(Z)`$. Unused colours are allowed. These are original satisfiable inputs. An affine condition pulls back to
```math
LZ=b,
```
possibly inconsistent. We may assume consistency and use $r$ for the rank after this substitution and elimination of dependent rows. The argument makes no assumption about the rank on the original permissions.

### One graph

We will use the following one-sided consequence of monotone approximation. If a polynomial-size monotone circuit in the $m$ edge variables returns one on every pure $k$-clique, then it returns one with probability at least $`1/3`$ on a random block as above. Polynomial here means polynomial in $v$.

Indeed take $`\ell=\lfloor\sqrt q/4\rfloor`$, $`p=\lceil40\ell\ln t\rceil`$ in the [clique estimate](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#the-monotone-estimate-and-parameters). Approximate by unions of clique terms of order at most $`\ell`$, using the empty term for the constant one. At AND form pairwise unions of vertex sets, dropping oversized terms. At OR take the combined family. Replace sunflowers of $p$ equal-size sets by their core, turning singletons into the empty term. Each family has size at most
```math
D=1+\sum_{j=2}^{\ell}j!(p-1)^j\le t^{(1/4+o(1))\ell}.
```
On a uniform pure clique, dropped unions cost at most $`D^2(k/t)^{\ell+1}`$ per gate. Here the retained nonempty input terms have at least two vertices, so both holding forces their union inside the sampled clique. On a uniform colouring, false positives from compression cost at most $`(2D+D^2)2^{-p}`$ per gate. Conditional on a rainbow core, each petal independently completes it with probability at least $`1-\binom\ell2/q\ge1/2`$. Independence uses the unconditioned labels. The bounds sum over gates, regardless of fan-out. Each total error tends to zero even for size $`t^{\ell/8}`$, which eventually exceeds any fixed polynomial in $v$. Thus some output term remains by the pure cliques. This term holds with probability at least one half on the random colouring. Subtract the second error to obtain the claim.

### Large rank is already rare

Any nonzero binary linear form on the $m$ edge bits takes either prescribed value with probability at most $`1-1/q^2`$. Fix all labels except those of the endpoints of an included edge. In the remaining two-label table, every other edge contributes only a row or a column function or a constant. On rows $`1,2`$ and columns $`1,3`$, the four entries of the included edge sum to one modulo two. Both colours of the answer therefore occur among the $`q^2`$ ordered pairs.

When $`r\ge B/8`$, take an inclusion-minimal set of blocks jointly spanning the columns of $L$. There are at least $`r/m`$ such blocks. Fix all blocks outside this set. For each selected block there is a linear functional of the syndrome vanishing on the other selected blocks but nonzero on this one, by minimality. Applying it gives a prescribed nonzero-form test on that block alone. The tests are independent under the remaining product law. Therefore
```math
\Pr[LZ=b]\le (1-1/q^2)^{r/m}\le \exp(-B/(8mq^2)).
```
No claim of independence is made for arbitrary rows of the original $L$.

### Two sets of present edges at low rank

Suppose $`r\lt B/8`$. Start with no exposed blocks. For the first set, let $W$ be the span of the columns of the **present** edges seen so far. If every column on every unseen block is in $W$, stop this round. Otherwise take an unseen block containing an unspanned column. Choose the block and one such column before revealing its labels, for instance by the first suitable indices. Reveal the block and add its present columns to the span. The selected edge is present with probability $`1-1/q`$ conditional on the history. Each such success raises the dimension by at least one.

Give this round $`B/4`$ blocks. Failure to finish needs at least $`B/8`$ specified-edge absences, and therefore has probability at most
```math
2^{B/4}q^{-B/8}.
```
For any prescribed subset of the steps the probability they are all executed and miss is bounded by multiplying the conditional miss probabilities, so a union bound suffices. Run the procedure again from zero span on the remaining blocks. The same estimate applies conditionally. If a round already has the required span it can use zero blocks.

Fix the complete history of two successful rounds. There are at least $`B/2`$ unseen blocks. Their labels still have the original independent law. It is important **not to condition on the affine equations**. If the syndrome $b$ cannot be attained by a continuation of this history, it contributes no mass of interest. If it can, the first span contains $b$. Indeed the first exposed contribution is in that span and every column of every later block lies in it. Take a subset $A$ of first-round present edges with sum $b$. It gives a satisfiable input
```math
x=\pi(A)\in H.
```
All other blocks are empty there.

Now take **any** pure $k$-clique $K$ on any one unseen block. The sum of its columns has a representation by a subset $`D_K`$ of second-round present edges. Hence
```math
y_K=\pi(A\cup D_K\cup K)\in H,\qquad y_K\le x.
```
It is unsatisfiable because that block contains the clique. Under the no-pair hypothesis $`M(y_K)=0`$ for every such $K$. The use of two disjoint sets is what permits keeping the first correction when adding the second.

Let $E$ be **all** present edges of both exposed rounds. On the unseen blocks use the dual monotone circuit
```math
F(z)=1-M\bigl(\pi(E\cup z)\bigr).
```
Reversing the input signs and complementing the output simply dualizes the gates. Since $`E\supseteq A\cup D_K`$, monotonicity gives $`F(K)=1`$ for every one-block pure clique with the other unseen blocks empty. This inference does not require $`\pi(E\cup K)\in H`$. We use the guard on the corrected pair, and monotonicity outside the guard.

For each unseen block $i$ let $`F_i`$ be $F$ with the other unseen blocks empty. The one-graph estimate gives $`\Pr[F_i(Z_i)=1]\ge1/3`$. These events use different random blocks. If $`M(X)=1`$, then all the $`F_i`$ must be zero by monotonicity of $F$. This implies the conditional bound $`(2/3)^{B/2}`$, without any assumptions on the dependence of the labels **after** a guard test.

Combining the estimates, the probability of interest is at most
```math
\exp(-B/(8mq^2))+2^{1+B/4}q^{-B/8}+(2/3)^{B/2}.
```
Since $`B=\Theta(v/(\ln v)^{10})`$, $`m=O((\ln v)^{16})`$ and $`q=O((\ln v)^2)`$, this proves the assertion.

## What this does and does not charge

A parity equation of arbitrarily large support is admissible. Its truth at a point need not assign a single raw bit. A whole collection of equations on different branches need not be disjoint. The information bound measures which affine subspace suffices to expose a monotone proof. It does not bound the time to select that subspace from an input. In particular a polynomial circuit can be evaluated quickly while revealing many bits. An ordinary circuit can also hide arbitrary nonmonotone processing behind a nonlinear measurement. The exact Hamming weight has only $`n+1`$ outcomes and on each weight a monotone threshold of the other bits supplies each complement. Applying the theorem to arbitrary sets in place of affine subspaces would therefore require a new argument.

The comparison searches included bounded negation width, linear sketches, DNFs of parities, local oracles, nondeterministic parity decision trees, and monotone approximation on products. [Jukna and Lingas, STACS 2019, Definition 1.3 and Theorems 1.6 and 1.8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf#page=4) count negated variables in terms for prime implicants. We allow arbitrary affine information and even the removal of whole supported cones. The sampled SAT inputs need not be prime. [Krajíček and Oliveira, version 1, Theorem 2](https://arxiv.org/pdf/1704.06241v1#page=3) use small locality and a bound on simultaneous membership in the positive sides of oracle rectangles. No such bound is imposed here. We grant the ordinary monotone clique approximation method, including its use for a single block. The additional work is the common product law, two disjoint sets of present edges chosen before testing the guard, and the transfer through the actual pruned gates. Priority remains open.

## Finite controls and formal coverage

The [physical check](../experiments/two_buffers_for_an_affine_condition_on_disjoint_sat_blocks.py) uses four graphs with four vertices, three colours and 138,368 permissions. It counts the colourings exactly by multiplicity on the distinct edge sets. For any nonzero form on one block the largest side has 63 of 81 assignments. Four private equations recoded by a triangular matrix give $`63^4=15{,}752{,}961`$ of $`81^4=43{,}046{,}721`$.

For a mixed three-bit condition, 5,393,304 assignments hit. Allowing only one block per correction, 3,869,532 hits have both spans full and 1,523,772 do not. The check keeps the latter failures. On all 132 successful exposure histories the count of continuations agrees with the **unconditioned** product weights. Across the successful hits, ignoring multiplicities, 6,420 ordered pairs were checked for the right syndrome, inclusion and containment inside the full exposed list plus one clique. The programme of clauses for each of 64 edge sets on each of the four blocks was checked by Z3 4.15.4. One explicit lift has 22 required clauses at the positive and 76 and 30 at two negative supporters. The expanded proof with a full tautological guard visits 415,201 names. Both negatives together support the entire trace and neither alone does. These small cases test the mechanism, without any asymptotic approximation assertion at four vertices.

A separate control uses the OR of the all-false assignment test and its complement. This is identically true. At all ones only the affirmative branch holds, and that branch itself has no genuine negative supporter. Replacing this gate by semantic truth alone would give an invalid proof transfer even on the affine line joining all ones to a genuine negative.

[UsingConstantSupportedGatesOnOneCell](../lean/UsingConstantSupportedGatesOnOneCell.lean) imports the original certificate definition and verifies the monotone implication, ordered transfer and singleton construction. The first two use no axioms. The last reports only `propext`, `Classical.choice` and `Quot.sound`. Clean replay at trust zero used Lean 4.19.0. The distribution, entropy and approximation bounds remain mathematical proofs outside Lean.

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
git archive 2b4230217ee54b27fefc5f88be70102065a93c90 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in CompactFusionMasks ActiveFusionProjection ChoosingOneAcceptingCertificate TwoTestsForSupportingACertificate UsingConstantSupportedGatesOnOneCell
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in two_buffers_for_an_affine_condition_on_disjoint_sat_blocks
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
