# Seven genuine negatives after a linear sketch of the full SAT input

Let $`n=8\binom v3`$ be the number of permissions in the proper signed SAT catalogue. Zero requires the corresponding clause. Pick **any** binary linear map $L$ on these $n$ bits, of rank $r$. An affine offset makes no difference. We call the information $`Lx`$ a sketch. Give a separate monotone AND/OR circuit on the original permission bits to **each** possible sketch value, with no cost or uniformity requirement for choosing the circuits.

**Decision bound.** For all sufficiently large $v$, if these circuits decide SAT correctly on their respective sets of inputs and each has polynomial size, then
```math
r\ \ge\ \frac{7n}{16}-O\bigl(v^2(\ln v)^{16}\bigr).
```
At $`r\le (7/16-\delta)n`$ with fixed $`\delta>0`$, one of the monotone circuits needs size $`n^{\Omega_\delta(n^{1/48})}`$. All these bounds charge the largest individual monotone circuit, even though there could be exponentially many of them.

**Accepting proof.** Let the circuits instead accept all satisfiable inputs on their respective sets. Below the rank and size thresholds in the proof there are a satisfiable $x$ and a genuine unsatisfiable $`y\le x`$ on the same sketch value, both accepted. This holds without requiring correctness on any negatives. In the following implementation a proof at $x$, including the output, has **seven actual unsatisfiable supporters** in total.

* Compute the binary linear forms by XORs of inputs and earlier linear forms. Expand each binary operation in AND and OR with both signs available. Its local gates are functions of the two incoming forms. Charge every binary gate with its own sign, as in the [previous proof test](which-shared-gates-meet-every-accepting-proof.md).
* Allow arbitrary Boolean processing of these forms, including their negations, with depth, sharing and size unrestricted. Above this allow a polynomial-size monotone circuit on the resulting signals **and all the positive raw bits**. At any fixed sketch value the additional signals become constants. The proof guarantee also permits any number of intermediate gates which themselves depend on at most two linear forms, so long as only the given sketch and its functions emerge into the monotone circuit.

This changes the range of the [linear gate argument](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md). One parity involving the entire input can already use both signs of every variable and force every accepting proof to specify all its bits. Here the number of shared dense forms can be linear, and the upper circuit can be polynomial for *any* fixed exponent. The hypothesis restricts where arbitrary signed computation can interact with the raw permissions. In the [unrestricted SIZE question](../OBLIGATIONS.md) giving the identity as the sketch would already cost rank $n$. That question stays open.

## Why keep just three weights fixed?

The circuit selected by the sketch can be completely different at the next value. To use one ordinary monotone lower bound, we need identical information at a sparse forbidden graph and many dense feasible graphs. We also need it at the empty graph to carry a true proof back up. It is too much to demand identical information throughout an order-preserving embedding of the entire graph cube.

For example take $`\lfloor n/4\rfloor`$ independent uniform random binary rows. The expected number of nonzero kernel vectors of weight at most $`n/32`$ is at most $`2^{n H_2(1/32)-\lfloor n/4\rfloor}=o(1)`$, where $`H_2`$ is binary entropy. The bound uses the binomial sum, or one may bound that sum by $`(32 e)^{n/32}`$ up to rounding. Fix such a map with none. Along a strict chain at fixed sketch every change now uses over $`n/32`$ fresh coordinates. Even 32 successive strict changes are impossible. This rules out a growing order embedding at one fixed value. The three weights below are enough, and the intermediate images may change the sketch.

## Two disjoint sets of safe corrections

Choose an integer $t$ tending to infinity and write
```math
k=\lfloor t^{1/4}\rfloor,\quad M=\binom t2,\quad h=4M,
\qquad N=v-(2k-5)t-3.
```
Reserve the variable names outside the first $N$ for the graph program. Assume $`N\ge h`$ and
```math
7\binom N3>2r+6hN^2.
```
We give the proof with an explicit sufficient margin to show the role of the full variable count.

Call clauses on the first $N$ names data. Associate each of them with its column in $L$. We gradually freeze variables to true and call a data clause safe as soon as a frozen literal satisfies it. Keep two disjoint sets $`A,B`$ of safe positions. Each set has independent columns. Require in addition that $B$ spans *all* safe columns. Initially there are none. To restore the spanning condition, move an element of $A$ outside the span of $B$ to $B$ whenever possible, and add any still unspanned safe columns one by one. Neither independence nor disjointness is lost and the total number held never decreases.

While at least $h$ variables remain, consider any batch of $h$ of them. For a member $p$ let $`D_p`$ consist of the as yet unsafe clauses with positive literal $p$ and **no other batch variable**. For each member test if some nonempty subset of $`D_p`$ has column sum in **both** spans. A zero sum qualifies.

If the test fails at $p$, all the columns in $`D_p`$ can be split between $A$ and $B$ while preserving the two independences. Indeed take the old vectors in the separate components of a direct sum. For each new column $c$ take the vector $`(c,c)`$. These vectors together with the old ones are independent, since a dependence involving new vectors would pass the test. Replace each diagonal vector in turn by one of $`(c,0)`$ and $`(0,c)`$. At least one is outside the span of all the others since their sum is. This proves the claim, even when both old sets already contain many columns. The [Lean lemma](../lean/TwoIndependentBuffersForASATSketch.lean) verifies this splitting step over any field.

Freeze this $p$ to true. Every just-added clause is safe. Among newly safe clauses the only ones skipped involve another batch variable. There are at most $`4(h-1)(N-2)`$ such positions by choosing that variable, the third name and the remaining signs. Restore spanning and start again.

If this process runs down to fewer than $h$ variables, freeze the rest arbitrarily, with no further credit. This can add at most $`4h\binom{N-1}2`$ safe positions. A complete assignment satisfies exactly $`7\binom N3`$ data clauses. The two sets then account for all but at most
```math
4N(h-1)(N-2)+4h\binom{N-1}2\le 6hN^2
```
of them. Their combined size never exceeds $`2r`$, violating the margin. Thus at some stage **every** member of the current batch passes its test against the same sets $`A,B`$.

Take one passing subset $`S_p`$ per member. These subsets are pairwise disjoint because they use only their own batch variable. In each choose one representative clause. Its two other literals are either unassigned or false at the current frozen values. Assigning all unassigned nonbatch variables uniformly makes both false with probability at least $`1/4`$. By expectation, some choice gives this simultaneously for at least $M$ members. Keep $M$ of them and assign the unused batch variables arbitrarily. To activate a switch require *every* clause in $`S_p`$. Every such clause contains $p$ positively. The representative is reduced to that literal by the fixed values. Activation therefore forces $p$ true, and $p$ true satisfies the entire subset. This avoids any assumption that the sketch has short kernel vectors or repeated columns.

## Programming monotone changes with prescribed parity

On the reserved names use three pads, fixed to zero by seven of the eight clauses, and $`k-1`$ colour bits at each vertex with $`k-4`$ private auxiliaries per vertex. A chain of proper ternary clauses requires at least one of the $`k-1`$ bits at each vertex. For a list of length $d$ this is the usual conversion starting with the first two bits OR the first auxiliary and ending with the negation of the last auxiliary OR the last two bits. Between them put each remaining bit between the negation of the previous auxiliary and the next one. The chain is feasible for any nonempty list of true bits and forces one. Pin each fixed data variable to the chosen value by its corresponding literal with two false pads.

Assign one switch to each pair of vertices. For an edge $`e=ij`$ and each colour $a$ require
```math
\neg p_e\lor\neg c_{i,a}\lor\neg c_{j,a}.
```
Thus all program clauses use reserved names and do not collide with data. Let $`z\in\{0,1\}^M`$ mark the present edges. Require $`S_{p_e}`$ exactly on present edges. We may also require any subsets of $`A,B`$, since these clauses are already satisfied. All other permissions are one. For **every** graph this gives satisfiability exactly when it is $`(k-1)`$-colourable. From a colouring take one colour bit per vertex and set the switches to the edge indicators. Conversely, true colour lists at adjacent vertices are disjoint.

Write $`s_e`$ for the sum of the sketch columns on $`S_{p_e}`$. Let $a$ be the weight of a pure $k$-clique and $b$ the weight of a complete balanced $`(k-1)`$-partite graph, with parts differing in size by at most one. For large $t$ we have $`0\lt a\lt b`$. At the empty graph neither correction set is required. Use the following schedule of extra clauses.

| Edge count | Required from $A$ | Required from $B$ |
|---|---|---|
| Below $a$ | None | None |
| $a$ | Represent $`\sum_e z_e s_e`$ | None |
| Between $a$ and $b$ | All | None |
| $b$ | All | Represent $`\sum_e z_e s_e+\sum_{i\in A}L_i`$ |
| Above $b$ | All | All |

Here $`L_i`$ is column $i$. All representations exist by the simultaneous test and the spanning property of $B$. The choices of coefficients on each special weight are affine in the edge bits. At weights $`0,a,b`$ the total change from the empty graph sums to zero in the sketch. This holds for the actual permissions since the deleted sets are disjoint and addition is binary.

Every physical **requirement** is a monotone function of the edges with a polynomial-size monotone circuit. For clarity, to insert an arbitrary affine bit at weight $w$ use an ordinary circuit with both signs for that bit. Internal negations can be compiled by using two rails. On the layer, replace the negative input for edge $e$ by the threshold saying at least $w$ of the *other* edges are present. AND the answer with the threshold at $w$ on all edges and OR with the threshold at $`w+1`$. This realizes exactly the desired schedule. Counting by prefix and threshold uses $`O(M^2)`$ monotone gates for all thresholds on a given list, by the recurrence for including or omitting its last bit. Even separate copies per correction and per input are polynomial. In particular no table with one entry per graph is hidden in the schedule.

Use the monotone circuit selected at the empty graph. Dualize it on the requirements, exchanging constants and exchanging AND with OR, so that the result is one when the selected circuit rejects the permissions. Substitution of the schedule gives a monotone graph circuit with only polynomial overhead. If this cover rejected every pure clique input, the result would accept all pure cliques and reject all complete balanced colourings. It matters that the **same** circuit was selected on these graph inputs. The circuit selected on other weights plays no role.

## The monotone estimate and parameters

For completeness take $`\ell=\lfloor\sqrt{k-1}/4\rfloor`$ and $`p=\lceil40\ell\ln t\rceil`$. As in the [seven-clique argument](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#the-fixed-seven-clique-estimate), approximate each gate by a union of clique terms of order at most $`\ell`$. On an AND take pairwise unions of vertex sets, dropping oversized terms. At OR take the union of the families. After either operation compress sunflowers of $p$ distinct sets of equal size to their core, using the empty term for constants one. The elementary sunflower bound there gives at most
```math
D=1+\sum_{j=2}^{\ell}j!(p-1)^j
    \le t^{(1/4+o(1))\ell}
```
terms, since $`p\ell=O(t^{1/4}\ln t)`$.

On a uniform pure $k$-clique, a false negative at a gate whose incoming approximations are large enough costs at most $`D^2(k/t)^{\ell+1}`$. A dropped union must be contained in the sampled clique. This uses the convention that one-vertex terms have already been made empty. On a uniformly permuted **balanced** colouring a false positive costs at most $`(2D+D^2)2^{-p}`$. Here independence of the petals would not hold. Reveal the core and then each petal, conditioning on all previously seen labels. If the core is rainbow, the probability of a collision among any still relevant pair in the current term is at most $`\lceil t/(k-1)\rceil/(t-p\ell)`$, by exposing one label at a time. A union bound on $`\binom{\ell}2`$ pairs leaves probability at least one half for success. Consequently the probability that every petal fails given a rainbow core is at most $`2^{-p}`$. There are at most $`2D+D^2`$ compressions per gate.

For size at most $`t^{\ell/8}`$ each summed error tends to zero, since $`k/t\le t^{-3/4}`$. Count each gate once, regardless of reuse. If the circuit separates, the output approximation is nonempty by the positive estimate. Each term, even the empty one, accepts the balanced negative with probability at least one half. This contradicts the second estimate. This argument takes the classical monotone approximation method as given and includes the weight conditioning to specify the exact hypotheses used in the projection.

For polynomial size choose $`t=\lceil(\ln v)^8\rceil`$. The graph lower bound beats every fixed polynomial in $v$, including the substitution. Reserving names costs $`O(v^2 tk)`$ positions, and the error in the two independent sets is $`O(v^2t^2)`$. The sufficient margin therefore holds when the stated rank bound fails with a sufficiently large absolute constant. For fixed $`\delta>0`$ choose $`t=\lfloor c_\delta\sqrt v\rfloor`$ with a small positive $`c_\delta`$. Then the margin holds throughout the claimed linear gap and $`t^{\ell/8}=n^{\Omega_\delta(n^{1/48})}`$. Polynomial substitution overhead does not affect this last order.

## Returning an actual proof to the positive input

We have forced acceptance of a pure clique, an unsatisfiable input $y$. The empty graph gives a satisfiable input $x$ with $`y\le x`$ and $`Lx=Ly`$. This already contradicts exact decision. For the second claim consider the actual syntax of the shared circuit.

In the upper monotone circuit take an accepting proof at $y$. The same choices work at $x$ since the raw permissions only increase and the signed signals agree. All these visited names are supported by $y$. Inside the arbitrary processing of the sketch choose a true proof at $x$. All names in that computation agree at $y$, down to the individual forms. Inside the XOR circuit it is necessary to switch supporters, as the constant sketch does not force the partial sums to agree.

Choose two more distinct triples untouched by the changes from $x$ to $y$, each having a permission one at $x$. There are plenty, for example among reserved names outside single program clauses. Use three disjoint changes from $x$. The first gives $y$. The next two separately require every clause on the respective triples. Every nonempty combination of these changes is an unsatisfiable input. This gives seven actual rows. For any two linear forms, the map from the three binary change bits to the two changes in their values has a nonzero kernel element. Thus **any** visited name inside any binary XOR expansion, including its literals and its complementary rail, is true at some one of the seven. Shared names may be continued just once by retaining any successful continuation. This proves the support claim.

The proof uses no bound on how the sketch values are processed, but does require the stated separation from the positive raw bits. Even an inexpensive nonlinear measurement can have different effects. If one is instead told the exact Hamming weight of the input, a polynomial monotone circuit on a fixed weight can supply every negative input by thresholding the others, as in the substitution. This would simulate any ordinary polynomial circuit separately on each such weight. We do not assume an ordinary polynomial SAT circuit exists.

## Actual dense checks

The [signed test](../experiments/two_independent_permission_sets_for_a_shared_linear_sketch.py) takes 25 binary checks on all 39,680 permissions of 32 names. One check is parity of the full input. The other 24 rows use seed 2. It uses ten candidates per batch, fewer than the general sufficient fourfold allowance, and checks that all representatives work at the chosen fixed values. This is a finite test of the construction. There is no small-order separation claim here.

The first two additions placed 24 and 18 diagonal columns. After restoring spanning, the set sizes were $`0,25`$ and then $`18,25`$. The ten switches each change between two and five clauses before the corrections. On the five-vertex graph all 1,024 masks were checked from the decoded required clauses by Z3 4.15.4, giving 958 satisfiable and 66 unsatisfiable. The program checks every SAT model, compares with direct three-colouring and verifies monotonicity on every immediate inclusion. All five pure four-cliques and 15 balanced colourings have exactly the sketch of the empty graph.

A triangular nonlinear computation of the checks selects one of two separate eight-permission disjunctions at each output position. Both options are necessary conditions on SAT. Each selector is tested in both states, changing the overall verdict on inputs with an erased triple. The parity circuit shares intermediate sums. With both rails, 2,016,675 binary gates are reachable. The union over true continuations at the empty graph visits 891,638 names including sources. Five members of the supplied seven negatives are necessary and sufficient for this union, by all subsets. The replay also forces the first parity on **every** proof. Each of its XOR proofs visits every signed input position, so no one negative could support any of them. The old [affine eliminator control](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#shared-gates-on-the-full-permission-input) allows arbitrary interactions inside its layout. It has no corresponding large common-fibre guarantee on an arbitrary choice of projected bits.

## Previous bounds and limits

Search terms included sparse orientation, negation width, local oracles, monotone circuits with parity preprocessing, linear sketches, matroid partition and monotone simulation at fixed weight. [Jukna and Lingas, STACS 2019, Theorems 1.6 and 1.8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf#page=5) treat negation widths measured through the circuit's terms for prime implicants. A full-input parity used on every proof can require literals of every zero input. [Koroth and Sarma, version 1, Theorem 1](https://arxiv.org/pdf/1404.7443v1#page=3) trade off depth and orientation weight on CLIQUE. A dense linear sum can have orientation weight equal to the whole length at rank one. [Kardeş, Theorem 1.1](https://arxiv.org/pdf/2612.00464#page=2) and the [earlier SAT application](a-literal-and-size-audit-of-the-affine-sat-decision-lower.md) concern a count of negations. We do not charge the sketch processors by their negations.

We grant the classical [matroid partition theorem of Edmonds, Theorem 1, p. 69](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf) and use the direct-sum proof here to track the actual switch changes. The [earlier clique comparison](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#the-fixed-seven-clique-estimate) applies after fixing one sketch value. The new work is to hold it fixed on both graph layers and the top, and account for the original signed gates. Priority remains open.

[TwoIndependentBuffersForASATSketch](../lean/TwoIndependentBuffersForASATSketch.lean) proves the simultaneous splitting lemma, preservation of old positions and the final numerical implication from the stated counts. The freezing procedure, monotone approximation and support lift remain handwritten. The clean check used Lean 4.19.0 at trust zero with only `propext`, `Classical.choice` and `Quot.sound` reported. The [earlier supported proof lemmas](../lean/TwoTestsForSupportingACertificate.lean) distinguish preservation of a proof from mere preservation of a Boolean output.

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
git archive 6a68be5f285b7de0b5d4b57391c9b47367a929c2 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in TwoIndependentBuffersForASATSketch
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in two_independent_permission_sets_for_a_shared_linear_sketch
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
