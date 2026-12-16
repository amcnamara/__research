# Adaptive parity questions with a shared monotone circuit at each answer

Fix the catalogue of $`n=8\binom v3`$ signed proper ternary clauses. A zero permission requires that clause. Read a permission vector by adaptive binary parity questions. At each leaf allow a different monotone AND/OR circuit with constants and access to **all raw permissions**. Count the largest individual monotone circuit as the leaf cost. It can share gates arbitrarily. There is no cost for assigning these circuits to leaves.

**Result.** Suppose the computation accepts every satisfiable input. For sufficiently large $v$ and polynomial leaf cost, each of the following conditions forces a satisfiable $x$ and a genuine unsatisfiable $`y\le x`$ accepted at the same leaf.

1. On the all-ones path alone, the queried parities have rank $`r\le (1/128-\delta)n`$ for fixed $`\delta>0`$. Then take $x$ to be all ones.
2. There are at most $`\lfloor v/6\rfloor`$ questions on each path, even allowing one question to ask **membership in an arbitrary binary affine subspace**. A negative answer on the selected path has a common violated equation at both inputs.
3. The binary parity tree has at most $`2^{v/12}`$ leaves. There is no bound here on the length of the path at all ones.

In particular an exact decision needs linear rank at the top in the parity model, linear depth in $v$ in the subspace model and exponentially many parity leaves in $v$. In each case the claim still holds for leaf cost $`n^{o(n^{1/54})}`$. The argument gives a fixed positive constant in the exponent for fixed gaps. Conditions 1 and 2 hold also for deterministic branching programs with shared continuations. Condition 3 counts leaves of the tree, **not** states of a shared program.

For tests expanded in the ordinary signed binary gates specified below, an actual proof at $x$ uses **at most seven unsatisfiable supporters in total**, including support for every internal gate it visits. This answers the [weak proof question](which-shared-gates-meet-every-accepting-proof.md) for the stated models. Arbitrary polynomial shared circuits remain open. The [fixed sketch bound](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md) has the larger leading constant $`7/16`$, but its positive input depends on the whole sketch. An adaptive computation can choose new questions on that input. Here the positive in the first result is specified *before* any questions.

The fixed positive has a limitation. A rank $`n/8`$ test of whether every all-positive clause is permitted contains the top. Every input passing it has the all-false assignment as a witness. A leaf there needs only the constant one. This is why the second argument leaves that path.

## Keeping a hard problem inside an arbitrary subspace through the top

Write $L$ for a matrix whose independent rows are the parities on the all-ones path. Work in deletion coordinates $`z=\mathbf 1-x`$. It suffices to keep $`Lz=0`$ at the two graph weights used in the fixed sketch bound. All inputs in that space follow the same path by induction on the queries. At every step we use the row asked on this very path.

Two obstacles arise. First, the **static clauses** of a reduction need corrections too. Second, even a low-rank system can leave large parts of a free catalogue unusable. We do not require a complete subcatalogue.

### Restoring the three literals

Take the union of two copies of the binary column matroid of $L$. Write $`R(U)`$ for the maximum number of positions of $U$ that can be divided into two independent sets. In particular $`R(U)\le 2r`$. This is ordinary [matroid partition](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf#page=3). Here is an elementary verification of the rank property needed. Work over a rational function field over the binary field and replace column $`c_i`$ by
```math
\begin{pmatrix} c_i\\ t_i c_i\end{pmatrix}
```
with independent indeterminates $`t_i`$. In a square minor expand along the upper rows. Each choice of the lower columns gives a different monomial, with coefficient the product of two binary minors. A set has full column rank exactly when it can be partitioned as stated. In one direction take the nonzero term of a nonzero minor. In the other choose the two witnessing row sets separately. Thus a strictly positive rank increment remains positive if the set to which the column is added shrinks.

Freeze $`v-d`$ variables, each to a specified value. The remaining $d$ are free. Let $U$ consist of all clauses made true by at least one frozen literal. For a signed clause $c$ on three free names, call it exceptional if
```math
R(U\cup\{c\})>R(U).
```
Restore the three free names of $c$ to the values making **all three literals true**. Fix the resulting partial assignment, with $`d-3`$ free names. Each exceptional preimage is identified by its clause since clearing those three positions recovers the old assignment. No two distinct restored clauses use the same triple, as all their signs agree with the new assignment. Hence, when clearing one such clause, every other one still has a true literal. It belonged to the safe set for that preimage. The clause being cleared therefore has positive rank increment even over *all the other restored clauses*. These charges are independent, so there are at most $`2r`$ at any restored assignment.

Average over all partial assignments with $d$ free names. The mean number of exceptional signed clauses is at most
```math
2r\,\frac{\binom v{d-3}2^{v-d+3}}{\binom vd 2^{v-d}}
=\binom d3\,\frac{16r}{\binom{v-d+3}3}.
```
For $`r\le(1/128-\delta)n`$ choose $`d=\lfloor\alpha v\rfloor`$ with fixed $`\alpha>0`$ small enough that $`1-128\delta\lt (1-\alpha)^3`$. The zero-rank case also works. For some partial assignment a positive fraction of the free triples have **all eight signs nonexceptional**. Denote their hypergraph by $H$.

Take disjoint independent sets $`A,B`$ in $U$ attaining $`R(U)`$. Move columns from $A$ to $B$ while they are outside the span of $B$. The sum of their sizes stays optimal. Now $B$ spans $A$. Each nonexceptional column lies in both spans, since otherwise it could be appended to one of the sides. This is the simultaneous choice we need. Running the two greedy independence tests just once in sequence need not attain the optimum.

### Using the available triples without a complete subcatalogue

For constants depending only on the density, $H$ can realize an arbitrary list of $`c d`$ proper ternary clauses for sufficiently small fixed $`c>0`$, even with large occurrence counts. Each clause can be separately optional. Equality constraints are always required.

To see this, suppose $H$ has at least $`\eta d^3`$ edges. Delete all edges containing a pair that occurs in fewer than $`\eta d`$ current edges, until no such positive count remains. Each pair is charged at most once, so some edges remain. Make the graph of pairs occurring in remaining triples on their incident vertices. It has minimum degree at least $`\eta d`$, and any adjacent pair has at least $`\eta d`$ choices of third vertex.

Restrict to a set $S$ on which removing fewer than $`\gamma d`$ vertices always leaves the pair graph connected. Here $`\gamma`$ is a sufficiently small positive constant. Start with the incident vertices. If such a removal disconnects the graph, take a smallest remaining component and repeat there. Each step at least halves the order. After $j$ steps the vertices retained have lost at most $`j\gamma d`$ neighbours each, since no retained vertex had an edge to the other components at that step. The same bound applies to lost third vertices for each retained pair. Choose an integer $J$ with $`2^{-J}\lt\eta/2`$ and take $`J\gamma\lt\eta/4`$. Reaching $J$ steps is impossible by minimum degree. At termination both minimum degree and pair completion count are at least $`\eta d/2`$.

Use disjoint fresh triples in $S$, one for each clause, giving each variable occurrence a new name. They can be chosen greedily since deleting fewer than $`\eta d/4`$ vertices leaves both an edge and a completion. For each old variable, link its occurrences successively into a path of equalities. When linking two prescribed names, avoid all other used vertices. As long as fewer than $`\min(\gamma,\eta/4)d`$ have been used, a shortest path exists and has bounded length. Indeed its vertices at spacing three have disjoint closed neighbourhoods, each of size at least $`\eta d/4`$. Fresh internal vertices carry extra copies. For each consecutive pair $`u,w`$ on the path, take a fresh completing vertex $p$. Require
```math
(\neg u\lor w\lor p),\quad(\neg u\lor w\lor\neg p),\quad
(u\lor\neg w\lor p),\quad(u\lor\neg w\lor\neg p).
```
This forces equality independently of $p$. The number of links is at most three times the starting clause count and each consumes boundedly many vertices, so a sufficiently small $c$ keeps the stated deletion margins throughout. Identical occurrences of a variable can now be read back consistently. All clauses use triples from $H$.

### Both graph layers at zero syndrome

Let $`t=\lfloor c' v^{4/9}\rfloor`$ for a small fixed $`c'>0`$ and $`k=\lfloor t^{1/4}\rfloor`$. Use $`k-1`$ colour bits per graph vertex. Require at least one by a ternary chain using fresh variables as in the [fixed sketch proof](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#programming-monotone-changes-with-prescribed-parity). For each pair of vertices and colour, forbid both endpoint bits by a binary clause padded both ways with a third fresh variable. Both padded clauses are required exactly when the edge is present. Including all optional clauses costs $`O(t^2k)`$ clauses, within the embedding budget by choice of $`c'`$. Use the preceding construction to implement these clauses. The resulting program is satisfiable exactly for $`k-1`$ colourable graphs. At every edge the sets of true colours must be disjoint.

Write $`P(z)`$ for the set of program clauses required by the graph with edge vector $z$, **including** all static requirements. Let $`s(z)`$ be the sum of those columns of $L$. It is affine in $z$. All program clauses are free triples before insertion, whereas $`A,B`$ are safe and disjoint from the program. No pins are needed on the frozen variables. A colouring witness can assign them the chosen values and any subset of the two correction sets is then satisfied. Failure of the graph program already rules out a witness regardless of these variables.

At the weight $a$ of a pure $k$-clique, require a subset of $A$ representing $`s(z)`$. At the larger weight $b$ of a complete balanced $`k-1`$ partite graph, require all of $A$ and a subset of $B$ representing
```math
s(z)+\sum_{i\in A} L_i.
```
This is possible because the program columns lie in both spans and $B$ spans $A$. On each special layer these are affine representations. Below $a$ add no corrections, strictly between the two weights add precisely $A$, and above $b$ add both entire sets. Every deletion bit is a polynomial-size monotone function of edges. For an affine bit used just at one weight $w$, use the threshold of at least $w$ other edges to supply each complemented input on that weight. Intersect with overall weight at least $w$ and include every input of weight above $w$.

Thus both special layers really have zero syndrome. The empty graph of this construction **need not** have zero syndrome. Instead the original all-ones permission vector gives a positive at the chosen leaf above every layer input. If the monotone circuit there rejected all pure cliques, dualizing on deletions and composing the monotone substitutions would separate pure cliques from all complete balanced colourings. By the [balanced approximation estimate](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#the-monotone-estimate-and-parameters) this needs at least
```math
t^{\ell/8},\qquad \ell=\lfloor\sqrt{k-1}/4\rfloor,
```
which is $`n^{\Omega_\delta(n^{1/54})}`$ including polynomial overhead. Some unsatisfiable clique input is accepted at the same leaf as the all-ones vector.

## Leaving the easy branch of an adaptive computation

A subspace query is a conjunction of affine equations. The following procedure spends **one disjoint triple** per nonconstant query, even if it contains millions of equations. Work symbolically, maintaining a smaller unrestricted SAT catalogue. Every earlier pivot permission is an affine expression in its remaining bits. Every other permission involving a removed variable is one.

Substitute this representation into the next test. If every equation is constant, follow the forced answer. If some constant equation fails, we can use that failure immediately. Otherwise take one nonconstant equation and force it to **fail**. Pick any remaining permission with coefficient one there and solve for it. Make it the next pivot. Remove its three variable names and set every other remaining permission touching those names to one. Substitute back into the earlier pivots. The chosen equation can still be forced to fail since the pivot coefficient was one. No earlier condition changes. Each negative test has one fixed failing equation, though other equations of that test can vary.

There are at least $`v/2`$ variable names left on reaching a leaf. Satisfiability agrees exactly with the remaining catalogue, regardless of the pivot expressions. On each removed triple there is at most one compulsory clause, and the triples are disjoint. Now take the linear parts of **all** pivot expressions as a sketch on the remaining catalogue. Its rank is at most $`v/6`$, negligible compared with the cubic remaining permission count. Restrict to the common values taken at the remaining all-ones input. With each pivot set to this fixed constant the selected monotone circuit is still monotone on the remaining permissions. The first argument supplies an accepted unsatisfiable input below that all-ones input with exactly these pivot values. Both lift to the original leaf in the required order, proving condition 2.

For condition 3, prune the binary parity tree by ordinary balancing. In a tree with $m$ leaves, $`m\ge 2`$, descend into the larger child until its leaf count first drops to at most $`2m/3`$. It has more than $`m/3`$ leaves. Reaching this subtree is one affine subspace test, the conjunction of path equations. On success continue inside it. On failure replace its parent by its sibling in the current tree. This preserves the original reached leaf on the failure branch and leaves fewer than $`2m/3`$ leaves. Repeat on both branches. The new subspace depth is at most $`\lceil\log_{3/2}m\rceil`$, at most $`\lfloor v/6\rfloor`$ under condition 3 for sufficiently large $v$. Treat inconsistent path equations as the constant false test. The two inputs obtained agree on the original parity path since the procedure preserves leaf identity.

## Returning to individual gates

Use Shannon selection by binary AND and OR, with the test and its complement computed by dual rails. Realize a subspace test by AND of individual affine equations with a dual OR of the violations. Inside parity evaluations use any shared binary XOR networks on raw bits and constants, expanded into signed AND and OR gates. Each such gate depends on at most two incoming affine forms. This syntax matters. An arbitrary implementation of the same decision function could add other proof obligations.

On the common path pick the successful branch. Use the same violated equation for any negative subspace test, or all equations for a positive one. Thus every visited test and selector name above the XORs can use $y$. In the monotone leaf take the very same proof as at $y$, which works at $x$ since $`y\le x`$. For three disjoint changes from $x$ take the change to $y$ and two further deletions of all eight permissions on separate unused triples. Such triples exist among the surviving free names since the graph program uses only linearly many triples there and the correction sets touch frozen variables. Each of the seven nonempty combinations is unsatisfiable. For any two affine forms some nonzero combination preserves them both by rank. Hence all visited names in the parity evaluations have support, though the supporting row can vary. Reusing a shared name needs only one true continuation.

The same argument allows a final parity path of rank at most a sufficiently small constant times the remaining permission count **after** a shallow subspace computation. Follow that parity path at the residual all-ones input with its pivot values, and include its restricted parity rows together with the pivot expressions. Their combined rank must meet condition 1 on the remaining catalogue. This does not license arbitrary interleavings of the two budgets.

## Checks and scope

The [signed replay](../experiments/charging_the_all_true_restorations_of_free_sat_clauses.py) first considers all 60 partial assignments with four free variables out of six on each of twelve maps of rank at most three. It enumerates the attainable pairs of spans. Among 23,040 free signed positions, 1,109 increased union rank. A single greedy allocation lost size on 60 of the 720 tests. At most three simultaneous charges occurred, all checked for a partition into two independent sets.

On 40 variables there are 79,040 permissions. The first test is the all-false shortcut of rank 9,880. The all-ones vector goes directly to its correct leaf. On a different branch the first three tests fail, using one positive pivot clause on each of three disjoint triples. The second test uses parity of the *entire* input. A fourth test requires eight simultaneous answers. Along the selected path variable 10 supplies a true literal for both correction sets of nine positions each. The usable free triples are exactly the 1,000 tripartite ones among $`\binom{30}3=4060`$. In particular they do not contain even the complete three-uniform hypergraph on four names. Right endpoints of an edge constraint use colour copies in the next class, linked by padded equalities.

For five vertices, all 1,024 graph instances were read back using the original signed indices and checked against direct three-colourability by Z3 4.15.4, giving 958 satisfiable and 66 unsatisfiable. All immediate inclusions are monotone on requirements. All five pure four-cliques and 15 balanced colourings took the same test outcomes $`0,0,0,1`$ as the positive having just the three pivots compulsory. In contrast the empty graph already has nonzero residual syndrome. Each of the four leaves other than the all-false shortcut was reached at a separate rejecting control. In the expansion with 1,643,358 reachable binary gates, 887,755 names were visited when retaining all true OR choices at the positive. Among the seven provided negatives, two sufficed and one failed. Every proof in this implementation visits a literal of each permission through the full parity test, so no single negative anywhere can suffice. In an earlier control ignoring names outside the residual catalogue, changing only unused permissions could already support a trace. The complete parity distinguishes that shortcut.

The [Lean check](../lean/RestoringFreeClausesToAnAssignment.lean) proves the surviving-literal fact, simultaneous rank charge and fibre count, given the rank increment implication and rank cap. It does not formalize the matroid representation, the density argument, the graph reduction or the balancing proof. Clean replay at Lean 4.19.0 and trust zero reported only `propext`, `Classical.choice` and `Quot.sound`.

Searches included parity decision trees with monotone leaves, subspace queries, lifting by stifling, affine sketches, matroid union, and lower bounds for monotone circuits with parity preprocessing. [Chattopadhyay, Mande, Sanyal and Sherif, version 1, Theorems 1.2–1.4](https://arxiv.org/pdf/2211.17214v1#page=2) give parity size and parity and subspace depth bounds for composition with stifled gadgets. We grant those bounds and the ordinary balancing step. A leaf here can still perform a large calculation on the raw input. A pivot argument that simply leaves one bit unmeasured would allow the leaf to read it. Keeping a whole monotone lower bound inside the leaf while preserving solved pivot values is essential. The [previous rank comparison](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md) grants the monotone estimate and the two-weight correction schedule. Priority for the additional restriction argument remains open. This is a model-specific change to the support test, with no change to the [unrestricted SIZE obligation](../OBLIGATIONS.md) or the conditional objective.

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
git archive a1a97617216f75d3ea3737d43c97e9ee14727225 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in RestoringFreeClausesToAnAssignment
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in charging_the_all_true_restorations_of_free_sat_clauses
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
