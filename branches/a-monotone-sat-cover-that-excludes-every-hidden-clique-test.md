# A monotone SAT cover that excludes every hidden clique test

The information bounds on choosing supported signals have a **semantic obstruction**. For every sufficiently large proper SAT catalogue there is a single incorrect cover $J$ with the following properties.

* Its Boolean function is monotone in the permissions and computable in deterministic polynomial time. Its circuit may use both signs. It accepts every satisfiable input.
* There is a polynomial circuit for $J$ on which **two fixed genuine negatives support every accepting proof at every positive**. One common negative cannot suffice at any minimal positive, even after arbitrary changes of layout.
* Nevertheless, on the [complete and thinned graph samples](the-cost-of-a-minimum-cover-on-the-colour-graphs-of-the-lower-bound.md#the-two-laws-and-the-original-names), **every** polynomial circuit computing $J$ pays the full earlier information bounds for choosing a successful monotone restriction. This holds even for any polynomial circuit computing a pointwise smaller cover. One may hide the graph programme by a signed renaming of the SAT variables.

Thus minimizing the circuit or changing the layout cannot by itself make that choice inexpensive. This differs from the [two minimum layouts](two-minimum-circuits-with-opposite-costs-for-choosing-supported-signals.md) where the other circuit needed no information. It is consistent with the [exact decision threshold](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md). The example supplies actual supported proofs. It does not establish [SIZE](../OBLIGATIONS.md).

## A single necessary condition on the original signed clauses

Use $v$ variables and $`n=8\binom v3`$ bits. Zero requires the indicated signed clause. Give each triple with at least one required sign a table of assignments satisfying all its required clauses. Keep deleting local assignments that have no agreeing extension in some other table on the common variables. Iterate until stable. Reject on an empty table. Also reject if the binary affine hulls of all remaining tables are jointly inconsistent. These computations take polynomial time by table scans and Gaussian elimination. Adding requirements can only add tables and shrink previous ones, as follows by induction on the deletion rounds. Every global solution survives.

Make the conflict graph $G$ on the surviving assignments. Vertices are the table and its local assignment. Join two vertices that assign different bits anywhere they overlap. Each table is a clique. With $m$ tables put
```math
D=m-\vartheta(G).
```
Here use the [vector programme of Feige and Ofek, version 1, section 3](https://arxiv.org/pdf/cs/0603084v1#page=6). There is a unit handle $e$ and a vector $`u_a`$ per vertex. Adjacent vertices get orthogonal vectors. The objective maximizes
```math
\sum_a\langle e,u_a\rangle,\qquad
\langle e,u_a\rangle=\lVert u_a\rVert^2.
```
A satisfying assignment gives one handle per table at the compatible vertices and zeros elsewhere. Each table contributes at most one by orthogonality. Hence $`D\ge0`$, with equality on satisfiable inputs. Each new table increases the optimum by at most one. Deleted assignments can be put back with vector zero. Thus $D$ cannot decrease when requiring more signs.

Use [Grötschel, Lovász and Schrijver, Algorithm 6.3, pages 347–348](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1984b.pdf#page=23) with unit weights to compute a rational $u$ within $`\varepsilon`$ of the optimum, evaluating graphs of size at most one directly. Make the following adjustment in the spirit of [Tardos, page 142](https://www.cs.cornell.edu/~eva/Gap.Between.Monotone.NonMonotone.Circuit.Complexity.is.Exponential.pdf#page=2). Let $b$ be the number of required clauses before grouping into tables. Accept exactly when the preceding checks pass and
```math
m-u+3\varepsilon b \lt 8\varepsilon(n+1),
\qquad
\varepsilon=\frac{1}{16(n+1)(11v^3)^2}.
```
Requiring another clause adds at least $`3\varepsilon`$ in the correction, more than the possible $`2\varepsilon`$ error in the comparison. This gives monotonicity even when the number of active triples is unchanged. Every surviving input with $`D=0`$ passes and every input with $`D\ge(11v^3)^{-2}`$ fails. In applying the [formal rounding lemmas](../lean/TheCostOfAHiddenConflictCliqueInTheConsistencyGraph.lean), use the shifted estimate $`u+b-m`$ and the shifted optimum $`\vartheta(G)+b-m`$, so that their baseline is $b$. Approximation to inverse polynomial precision suffices. No exact theta comparison is assumed.

## A hidden conflict clique forces a deficit

Use the [colour programme](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#a-common-distribution-on-actual-sat-inputs) on $k$ vertices, $`k=q+1`$, $`q\ge3`$. Each vertex must use at least one of $q$ colour literals. Its ternary chain has $`q-2`$ clauses. Each colour occurs once and every auxiliary occurs in both signs once each. Each pair of vertices has a conflict for each common colour, padded by requiring both signs of a third variable. The certificate survives arbitrary variable renamings, consistent sign switches and additional required clauses. In fact it suffices that there is a table ruling out both literals true for each conflict, even when it obtained this property by propagation. None of these names, partitions or certificates are input to the decision procedure.

Suppose all tables survive. Fix an optimal solution, which exists by compactness, and put $`r=\sqrt D`$. It suffices to consider $`r\le1`$. For each table the squared distance of its vector sum from $e$ is one minus its contribution, hence at most $`r^2`$. Use the sum of vectors of the assignments satisfying a literal as its local vector. Its mass is the inner product with $e$, also its squared norm, at most one. Fix one reference occurrence per variable for both signs.

The two local vectors of a literal in two tables differ by at most $`2r`$ in norm. Indeed the difference is orthogonal to the difference for its complement, since disagreeing assignments have orthogonal vectors even across tables. The full table sums are within $`2r`$ of each other. Thus the two masses also differ by at most $`2r`$.

In each chain clause the sum of the three reference masses is at least $`1-D-6r\ge1-7r`$. The complementary auxiliary masses sum to at most one. Summing the chains shows that the total reference mass $T$ of all colour literals obeys
```math
T\ge k-7kqr.
```
At a pair conflict the two local vectors in its table are orthogonal. Moving to both references gives inner product at most $`4r`$ by Cauchy–Schwarz. For a single colour let $s$ be the sum of the $k$ reference vectors $`p_i`$ and let $`A=\langle e,s\rangle`$. Then
```math
A^2\le\lVert s\rVert^2\le A+4k^2r,\qquad
A\le1+4k^2r.
```
The second inequality follows from $`A-1\le A^2-A`$. Summing over colours gives $`T\le q(1+4k^2r)`$. Since $`k=q+1\le v`$, this forces $`1\le11v^3r`$, proving the required gap. The argument already applies to one clique in one block even if all other blocks have changed.

### The affine control also gets caught

In the [adaptive rank programme](one-ordered-pair-after-a-parity-sketch-and-adaptive-monotone-questions.md#simultaneous-safe-sets), the pad table admits only the specified word. Every data pin is then enforced by the agreement checks. On a present column a required representative has its two companion literals pinned false. Its switch must be true, so the conditional clause forces the linear output to zero. This is visible in the local tables without knowing which clauses were chosen as representatives. The affine hulls also satisfy every displayed parity, copy and terminal constraint, since the corresponding table already does. Unrequired switches can be set false in the programme, and the safe corrections add no demand on its terminals. The negative instances of this programme therefore fail one of the first two checks. This comparison requires the specified programme with its pins.

## Why all layouts retain the information bound

Let $K$ be any cover with $`K\le J`$, and $H$ an allowed condition. Give the proponent even an arbitrary polynomial monotone circuit $`M_H`$ such that
```math
M_H(z)\le K(z)\qquad(z\in H).
```
This includes the [choice from supported gates](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit) for any polynomial signed implementation of $K$, by [`Reduced.value`](../lean/UsingConstantSupportedGatesOnOneCell.lean). It would also allow holding a signal that is merely true throughout $H$. There is no restriction on how much computation selects the monotone circuit. Charge the information about $X$ in the choice, including the circuit index if it varies at fixed $H$.

On the complete graph law the [argument for a modular equality and a long polynomial](one-zero-sum-change-for-a-modular-test-and-a-long-polynomial.md) uses the absence of an ordered pair only at one step. On the small subgroup event it empties blocks and inserts pure cliques in some of the empty blocks, preserving the condition. Each resulting negative is in $H$ and fails $J$ by the deficit bound. Hence $`M_H`$ must be zero there, which is precisely the implication used. Its monotonicity gives the same zero on the full insertion. The identical replacement works for the [thinned law and arbitrary accepted residues](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md#inserting-the-forbidden-graphs). Fixing other blocks or taking several clique insertions simultaneously does not affect rejection. The high-rank and rare-event estimates in both arguments are unchanged.

In particular take $`t=\lceil(\ln v)^8\rceil`$, $`q=\lfloor t^{1/4}\rfloor-1`$ and $`B=8\lfloor(v-6)/(16tq)\rfloor`$. In the complete law, take $H$ inside a system of equalities in a finite abelian group of exponent dividing $`h\ge2`$, with a relative nonzero polynomial certificate at each point, of degree at most $d$ over any field. Under the earlier hypothesis $`1+d\le B/(256h)`$, for every fixed choice at sufficiently large $v$,
```math
\Pr[X\in H,\ M_H(X)=1]\le
\exp\left(-\frac{B}{10240h\ln(2h)q}\right).
```
This includes ordinary binary affine conditions. For the thinned law keep the parameters and ranges of the [general residue bound](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md#model-and-result), including the [improved degree allowance](one-zero-sum-change-for-a-modular-test-and-a-long-polynomial.md). Its $`e^{-\delta j}`$ bound holds. The same lower bounds on mutual information follow by taking independent marginals and then grouping by the success event. All fixed variable renamings and sign switches merely permute the permission coordinates for this argument. We have **no** claim about an encoding that hides the conflicts from these checks.

Even the hypothesis that the original candidate is wrong cannot remove this obstruction. The next calculation supplies the wrong answer and a supported proof simultaneously.

## Two fixed negatives suffice, and one can never work at the minima

Call a formula linear here if each pair of distinct required clauses shares at most one variable. In particular there is only one clause per active triple. Every linear input passes $J$. All seven allowed assignments per triple survive agreement on one bit. They have full affine hull. In the vector test take mutually orthonormal vectors $e$ and $`e_i`$ for the variable indices $i$. In each clause use the four assignments satisfying an odd number of its literals. For each such assignment $a$ on its triple $R$ use
```math
u_a=\frac14\left(e+\sum_{i\in R}(2a_i-1)e_i\right).
```
Give the other options zero. The inner product with $e$ is the squared norm. Distinct retained options on one triple differ in exactly two positions. On distinct triples an inconsistency gives one shared variable with opposite signs. Both cases give inner product zero. Each triple contributes one. This is the free-variable case of [Feige and Ofek, Lemma 2.5 and the construction in section 3](https://arxiv.org/pdf/cs/0603084v1#page=5).

For instance take the 63 nonzero binary six-vectors as variable indices and the 651 triples $`\{a,b,a+b\}`$ with distinct nonzero $`a,b`$. Every pair occurs once. Put one independent random sign pattern on each triple. The expected number of satisfying assignments is $`2^{63}(7/8)^{651}\lt1`$. Thus some fixed linear negative $y$ is accepted. Keep this word on those variables at all larger lengths by requiring nothing else. Its bitwise permission complement $`\bar y`$ is a genuine negative too, since it requires all signs on an unused triple.

In **any** signed implementation accepting $y$, compute the equality test for $y$ once. Feed the OR of that test and each raw literal into all its former uses. Feed the test in place of a false constant. Leave the true constant alone. This costs at most $`3n-1`$ extra binary gates. The new computation agrees with the old away from $y$, and every modified gate is true at $y$, including the output. Equality-test gates are all true there. Each raw literal is true at $y$ or $`\bar y`$. This proves simultaneous support of every accepting proof, including all shared names. It also applies to any other wrong cover if it has an accepted negative with an unsatisfiable permission complement.

For the converse, a minimal positive $x$ has exactly the permissions of the corners falsified by a fixed assignment. Indeed every satisfying assignment needs these permissions and every such list has one bit per triple. A genuine negative $z$ must miss some one of these bits, say $i$. The coordinatewise meet $`x\land z`$ requires every clause satisfied by the assignment and also requires the clause at $i$.

Place the four-vertex three-colour contradiction on twelve variables. Colour the four vertices with three colours, repeating one colour twice. Set one bit per vertex, so only one pair conflict fails. Exactly **one** of its two padded clauses fails. By permuting the variables send this clause to the triple at $i$. Switch variable signs consistently to give the values of the assignment for $x$. The failing clause then has the required signs, because it must be false there. All other clauses are satisfied by that assignment. So $`x\land z`$ requires this entire hidden clique and fails $J$.

If one $z$ supported a proof at $x$, every visited source would agree at the meet. Induction up the proof makes $`K(x\land z)=1`$, impossible for $`K\le J`$. Thus for this implementation of $J$ the minimum is exactly two at every minimal positive. This is a semantic lower bound on a **single** supporter even when the layout changes arbitrarily.

## What the example excludes

The cost lower bound does not rely on a particular choice of free gates. It holds for any monotone computation sound on the indicated condition. A rule using a cheaper family of conditions for **all** polynomial signed covers on these samples is impossible. The two genuine negatives are useful outside that rule. A restriction to candidates blocking every proof, or a proof requiring new negative inputs, remains distinct.

There is also a direct change to the unrestricted question. Replace the negative set by only those unsatisfiable inputs accepted by $J$. If a circuit separates SAT from this subset, AND its answer with $J$ to recover ordinary decision with polynomial overhead. The converse is immediate. By the [two-output conversion](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md), the corresponding weak proof test on that promise suffices for SIZE. The explicit negative trials of the graph arguments and the pinned rank programme are all gone on this promise. A recovery needs new negatives passing $J$, or another reason to force a supported proof.

## Scope of the verification

[The executable test](../experiments/checking_the_unsatisfiable_inputs_available_to_the_monotone_choice.py) independently reads the signed catalogue positions. It implements local and affine checks. For theta it checks exact vector certificates and the premises of the column estimate. The polynomial approximation algorithm is used as a theorem.

* A 31-variable linear negative with 155 clauses passed the exact vector check at all 1,085 vertices and 83,041 conflict edges. A recursive split on required clauses and independent Z3 calls checked unsatisfiability, with the complement checked by Z3 as well.
* On the 113,520-bit rank test, of 216 representative triples, 84 failed locally, 51 more failed the affine test and the remaining 81 had actual assignments. Full SAT calls agreed. No representative choice was assumed by the two filters.
* Signed renamings at three through six colours were checked from 1,760 through 317,688 permissions. The bare cliques pass both earlier checks. Their chain and pair incidences give the deficit bound. In each example dropping the single mistaken clause permits a word, also after three sets of extra satisfied requirements. At twelve variables all 1,760 locations and sign patterns for this clause were checked, with the other signs free to move with the assignment. This accounts for 901,120 assignment and missing-triple pairs.

[The Lean vector bounds](../lean/TheCostOfAHiddenConflictCliqueInTheConsistencyGraph.lean) check agreement, the transfer of orthogonality to two reference occurrences, the column bound, the final loss from the two totals and the rounding inequalities. [The gate argument](../lean/ACommonPairAfterMaskingTheLiterals.lean) checks the masked recursion and common-input transfer. The assembly of the graph, its interpretation, the polarity switches, the application to the earlier information inequalities and the complexity counts remain handwritten. A clean archive at `81683f07e` passed these two modules with Lean 4.19.0, `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Dependencies were contained in `propext`, `Classical.choice` and `Quot.sound`. Compile the first four dependencies in the [earlier replay](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#scope-comparisons-and-checks) before the two new modules. Run `python3 -B experiments/checking_the_unsatisfiable_inputs_available_to_the_monotone_choice.py` with Z3.

Prior comparisons included the clique and colouring separation, the SAT conflict graph, SDP refutation of sparse formulas and the [existing selector obstruction](what-negative-gate-certificates-cost-on-cliques-and-colorings.md). Tardos gives the monotone rounding idea and Feige and Ofek the assignment graph and vectors. The needed comparison here is on the **whole signed permission space**, with hidden or augmented subformulas, a common supporting pair and the guarantee against all polynomial layouts. Independent priority for this combination is unassessed.
