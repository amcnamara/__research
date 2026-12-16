# When every propagation repair has to give a whole SAT witness

For [the single prohibition](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md), suppose we try to **repair** the assignments we would lose. A fixed overwrite witnessed by unit propagation gives a particularly simple polynomial check. Even letting the procedure pick the two positions, the pattern and the overwrite does not make a bounded repair sufficient.

From an arbitrary proper 3-CNF $G$ construct a live call whenever $G$ is satisfiable. There are $N$ active positions. **Any one propagation-redundancy witness on any eligible pair gives a satisfying assignment of $G$ by at most four tests.** It writes at least $`N-2`$ active positions, including the two queried ones. Both bounds on the number written, $`N-2`$ in total and $`N-4`$ outside the query, are attained at a live call. There is also a polynomial algorithm selecting a safe prohibition on this entire family, using just affine consequences of the clauses. It can do so without a repair certificate.

This tests one calculation on the decoded Boolean clauses and the history, before learning any other clauses. It leaves the [FIND obligation](../OBLIGATIONS.md) open. An algorithm can use the print itself, any earlier words it pays for, other inferences, or an entire preprocessing procedure.

## The two candidate rules

Let $`\Gamma=F\land A`$ be the current matrix of Boolean target clauses and binary prohibitions. Use the public recovery of the [programmed strip](programming-one-strip-of-disjoint-ternary-requests.md) and the pair table of the first link. The size of this input and the cost of recovery are polynomial in the original encoding. The new procedures have access to no private names and can ignore the earlier words. An unanswered call means the procedure is incomplete.

For a proposed pattern $\alpha$ on an eligible pair, write $C$ for the binary clause excluding it. A propagation-redundancy (PR) witness is a partial assignment $\tau$ making $C$ true such that

```math
              \Gamma|_{\alpha}\ \vdash_1\ \Gamma|_{\tau}.
```

Restriction deletes satisfied clauses and falsified literals. For each residual clause on the right, falsify all its literals in the left formula. Unit propagation must give a contradiction. This is reverse unit propagation (RUP). See [Buss and Thapen, Definitions 1.12 and 3.9](https://arxiv.org/pdf/1909.00520) for the test and its discrepancy $`|\mathrm{dom}\tau\setminus\mathrm{dom}\alpha|`$. A genuine solution disagreeing with $\alpha$ is preserved. One agreeing with it satisfies every residual on the right by soundness, so overwriting its bits with $\tau$ works. For fixed discrepancy cap $k$, enumerating all supports and assignments costs at most $`O(H^{2+k}2^{k+2})`$ trials, each a polynomial propagation check on the clauses on $H$ positions. This covers partial domains too. The code `try_overwrites` implements that rule.

[Heule, Kiesl, Seidl and Biere, Theorem 1](https://www.cs.cmu.edu/~mheule/publications/PRune.pdf#page=4) prove NP-completeness for a **specified** clause by guarding every row with a fresh literal. There the choice of a different clause could bypass the test. Here the algorithm controls the entire binary question, and success is only required on live instances. [PReLearn](https://link.springer.com/article/10.1007/s10817-023-09681-3) motivates short PR clauses in actual preprocessing. A sequence of such additions can change later tests. The discrepancy simulation of Buss and Thapen, Theorem 3.10, also concerns sequences. No bound on such sequences is claimed here.

The alternative `choose` groups rows with exactly the same scope and computes all binary-field affine equations valid on each resulting table of arity at most three. Reduce single-bit forms by Gaussian elimination on the union. A constant reduced form on an eligible endpoint gives a value to forbid, with any second bit. Equal nonconstant parts on two endpoints give a forbidden parity. Either decision removes a pattern with no genuine witness. In fact these are all possible missing pairs in the nonempty affine relaxation, since two distinct nonzero reduced linear parts are independent over the binary field. If the system is inconsistent or every eligible projection fills the plane, the code declines. Enumeration on each small table costs constant work. Row reduction and all pair tests use polynomial time on all inputs. The `as_given` callback takes the public arguments of `on_print`, reads the program and decodes the signed history.

## A legal history

Use two types of fixed blocks in [the construction](../experiments/choosing_a_pair_without_finding_a_propagation_witness.py). A triple represents a parity check through its four forbidden patterns. Initially all parities are zero. Each block has five distinguished positions, the first four shared **across the whole construction**. Call them hubs. All other positions are private to the block.

| Block | Positions | Triples | Linear property |
|---|---:|---:|---|
| Fixed | 80 | 80 | Full rank |
| Free | 60 | 55 | Full rank after dropping the five distinguished columns |

Make two fixed blocks whose fifth positions are $`a,b`$. For each variable of $G$ use the fifth position of a free block as its master bit. For each occurrence of a master $x$, use two more free blocks with fifth positions $`y,z`$ and two more fixed ones with fifth positions $`p,q`$. Impose

```math
                x+y+p=0,\qquad y+z+q=0 \pmod 2.
```

Write each source clause on its three occurrence positions $z$ with the original signs. Consequently every assignment to the masters has exactly one extension through all parity checks, with $`z=x`$. The remaining clauses test precisely $G$. Next complement the coordinate $b$ everywhere, so $`a=0`$ and $`b=1`$ in this representation. Optionally complement every active coordinate as well. Only the opposite values at the two distinguished positions matter for the history.

Set $H$ to the least integer of the form $`2s^2`$ at least the active count $N$ and the number of clauses. This is linear in the original size plus one. Use unused positions as dummies and pad the matrix with tautologies as in the program. Drop tautologies for the PR test. For each dummy $w$ append in turn

```math
              \neg w\lor a,\qquad \neg w\lor b .
```

Then append $`\neg a\lor\neg b`$. Setting all dummies zero preserves every genuine master solution at each step. At the end the history forces every dummy zero. All active pairs except $`\{a,b\}`$ remain full in the relaxed set $A$. No other pair is full.

Before that final step, every active pair is full. Each pending dummy-to-key pair is full until its clause is appended. To see this, set the other dummies zero and the other key to one. Each dummy has full projections with all $`N-2`$ nonkey active positions. Thus every chosen pair survives logarithmic peeling at the time of use for sufficiently large inputs. Even after fixing any full pair pattern anywhere in this history, the nonkey active coordinates outside it are completely free in $A$, giving at least $`2^{N-4}`$ distinct earlier vectors. This meets every fixed polynomial list threshold asymptotically. The release construction lifts all such vectors on demand. One can enlarge the input by unused masters to meet any fixed finite threshold. This is a reachable history, without requiring any particular deterministic policy to choose it.

The affine rule reads full parity blocks directly. For instance the hubs are fixed, and two hubs form an eligible pair. This still works with unknown permutation of the Boolean coordinates. No decision on $G$ is required.

## What unit propagation cannot exclude

The following facts about each of the two explicit blocks are finite premises verified by [the checks](../experiments/checking_a_safe_exclusion_on_all_eligible_pairs.py).

* The incidence graph of positions and triples has girth at least ten. The five distinguished positions have pairwise incidence distance at least six.
* Join two positions if they share a triple. Deleting any three vertices of this primal graph leaves a connected graph, retaining an edge between two survivors even when the third position of that triple was deleted.

View the history temporarily by setting the dummies zero and identifying $a$ with the complement of $b$. Call the merged site $c$. This is an additional restriction on the relaxed set used only for constructing partial assignments. Each active triple contains three different sites. The incidence graph after this identification still has girth at least ten, counting each parity scope as one triple. Indeed a simple cycle passing through a block from one distinguished site to another uses at least three triples there. Two such traversals already cost six. With one traversal the remaining route would need two sites of that block incident to external rows, whereas only the fifth site can be so incident. With none, the external parity rows are disjoint stars of length-two arms after ignoring private leaves. A cycle meeting an occurrence clause must use at least two such arms and one clause. Cycles within one block have the checked girth.

Take any proposed eligible pattern $\alpha$. It pins two different merged sites. Put these in $S$, adjoining the third site of the unique triple containing both if it exists. Fix that site to any value satisfying the triple, possible for either parity or an ordinary clause. No other triple meets $S$ more than once.

**Local freedom.** Pick any triple $e$ outside $S$, with any satisfying values agreeing on the intersection. There is a partial assignment containing these values and the fixed $S$ values that is stable under unit propagation. For an XOR triple this allows us to toggle any two exterior entries together.

Start with the chosen triples and any isolated pinned sites. Repeatedly add a fresh triple meeting at least two assigned sites. It cannot meet a connected component twice, since that would close a cycle with at most four triples. To check the count inductively, the number of initial triples plus the number of components minus one is at most three. Every step merges at least two components. Nor can a fresh triple meet three components. This could only happen initially with two isolated pins and $e$, and a triple containing both pins was already included if present. Each step therefore supplies exactly one new site. Give it a value satisfying the added triple. The process stops with every other triple meeting at most one assigned site. One can start from $S$ alone too.

Lift back to the original coordinates, assigning both complementary keys if $c$ has a value and neither otherwise. Set all dummies to zero. Every clause is then satisfied or has at least two unset literals. Call this a stable view. No subset of its assignments refutes the clauses by unit propagation, since every forced literal would itself be in the view. In particular even a false trial on an eligible pair cannot be rejected by plain unit propagation here.

## Why a witness writes almost everything

For any stable view agreeing with $\alpha$, overwrite by $\tau$. Each clause whose remaining positions are present in the view must be satisfied. Otherwise its residual is falsified in the original view, contradicting its RUP check. This argument even works with the old pins available as assumptions during each RUP test.

Delete the original positions lying over $S$ from the unmerged primal graph on XOR triples. These deletions remove at most three vertices per block, since $a$ and $b$ are in different blocks. A hub survives and connects every block. Thus the exterior is connected. On every exterior edge the two endpoints have the **same write status**. Take the two local views on its triple differing in precisely these two entries on the triple. If only one were written, the two outputs would have opposite parity. Both must satisfy the check.

At least one pinned bit changes since $\tau$ satisfies $C$. It occurs in a block check with both other sites outside $S$. Indeed its degree in the block is at least four by connectivity under deletions, and at most one incident triple meets another site of $S$. If neither exterior site were written, the fixed change alone would violate parity in a local view. So at least one exterior position is written. Connectivity now forces every exterior position to be written.

For the stated PR test, **both pinned bits are written**. For either omitted one, again take an incident XOR check with the other two sites exterior. Substitution of the two written bits leaves a unit on the omitted bit. It cannot be RUP in $`\Gamma|_{\alpha}`$, which does not even contain that variable and is consistent under propagation by the stable view. This last argument uses actual restriction on the left. With the stronger convention keeping $\alpha$ as assumptions, one can simply supply the two old values wherever omitted before recovery.

There were at most four original active positions over $S$, including both pins. Hence at most two active positions are unwritten. A view starting with $S$ and all dummies now covers every unwritten position, so its overwrite is a genuine solution by the residual argument. In particular no written dummy can be one. Trying the at most four possible active completions and setting dummies zero recovers such a solution and hence a master witness. This applies even if the proposed pattern was never realized in the true formula. An algorithm outputting an eligible prohibition **with this certificate** on every live member in polynomial time would thus solve SAT, by direct extraction on a single call with a fixed timeout and verification on dead inputs.

For sharpness, take any true assignment. Choose a triple through the key with value one. Use its other two positions for the query, with both of their true values inverted. The triple forces the key one by unit propagation, and the binary history forces the other key zero. Write the true assignment on all active positions except the keys. The only residuals are units on the keys and the unchanged history. They all pass RUP, and the pattern is excluded. This writes $`N-2`$ bits at discrepancy $`N-4`$. The argument needs a true assignment for this upper bound, whereas the affine choice needs none.

## Verification and limits

The [Lean source](../lean/PropagationOverwrite.lean) defines propagation proofs and stable partial assignments. `Stable.noProof` is axiom-free. `Certificate.transfer`, `onCheck`, `Edge.sync`, `forceExterior` and `recover` use only `propext`, `Classical.choice` and `Quot.sound`. They prove the covered-clause rule, parity propagation and recovery given the stated views, paths and coverage. The stronger assumption convention is allowed there. The construction of those views, connectivity, strict restriction argument, complexity and reduction are handwritten. The two block rank and graph checks are executable finite checks.

```sh
python3 -B experiments/checking_a_safe_exclusion_on_all_eligible_pairs.py
lean +leanprover/lean4:v4.19.0 -t0 -DwarningAsError=true lean/PropagationOverwrite.lean
```

The two blocks passed all 34,220 and 82,160 three-deletion checks and have incidence girth ten. With no masters, the two opposite sign choices have 156 active bits, 648 positions and 985 history clauses. The earlier Boolean sets are identical. The actual clauses are different and force opposite values on every active bit. On each sign all 48,356 pair trials survive unit propagation. The same affine selector on the two sets of rows returns different safe patterns on positions one and two. The sharp 154-bit witnesses pass direct PR checks. The merged-scope extension check enumerates 1,909,120 choices of pair and exterior triple. The stress test also embeds all eight forbidden triples on three masters and the same case minus one clause. These have zero and one true word respectively, but both admit an affine answer, illustrating why a returned prohibition alone cannot certify a live input.

On the old eight-position control, always banning `11` on the first pair loses a true instance while discrepancy zero suffices on both signs. On 1,000 small random matrices the affine test returned 326 choices, each checked against every assignment. These runs exercise the decoded matrices and chronology, without materializing the much larger programmed strips. The translation of the public callback uses the preceding acquisition argument.

The lower bound charges a single propagation witness on these clauses. In particular it places no limit on a computation that first reads global parity constraints, on arbitrary substitutions in place of partial assignments, or on a proof exploiting auxiliary positions of the printed strip. No unconditional complexity separation or independent priority claim follows.
