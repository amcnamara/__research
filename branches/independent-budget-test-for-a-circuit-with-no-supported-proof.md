# Independent budget test for a circuit with no supported proof

December 16, 2026 · SIZE · r1873 reviewing r1859 · family 040

## Initial lock

My [question](../metrics/lean-search-benchmark/captures/separate-budgets-when-no-proof-is-supported.json) comes from [the shared budget assignment](../metrics/proof-reviews.md#shared-circuit-budgets). I know the two requested conclusions, the earlier local summaries on genuine negatives and visited signals, and the title of the proposed conversion. I have worked on witness extraction and support in other models. I did not author r1859. At this checkpoint I have not read the pinned conversion, its source comparisons or its implementation for the review. This is my independent argument to test before that comparison.

Let $P$ and $N$ be nonempty disjoint sets of bit strings of one width. Read all equations only on their union, where $f$ marks $P$. Fix separate upper bounds on binary AND gates, binary OR gates and output depth in a directed acyclic circuit. Literals of either sign and constants are free at depth zero. Wires can split arbitrarily. A proof on one positive visits the accepting output, both children of each visited AND and one true child of each visited OR. It is supported when each visited signal, sources included, is true somewhere on $N$. The witnessing negatives may differ.

I predict that admitting a circuit accepting all of $P$ with **no** supported proof at **any** positive is equivalent to admitting a decider with these three bounds. Moreover, for a prescribed cover table $J$ accepting some negative, I predict a simultaneous conversion to outputs $f$ and $`J\land\neg f`$ within the old depth and AND budgets and saving at least one OR. For total gate minima without a depth bound this would give exactly one more gate than the joint size of those two outputs.

## Independent construction

Call a signal live if it is true at some negative. A live AND has two live inputs, a live OR at least one. A correct cover is already a decider and its output alone rules out support. For an incorrect cover trace the live output backwards through **all live inputs**, stopping each edge at its first nonlive signal. Only an OR can be at that boundary. Mark each distinct reached OR with one nonlive input once. Include no OR reached solely through a nonlive signal. The threat is a shared descendant of an omitted and a retained input. Resynthesizing its two uses separately might exceed the budget.

Process the entire circuit once in topological order. Bypass each marked OR by its live input. Compute every other gate once using the transformed inputs. Record the transformed nonlive input of each bypass as a separate output. This recording costs a wire. In particular a modification to a shared descendant also affects its use in a recorded output.

1. Every transformed value is bounded by its original. At each negative all values are unchanged by induction, since each removed input was false there.
2. At every reached live signal the new value is true exactly when there is a supported proof there. One can choose the same witnessing true child on every visit to an OR. The selection can use the transformed values, so reconvergence is harmless. The root computes $`J\land\neg f`$.
3. Whenever all recorded outputs are false, the whole transformed circuit agrees with the original on that input. Check in topological order, including at each bypass. On every positive the root has changed, so the OR of the records computes $f$. In particular the list cannot be empty.
4. Let $d$ be the original depth. To a record whose original input has depth $h$ assign weight $`2^h`$. The sum of record weights is at most $`2^d`$. In the live trace starting at any node, sum over distinct boundary gates. The records below its two inputs have weight at most the sum of the two child capacities, using a whole child capacity for a nonlive input. Shared records only decrease the sum. This argument charges the original heights, so also works after bypass.
5. Combine the records by OR in at most depth $d$ including arrival times. Pair two of minimum height $h$ and use height $`h+1`$ for their result. If the minimum occurs once, the remaining weight and the capacity are multiples of $`2^{h+1}`$, so promoting it one level still fits. Repeat until one output remains. Equivalently use a binary prefix code. For $m$ bypasses there are exactly $`m-1`$ added ORs, with no duplicated subcomputation.

Conversely append one OR to any shared implementation of the two desired outputs. At a positive its only true child computes $f$, which has no negative witness. This gives the proposed reverse gate inequality. The new final OR may increase depth by one. The claim about fixed tables is a size identity.

The proof treats separate budgets as inequalities. It does not give an efficient way to recognize every live signal on an implicit SAT instance or a lower bound on unrestricted deciders. The next checks are the closest primary results, explicit counterexample searches on small promises and the gate construction in Lean.

## Primary comparisons frozen before opening the proposed conversion

I looked for gate errors on negative tests, supported accepting proof trees, removal of gates on partial Boolean functions, hazard derivatives and logic synthesis with nonuniform arrival times. Two results combine particularly closely.

**Gate errors.** Ján Pich's [Localizability of the approximation method, version 1, Definitions 1–4 and Proposition 1](https://arxiv.org/pdf/2212.09285v1#page=8) permits a commutative replacement per connective acting on input *functions*. Its proof covers a root disagreement by local errors on inputs already transformed. Grant this even for the given graph. Choose all Boolean functions as the model, keep AND and input negations exact, and at every binary OR with exactly one live input keep that input alone. Apply ordinary OR otherwise. Negatives are preserved, so the replacement detects the same live inputs as in the original circuit. The live output now tests support by induction. Thus at a positive there must be a local error and some omitted wire must be true. Each such wire is false throughout $N$.

Here the replacement is implemented by simply bypassing gates. The OR of $m$ omitted transformed wires costs $`m-1`$ gates, leaving a saving of one OR while retaining the transformed output. This short specialization plus the last join recovers the size comparison. It uses the error argument itself, independently of how a distance in that paper charges sources. Neither the [structured formulation nor the depth restriction in Definition 6](https://arxiv.org/pdf/2212.09285v1#page=17) bounds the aggregate arrival weight of these corrections by the original output capacity.

**Combining outputs.** Ulrich Brenner and Anna Hermann give [the delay theorem of Golumbic, version 1, Theorem 1](https://arxiv.org/pdf/2009.08844v1#page=2). With integer arrival times $`h_i`$, the optimal delay for binary OR on formal inputs is
```math
\left\lceil\log_2\left(\sum_i 2^{h_i}\right)\right\rceil .
```
The two-smallest merge above is available directly. Substituting actual wires preserves the upper bound. An optimality assertion for synthesizing an arbitrary function of dependent wires would require more.

**Test of the composition.** In [the direct test](../experiments/combining_gate_errors_at_the_original_depth.py) use fresh occurrences of $`L_0=a`$ and $`R_0=z`$, and form
```math
L_i=L_{i-1}\lor R_{i-1},\qquad R_i=L_{i-1}\land U_{i-1}.
```
Here $`U_j`$ is a balanced AND of $`2^j`$ variables of type $b$. Output $`L_4`$. Use fresh blocks in a formula, or share the prefix blocks of one list of variables of type $b$. One negative sets just the variables of type $a$ to one, the other just those of type $b$. Take as positives every word accepted with the leftmost $a$ zero. The live output has no supported proof there.

The complete truth tables give 23,291 positives on 16 inputs and 1,383 on 12 inputs with reuse. In **both** cases the all-gate replacement gives arrivals $`0,0,0,1,1,2,3`$ even *after* bypass. Each of the seven records is the sole true record on some positive. Every binary OR tree of those records must include all seven. Its weight is at least $`19>2^4`$, forcing delay at least five. Restricting the bypasses to the live trace gives arrivals $`0,1,2,3`$, weight 15 and delay four. This separates the two specific implementations. It does not rule out other uses of either theorem.

**Strongest combination I found.** The live trace can itself be used to select gate types in the analysis. Give only marked ORs a third constant-zero input. Replace a ternary OR by the OR of its live inputs whenever any are live, leaving every other operation exact. This is commutative and realizes the selected replacements in the gate-error proof. No ternary gate is needed in the constructed binary circuit. With the additional trace choice and capacity induction in step 4, the two published results then suffice. That choice, the capacity proof for distinct corrections and the budget translation are the specific steps to check against the proposed proof. I would grant both the error containment and delay optimization, and treat the size-only argument as a direct application.

For comparison, [Ikenmeyer and coauthors, version 2, Proposition 4.10 and Theorem 4.11](https://arxiv.org/pdf/1711.01904v2#page=11) relate hazard-free circuits to monotone circuits for derivatives at a base input. Here an arbitrary family of negatives witnesses signals separately, without hazard freedom or a common base point. I found no matching full statement in this search. Priority remains unresolved.

I froze the construction at `98b94dfca` and the adverse test at `88c9392e0`. This comparison still precedes consultation of the author's pinned argument.
