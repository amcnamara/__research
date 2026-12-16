# Charging only the inputs used at a first unsupported conjunction

For each positive take **one** accepting proof containing a name never true on a negative. There may be other proofs at the very same input supported by the negatives. Even this hypothesis pays the full cost of exact decision, out of gates visited in the chosen proofs. Only gates whose **two** input slots are both used somewhere in the chosen family count towards the budget.

The [earlier two-output comparison](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md) assumed every accepting proof on a positive lacked support. It preserved separate operation budgets and depth and controlled the false positives. The count here is for total binary size. It holds with unrestricted fanout and for covers accepting even all the negatives. It does not require a method of finding the proofs.

## Counting fragments of actual proofs

Fix disjoint nonempty sets of positives $X$ and negatives $Y$. Input literals of either sign and constants are free. Gates are binary AND and OR in an acyclic circuit. A cover accepts $X$. At a positive follow the output through both inputs at each visited AND and one true input at each visited OR. Make one choice per visited name on this input. Call a name live if true somewhere on $Y$, dead otherwise. A proof has support if all visited names are live, including sources and output. Different names may use different negatives. Use the original values when applying this definition.

Suppose a cover has at least one proof without support on each member of $X$. Choose one such proof per member. In each, take a dead name with no dead name below it in that proof and keep the part of that proof from there down to sources. Call the chosen name its endpoint. If internal, this name is an AND with both inputs live. An OR would have a visited dead input. A dead source is allowed as an endpoint. This case is unnecessary on the full proper SAT catalogue with at least four variables. Indeed requiring all eight clauses on a different triple realizes either value of an arbitrary permission on a negative, and a constant zero is never visited.

Take unions of slot sets, over the chosen whole proofs and separately over the retained fragments. A slot records the gate and which input, regardless of how many times the slot was used. Write $A$ for the number of gates with both slots used in the whole union and $B$ for the corresponding number in the fragments. Let $p$ count distinct endpoints and $c$ count distinct sources visited in the whole union but absent from the fragments. Then the minimum binary decision size $s$ on $`X\cup Y`$ satisfies
```math
s\le B+p-1\le A-c.
```

First retain the fragment union. At any gate used with just one slot, bypass it by that input. Such a gate is an OR. By induction every remaining value implies its original value, even on inputs outside the promise. And each retained fragment still verifies acceptance at its endpoint on its input. In particular all endpoints remain dead. Join the $p$ values by OR, giving the first bound.

For the second bound let $e$ be the number of extra internal names in the whole union. Every one of the $`e+c`$ new names and every endpoint must have an outgoing wire in the whole union unless it is the output. No such wire belongs to a fragment. For the new names this is by definition. For endpoints it holds since **every** input of every retained slot is live, even if the choices on different inputs use opposite slots at the same OR. Thus there are at least $`e+c+p-1`$ extra slots. Counting the first used slot at each gate and then its possible second gives exactly $`e+A-B`$ extra slots, proving the claim. In particular no term counts a path twice on the grounds that a wire feeds several descendants.

The [formal count](../lean/CountingOnlySlotsUsedInFailingProofs.lean) proves `CompactFusion.ProofSlots.Used.price` for nested slot unions with the same predecessor functions. The extra vertices and endpoints inject up to the output exception into new slots by their delivery requirement. The application to accepting proofs and the bypass argument above are by hand.

## A stronger conclusion at the ordinary threshold

Given **any** binary budget, the following possibilities are equivalent.

1. Some exact decision circuit fits.
2. Some cover admits a selection as above with $`A-c`$ in budget, even if the whole circuit is larger.
3. Some cover of that size has at least one unsupported accepting proof on every positive.

Indeed an exact decision circuit has a dead output, and the count proves the converse. Equivalently, **below** the decision threshold every cover has a positive on which **all** accepting proofs have support. On that one input every name occurring in any accepting proof is live. This statement allows the entire set of negatives for support. The earlier [two-probe lower bound](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md) supplies a much smaller list for a single proof.

A supported accepting proof alone does not certify that this stronger event occurs. On the promise with positive $`x=1`$ and negative $`x=0`$, the cover $`1\lor x`$ has both kinds of proof on its only positive. The dead literal is already an exact decision of size zero.

## Replay with sharing and cancellation

The [experiment](../experiments/charging_only_wires_below_the_first_unsupported_conjunction.py) uses the [two shared elimination layouts](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md#checks-on-signed-sat-and-on-actual-shared-elimination) on 362 positives and 662 negatives. In each layout the exact answer $C$ has 99,669 gates. Choose the first true input at every visited OR, or the second when available. Within each proof take the first dead name in the chosen topological order. Both rules find five endpoints. The same calculation on the 105,664-gate cover
```math
((C\lor b)\land(C\lor\neg b))\lor\neg C,
```
where $b$ is the XOR of two tag permissions, accepts every row before extraction. Each row below reports the cost after joining the fragments. Both circuits give that same cost.

| Layout | Preferred input | Both slots in whole proofs of $C$ | Both slots in fragments | Decision gates | Extra sources for $C$ | On sixteen other inputs |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| First | First | 20,970 | 9,846 | 9,850 | 234 | `ff00` |
| First | Second | 18,302 | 11,178 | 11,182 | 0 | `cccc` |
| Second | First | 19,881 | 8,910 | 8,914 | 51 | `8000` |
| Second | Second | 17,366 | 10,242 | 10,246 | 0 | `8000` |

The earlier exposed union using five outputs cost at least 18,509 across its two successful subsets. Here the chosen wires alone suffice to classify all 1,024 rows. The sixteen edits outside the promise have true mask `cccc` by direct clause evaluation. The last column records failures outside the scope of the decision claim. Even within the first layout the tie rule matters.

On the [two-operand control](why-both-affine-operands-can-cost-independent-questions.md) the script expands both polarities and takes the reachable names. For 12 and 18 variables there are 11,950 and 63,603 reachable gates respectively. At each of eight positive anchors every reachable value is repeated on at least one of two genuine negatives, each requiring all eight clauses on a reserve triple. Thus every accepting proof there has support, and no endpoint can be chosen. The earlier difficulty of making the gates simultaneously affine does not supply the present premise.

The [independent comparison](independent-budget-test-for-a-circuit-with-no-supported-proof.md) grants the root error containment of [Pich, version 1, Proposition 1](https://arxiv.org/pdf/2212.09285v1#page=8). A competing supported proof can preserve the root even when the particular chosen proof fails. The calculation here uses the actual slot sets of those failing proofs. Priority is unassessed. The superpolynomial decision lower bound in [SIZE](../OBLIGATIONS.md) remains open.
