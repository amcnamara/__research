# Maximum affine cost with two supporting negative inputs

The [adaptive rank bound](revealing-positive-terms-to-charge-an-adaptive-parity-condition.md) holds at every true gate which is false on all unsatisfiable inputs. Here is a control for using that bound at the **first** such gate in a proof. It keeps the decision on the whole input cube. There is no assumption on the depth, sharing or internal organization of the starting circuit.

Use $`n=8\binom v3`$ permissions for all proper signed three-literal clauses, $`v\ge6`$. Zero requires a clause and one permits its omission. The starting circuit $C$ decides satisfiability with $s$ binary AND and OR gates, constants and signed input literals. For **every** such circuit one can construct a circuit of size
```math
s+O(n)
```
with all three properties below at **every** satisfiable input $x$.

1. All accepting proofs have the same first dead name, an AND gate $G$ depending on $x$. Here dead means absent on every unsatisfiable input. Only $G$ in its layer is true. Every true name earlier than that layer is live.
2. **Two** unsatisfiable inputs suffice to support all earlier true names together. One cannot suffice even for the two operands of $G$.
3. For every proof reaching $G$, the minimum rank of the common binary affine condition under which one can stop that fragment with only positive leaves remaining is **exactly** the number of zeros of $x$. This is the maximum possible, even allowing equations selected separately at each name after seeing the proof and charging only their joint rank.

The third statement is about stopping the proof rooted at $G$. A later OR can erase all the weight information. The argument gives no obstruction to first replacing the constructed circuit by an equivalent cheaper one.

## Recovering every positive through a negative input

Group permissions by their underlying triple of variables. Under any satisfying assignment, one particular sign pattern per triple must have permission one. It is the unique clause on this triple falsified by that assignment. In particular a byte of eight zeros is an immediate certificate of unsatisfiability.

Choose fourteen of the twenty triples on six fixed variables and call their 112 bits the block. Write $`M(x)`$ for the test that the **first byte** is nonzero. A decoder $D$ passes $x$ unchanged if this test holds. Otherwise it leaves all positions outside the block alone and reads the last thirteen bytes of the block as follows.

* The first six bits specify an assignment on the six variables.
* For each triple insert a one at its forced position and use seven more bits for the remaining positions in order.

This uses $`6+14\cdot7=13\cdot8`$ bits. Both signs of all changed inputs are available at constant gate cost, since the changing part of the decoder has fixed size. Feed a single copy of $C$ with the appropriate literals of $`D(x)`$. In particular the construction never complements a shared internal value of $C$ for free.

For any positive $x$, choose one satisfying assignment. Replace the block by a zero first byte followed by the encoding above, taking the seven bits per triple from $x$. Call the result $z$. It is unsatisfiable, yet $`D(z)=x=D(x)`$. The construction of the circuit does not need to find the assignment. It is used to prove the existence of a supporter.

Select one further byte $Q$ outside the block. Let $P$ be all other positions, including the block. A second unsatisfiable input $y$ is $x$ with $Q$ set to zero. Thus $y$ preserves every name computed just on $P$. The input $z$ preserves every name computed just on the decoded word and $Q$. This includes **all** names inside the old circuit, regardless of their functions. The two input literals for each position, when used, also belong to these classes. This differs from [masking literals individually](../lean/ACommonPairAfterMaskingTheLiterals.lean). Restoration of the entire positive here costs a fixed number of gates.

## Making the two arms carry the weight

For any positions $U$ put $`w_U(x)=\sum_{i\in U} x_i`$ as an integer. Compute
```math
L_j=M(x)\land[w_P(x)=j],\qquad
R_h=C(D(x))\land[w_Q(x)=h],\qquad
G_{j,h}=L_j\land R_h.
```
Take the OR of these conjunctions. Each counter uses only its indicated positions. Every earlier gate therefore belongs to one of the two classes above. Every conjunction implies satisfiability since the marker test forces decoding to be the identity. Conversely at each positive precisely the conjunction with the correct two weights holds. Every proof reaches this one, with all its true predecessors live. A single negative supporter for the two operands would satisfy the conjunction, which is impossible.

For a counter on $p$ positions compress triples of bits at one weight into a sum bit and a carry bit at double weight. Each operation removes one bit, up to the last two in each column. Compress the last pair with a zero third input. There are at most $p$ triple operations and $`O(\log(p+1))`$ last pairs. XOR and majority, with their needed duals, cost a constant per operation. Keep $`\lceil\log_2(p+1)\rceil`$ bits, since overflow beyond this many is impossible. Decode all weights by growing the binary prefix tree, one AND per extension, fewer than $`4(p+1)`$ extensions. There are only $`9(|P|+1)`$ final conjunctions. The overhead is linear. If a cover accepting negatives is desired, add a final OR with $`\neg M`$. That branch accepts the entire blank-marker subcube and cannot be chosen on a positive.

## The lower bound at the reached conjunction

Let $H$ be a binary affine space through $x$ on which every stopped name is always true. This can be the intersection of several proposed conditions. Induct through a proof with only positive unstopped leaves. For every $`x'\ge x`$ in $H$ each stopped name and each such leaf is still true. Both children at a visited AND and the selected child at a visited OR therefore suffice again. This proof works even with different choices at different copies of a name.

In particular the reached conjunction is true at every such $`x'`$. It fixes both weights, so $`x'=x`$. Write $`H=\{x':Ax'=Ax\}`$ over the binary field. The columns of $A$ at the zero positions of $x$ are independent. Otherwise switching on a nonempty subset with zero column sum would give a larger word in $H$. This proves the claimed price. Conversely fixing all zero bits suffices, since we can stop at every negative literal of the proof. The same lower argument already charges the zeros in $P$ at the true **live** left arm and those in $Q$ at the true live right arm.

There is also a version for the [projections used in the rank proof](charging-a-common-parity-condition-at-the-first-unsupported-gate.md#a-sparse-satisfiable-input-on-almost-as-many-bits-as-the-catalogue). For $p$ free bits fed to original inputs by copies and constants, take **one** representative per free bit as $P$ and leave a spare byte outside the block and $P$. Such a byte exists for the two projections for large $v$ since $`p=o(n)`$ even counting all blocks together. Use just the left counter and the single right arm $`C(D(x))`$. The support argument refers to genuine negatives of the full catalogue, which need not respect the projection. The rank argument works directly in the $p$ free coordinates. The exact price there is the number of free zeros and the extra size is only $`O(p+1)`$. In particular the sublinear overhead suffices even on the many-block law.

## Verification and scope

[Lean](../lean/RestoringFourteenTriplesAtAFalseInput.lean) checks `Fourteen.Catalogue.alternate`, `split`, `support` and `arms`. Its two catalogue hypotheses are the forced sign in each block byte for a common assignment and a nonempty spare byte on positives. The signed SAT verification of those hypotheses is above. [The stopped-proof file](../lean/PayingForEveryZeroAtAWeightTest.lean) checks `Stopped.replay` and `Stopped.price`. The latter separates all subsets of the tested zeros by their sums in any abelian group of exponent two. The rank interpretation, circuit assembly and counts are by hand.

[The signed circuit test](../experiments/paying_for_every_zero_at_a_first_unsupported_and.py) starts with the disjunction of the 64 truth-assignment terms on all 160 permissions. It checks the marker identity before partitioning with Z3 over unrestricted permissions. The original circuit has 1,199 gates. On decoded inputs it has 3,253 including the decoder. With the counters there are 9,220 gates including 1,377 final conjunctions. The test checks all earlier names on 68,608 positives with multiplicity, covering each of the $`134\cdot8`$ attainable weight pairs above each assignment term. It evaluates both genuine negative supporters and verifies uniqueness of the reached conjunction. Omitting the marker guard accepts the second supporter in every trial. On ten independent switches above one term, all 1,024 choices are also checked with the smaller construction. These are gate tests. The equalities for all ranks follow from the proof. An archive of `743c867b1` passed the circuit test and both Lean modules above with Lean 4.19.0, `--trust=0 -DwarningAsError=true`, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the local dependency `CompactFusionMasks`. Printed axiom lists are contained in `propext`, `Classical.choice` and `Quot.sound`.

The underived step for [SIZE](../OBLIGATIONS.md) is a cost for unrestricted circuits which cannot be added this way to any proposed solution. Even a maximum rank requirement **at first failures alone** and two supporters for every preceding signal are compatible with a single use of the original decision circuit. The construction assumes that circuit at its actual cost. It supplies no polynomial bound for SAT.
