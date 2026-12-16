# When a polynomial SAT slice needs many simultaneous answers

Two necessary costs for the first unsupported conjunction can coexist on **one fixed face of the SAT catalogue decidable in polynomial time**. This includes the [parity rank](charging-overlaps-instead-of-listing-all-affine-sections.md) and the [number of gate answers one can keep at once](holding-several-gate-answers-from-one-unsatisfiable-input.md). Both are polynomial powers of the input length here. The powers are smaller than in those lower bounds.

* There is a polynomial size cover of all satisfiable inputs. It computes a monotone function in polynomial time. On every positive in the face **all** its proofs reach the same first conjunction $G$ absent on every genuine negative, even off the face. Two genuine negatives support all its true predecessors.
* Use one law of positives in this face. For every fixed polynomial list of extra Boolean questions, with high probability a respondent can answer adaptive questions indefinitely while keeping up to $w$ answers at once consistent with a single genuine negative in the face. One can impose any common binary affine condition of rank up to $r$ after seeing the positive. We obtain, with size parameter $p$ and signed catalogue length $`n=p^{O(1)}`$,
```math
w=\lfloor p^{1/25}\rfloor,\qquad r=\lfloor p^{1/3}\rfloor,
\qquad \Pr[\text{exception}]\le p^{-\Omega(p)}.
```
* Include the names of the polynomial solver. On these samples every such strategy needs $`2^{w-2}`$ distinct backing negatives or more. Every proof of $G$ needs rank greater than $r$ to stop at true names under one common condition leaving just positive raw readings. These tests apply even when the helper list contains functions of unlimited complexity fixed before sampling.

The strategy keeps the **asked ones** of the sample. It may change answers after erasure, including those to queries about gates. The hard sample may depend on the list. The assertions about joint answers and rank also hold for each alternative polynomial layout deciding the face, using the negatives in the face. The first conjunction absent even off the face is specific to the indicated layout.

The cover can accept unsatisfiable inputs outside the face. The missing [SIZE step](../OBLIGATIONS.md) concerns circuits with a failed accepting proof **on every positive of the full catalogue**. This test rules out inferring a superpolynomial gate count just from polynomial ranks and widths on one distribution, even with the helper and conditioning quantifiers above.

## A monotone comparison with an arbitrary menu of exclusions

Take $p$ blocks. Each block is a graph on $p$ vertices, with each unordered pair present if any of its $p$ private switches is one. Write $z$ for the $`p^2\binom p2`$ raw switches. Set $`k=\lfloor\sqrt p\rfloor`$ and $`q=k-1`$. Draw $Y$ by planting a uniform $k$-clique in each block independently. On each clique edge set exactly one uniformly selected switch to one, independently. Everything else is zero. Let $N$ consist of words with at least one $q$-colourable block.

Fix any sets $`D_i\subseteq N`$. A flag $i$ means its set is excluded. Fix a monotone binary circuit $C$ on the switches and flags, subject only to
```math
C(z,([z\notin D_i])_i)=0\quad\text{for every }z\in N.
```
Count flags, inputs and gates together. With $`a=\lfloor p^{1/20}\rfloor`$, allow total size $`S\le p^{a/100}`$. Then for all sufficiently large $p$,
```math
\Pr_Y\left[\exists H,\quad
 C(Y,([H\cap D_i=\varnothing])_i)=1\right]\le p^{-\Omega(p)}.
```
Here $H$ ranges over affine spaces of codimension at most $r$ containing **some** extension of $Y$, meaning a word retaining its ones. The choice of $H$ is arbitrary and simultaneous for the entire menu.

In particular the price is in an actual shared monotone computation, even though deriving the flags from $H$ is free. If $H$ were the whole cube one could use ordinary monotone lower bounds. Here even the union of excluded sets can be very large. For comparison, [Krajíček and Oliveira, Theorem 1.2](https://www.karlin.mff.cuni.cz/~krajicek/monotone.pdf#page=4) charge monotone local oracles under a bound on the union measure of their rectangles and a positive overlap condition. We use a common affine space, without either of those bounds. We also grant the [ordinary clique versus colouring and polynomial-time comparisons in Theorems 3 and 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.36/LIPIcs.CCC.2025.36.html). Those results already give large ordinary monotone lower bounds. The additional test here is the simultaneous menu evaluated after choosing a low rank condition. We make no claim of priority.

## Why the comparison tests real SAT gates

As in the [negative table test](holding-several-gate-answers-from-one-unsatisfiable-input.md#eliminating-partial-answers), give each $z$ in $N$ any nonempty set of joint helper labelings, fixed before sampling. Include all raw switch questions. For each possible partial answer on at most $w$ questions, use as $`D_i`$ the set of words admitting that answer. Start by deleting the answers flagged as excluded, and those giving a raw zero where the positive requires one. Delete entries with a deleted restriction. Below capacity, delete an entry if neither extension to some further question remains. Iterate to stability and output one if the empty answer is deleted. This is a monotone computation of size $`p^{O(w)}`$ for any polynomial list, hence within $S$ eventually. It satisfies soundness because the restrictions of any complete allowed labeling of $z$ survive at $z$ with the indicated flags. Thus the comparison gives one response strategy per admissible $H$ on typical samples. This is an existence argument with no time bound on finding answers.

Take the polynomial-time monotone graph invariant between clique number and chromatic number from [Tardos, page 142](https://www.cs.cornell.edu/~eva/Gap.Between.Monotone.NonMonotone.Circuit.Complexity.is.Exponential.pdf#page=2). Use her monotone rounding correction. Test that its value is at least $k$ in **every** block and call the result $f$. This accepts $Y$ and rejects $N$.

Realize $f$ exactly on a coordinate face of the catalogue. A zero permission requires the indicated signed clause. Give each switch a private truth variable. Use three extra variables and seven fixed clauses on them to keep only the all-false assignment. For switch $i$ use a single controlled permission on the negation of its private variable padded with two of these false variables. Its truth variable can be one only if the switch permits it. On these private variables require the polynomial-time predicate $f$ by a polynomial size computation with fresh variables for gate values. Require each operation by its truth table and the output by a unit. Distinct fresh names and padding by the false variables give proper ternary clauses. Constant and repeated inputs can be simplified before encoding. No definition needs to use a controlled clause. A choice of private bits at or below $z$ passes precisely when $`f(z)=1`$, by monotonicity. Unneeded clauses are permitted. Reserve an unused triple and take a polynomial bound on the total number of truth variables, padding to that length. This gives $`n=8\binom v3=p^{O(1)}`$. Every negative used by the game is therefore an actual unsatisfiable input. Conditions on the whole catalogue pull back to this face, with no rank increase.

Write $M$ for membership in the face and $A$ for the OR of all permissions fixed at zero there. The monotone function
```math
J=A\lor f(z)
```
covers all positives. Indeed when $A$ is false, allowing all permissions fixed at one on the face can only help. Conversely a word with all controls one, the correct fixed zeros and a byte of zeros at the unused triple is a false positive of $J$. Implement $J$ as
```math
(\neg M\land J)\lor G,\qquad G=M\land f(z),
```
where the first arm uses the preceding direct expression for $J$. Use only fixed positions in $M$ and only switch positions in $f$. Pay both polarities by binary gates with signed input literals. At positives in the face every proof goes through $G$, which is false on every negative. The projected all-zero switch word supports the membership side. Zeroing the unused byte preserves the solver side. Hence the first dead conjunction is exactly $G$. In the direct expression that byte can be chosen outside the fixed zeros and the switches. Zeroing it preserves every name used in the computation. Replacement by an equivalent circuit can remove the premise of **global** deadness on these samples.

Include all signals of the indicated circuit in the helper list with their actual values. For the rank conclusion suppose a true proof of $G$ can be stopped at names always true under $H$ with only positive free literals remaining. Even truth just on $`H\cap N`$ suffices at the stops. The game gives answer zero at $G$. Retain this rejection and ask both operands. A genuine row forces one rejection at an AND and both at an OR. Keep a rejected child selected in the proof and descend. No stop can be rejected. All remaining true sources are fixed or forced ones, a contradiction. This also applies to every proof of a name false throughout $N$. The [splitting argument](holding-several-gate-answers-from-one-unsatisfiable-input.md#the-split-occurs-in-a-reached-failed-proof) applies on the same face because **every** extension of $Y$ there satisfies $f$ and has such a proof. It gives the asserted price in distinct negative inputs, without a corresponding charge for storing them in gates.

## Short terms with one coloured block

Here is the local calculation for the proof. In one fresh block give each vertex an independent uniform colour in $q$ colours. Turn **all** switches of each bichromatic edge on and every other switch there off. Every other active switch is an independent fair bit. Use any monotone circuit of size at most $S$ on these inputs whose acceptance probability under this law is below a half.

Test it on positive inputs with the same fresh block raised to **all** copies of the planted clique edges. For that block a mark means a vertex in the clique. Elsewhere it means an active switch at one. Put $`T=p^{1/6}`$. There is a list of nonempty sets of marks, each of length at most $a$, such that every accepted test input contains a listed set. The counts by length are at most
```math
T^j \quad(1\le j\lt a),\qquad 10S T^{2a}\quad (j=a).
```

Use gate approximations which are ORs of terms. A term requires its ordinary marked bits and the complete graph on its marked vertices in the special block. Drop a singleton vertex since it requires no edge. Each active input is one term, with two marks for a special edge. Take unions of lists at OR. At AND take pairwise unions of terms, closing the special vertices to a clique. This closure only decreases the result on arbitrary graphs. It preserves a successful pair on a positive test since all vertices required by either term lie in the planted clique. Discard terms of size greater than $a$, recording any $a$ of their marks. Every positive test satisfying such a term has all the recorded marks, even if just one special vertex was recorded.

While a level $j$ has more than $`T^j`$ distinct terms, compress a subfamily to its common core. Put
```math
t=20a,\qquad \epsilon=p^{-3a}.
```
Use the robust sunflower theorem of [Cavalar, Kumar and Rossman, Theorem 1.3](https://arxiv.org/pdf/2012.03883v2#page=4) on the combined universe of ordinary switches and special vertices. Its required base at rate $`1/t`$ is $`O(t\log(j/\epsilon))=o(T)`$. We can therefore choose a subfamily such that an independent $`1/t`$-sample together with the core contains a member with probability at least $`1-\epsilon`$. Take at least two distinct members as in [the proof in Appendix A](https://arxiv.org/pdf/2012.03883v2#page=29), whose recursive removal of a common subset leaves more than one residual set. Replace that subfamily by the core term, normalizing a lone special vertex as above. This step only increases the result. It strictly reduces the number of terms.

To bound erroneous increases, independently assign every special vertex outside the core to a uniform one of $t$ bins. Reveal the ordinary fair bits before the colours. For each bin use the ordinary ones together with that bin and the core. This stochastically dominates the sampling test, so except with probability $`t\epsilon`$ every bin gives a member. Select one per bin without seeing colours. Expose the core colours. Failure with the core term true requires collisions in every selected member even though its core is properly coloured. All fresh vertex sets are disjoint. Thus the probability of a false addition per compression is at most
```math
t\epsilon+(a^2/q)^t.
```
There is no independence assumption on the ordinary switches used by the different members. If a member uses no fresh vertices it cannot fail here. [The formal count](../lean/RepeatedCollisionsAfterMarkingFreshVertices.lean) proves `ColourPetals.count` by writing a new colour at one fresh endpoint of a collision per member. Recording two positions per row suffices to restore every old endpoint from a vertex never overwritten.

Each finished list has at most $`2T^a`$ terms. The total number of discards and compressions is at most $`8S T^{2a}`$ for large $p$. The union of the compression errors has probability $`o(1)`$. The final list cannot include the empty term, since the circuit accepts with probability below a half. A positive test accepted exactly but lost by the approximation incurs a first discard of a satisfied term. Use all the recorded sets and the final terms. This proves the short list claim.

## Retaining a putative success

All logarithms below have base two. For each sample on which the comparison succeeds keep a fixed witnessing $H$. Start from all such samples with their original probabilities. We keep a nonempty subfamily, writing $m$ for its **unconditional** mass. A choice made by frequency refers to the current subfamily. Maintain a comparison space $W$ with free active switches, fixed ones and pivots whose values are affine functions of active switches. Start with the full cube. Maintain two invariants.

1. All current pivots are zeros in the retained samples, though their actual values in $W$ need not be zero.
2. For every retained sample, $`H\cap W`$ contains some extension of that sample.

Call the direction of this intersection in the active coordinates $K$, different for each witness. Its codimension, initially at most $r$, cannot increase under further affine restrictions with nonempty intersection.

Record discoveries of two kinds. For an ordinary raw one, fix that active bit to one in $W$. For a special vertex, record membership in the planted clique, without fixing any switch. Never use a block with any record in it as the fresh block. Thus within each kind all records are distinct. A block first used for vertices can still supply later ordinary raw records. With $j$ records altogether set
```math
\Phi=\log m+\tfrac12 j\log p\le0.
```
Indeed the original probability of specified vertices in a clique is at most $`p^{-1/2}`$ per vertex by sampling without replacement. Conditional on all the planted cliques, each specified raw one has conditional probability at most $`1/p`$ even on an edge known to be in a clique. These factors multiply on distinct edges. Two different required ones on the same edge are impossible. This argument does not assume independence after selection.

Stop when $`j\ge p/4`$. At each step before stopping, take a fresh block $b$ which has no record, pivot or fixed bit. We show below that each equation step spends one block and makes at most $r$ additional pivots, with at most $r$ completed equation steps. Hence at least $`p-p/4-r(r+1)`$ blocks are candidates.

### Two requirements on the fresh block

For each witness let $E$ be the subspace of active changes preserving its ones. In a row representation of the equations with kernel $K$, select a column basis and separately a basis from the columns at the sample zeros for the span of just those columns. Exclude their at most $`2r`$ blocks for this witness. By averaging choose $b$ and keep at least half the mass for which $b$ avoids both bases.

Let $F$ be the changes fixing all coordinates in $b$. Write $`c_K(R)=\dim R-\dim(R\cap K)`$. Then
```math
c_K(F)=c_K(V),\qquad c_K(E\cap F)=c_K(E)
```
for the current active space $V$. The first equality means that **every** assignment on $b$ occurs in the intersection with $H$. This uses the columns outside $b$ to cancel the change. By the second, **every** assignment on $b$ retaining its positive ones is attainable while keeping all the other positive ones as well. Now use just outside columns at sample zeros to cancel the change from the guaranteed extension. The two assignments on $b$ we use can differ.

### Comparing flags

Sample $W$ using the mixed law above on its active coordinates with $b$ special. Every resulting point lies in $N$ regardless of the previous pivots. Call a flag light if the probability of its error set $`D_i`$ is at most $`1/(8S)`$. A witness uses all the flags for which $`D_i`$ misses its $H$.

If at least half the current mass uses only light flags, form a monotone comparison. Put light flags to one and all other flags to zero. Substitute fixed ones and replace pivot inputs by zero. Keep all active inputs. Under the mixed law this accepts with probability at most $`1/8`$, by soundness outside the union of the light errors. On the indicated witnesses it accepts with the special inputs raised as in the short list calculation. Indeed no pivot input was one in those samples and all flags needed were set to one.

Some listed term of length $`\ell`$ retains at least $`1/(4a)`$ of the mass from before choosing $b$, divided by the corresponding bound on the number of terms of that length. Record its marks. All fixed ordinary switches preserve the intersection invariant. The net gain in $`\Phi`$ is at least $`(\ell/12)\log p`$ for large $p$. For $`\ell\lt a`$ the loss is at most $`\log(4a)+(\ell/6)\log p`$. At $a$ the loss is at most $`\log(40a)+(1/100+1/3)a\log p`$.

### A shared equation appears after conditioning

Otherwise some flag is used by at least $`1/(4S)`$ of the mass from before choosing $b$, and its error probability exceeds $`1/(8S)`$. Keep those witnesses. Fix one colouring of $b$ leaving error probability $`\mu\gt1/(8S)`$ among the uniform ordinary active coordinates. Each witness cuts out a **nonempty** affine space on these ordinary bits, by the first basis requirement. Its direction is $`F\cap K`$.

Normalize each section indicator to have mean one. Their weighted average $`f_0`$ vanishes on the common error set, so
```math
\mathbb E f_0^2=1+\mathbb E(f_0-1)^2\ge1+\mu.
```
By the [overlap argument](charging-overlaps-instead-of-listing-all-affine-sections.md#choosing-one-reference-by-a-second-moment), fix one reference with average normalized pair intersection at least $`1+\mu`$. Write $U$ for its direction in the active space before fixing $b$. Put
```math
t=\dim F-\dim\big((F\cap U)+(F\cap K)\big).
```
The normalized pair intersection is zero or $`2^t`$, by counting the points of the common affine section. Since $`t\le r`$, at least a $`\mu 2^{-r}`$ fraction of witnesses has $`t\ge1`$. Keep them.

**Now set every switch of $b$ to one.** This assignment need not be properly coloured. It preserves the required extension in each hidden condition, by the second basis requirement. The directions in the ordinary coordinates are still $`F\cap K`$. We will impose a translate of $`F\cap U`$, with signs selected afresh. The rank saving comes from
```math
c_K(F\cap U)+t=c_K(F)\le c_K(V).
```
This is the dimension formula for the sum defining $t$. It can charge a common equation even when $`U+K=V`$. For example the forms $x$ and $`x+y`$ share no equation before fixing $y$, but have the same linear part afterwards. [Lean](../lean/SpendingOneColourBlockToRecoverTheOverlap.lean) checks `BlockOverlap.spend` and `slice`, including preservation of a positive extension, the two different settings, and the cost inequality with arbitrary further restrictions.

Use the [pivot scan](charging-overlaps-instead-of-listing-all-affine-sections.md#finding-zero-pivots) on equations for $`F\cap U`$ in the ordinary coordinates. Pick any remaining column independent of the selected pivots. If at least $`1/(2r)`$ of samples have a one there, retain those, record this raw one and fix it. Otherwise retain the zeros and select that column as a pivot. Stop immediately on attaining the recording threshold. The scan costs at most one bit of log mass for all the zero choices together, since at most $r$ are made. Each discovery gains at least $`(\log p)/12`$ in the potential after its selection cost.

At the end of a complete scan the selected pivot columns span the remaining columns. Take one extension per witness from the invariant. At least $`2^{-r}`$ of this mass agrees on the values of all the reference equations on those extensions. Impose these values and keep those witnesses. Solve for the selected pivots, substituting in any older pivots. This preserves both invariants. Each surviving rank drops by at least one by the dimension formula, so there are at most $r$ completed equation steps.

Every step makes a discovery or drops the rank. The two halvings, the search for a heavy flag and the overlap selection together cost at most $`\log(4S)+\log(8S)+r`$ on an equation step. Add one for scanning and at most $r$ for the final choice of values. Even including one last incomplete step the total additional loss in log mass beyond the charged discoveries is at most
```math
(r+1)\big(2\log S+2r+6\big)=o(p\log p).
```
Thus the gains until $`p/4`$ discoveries and the upper bound zero on the potential prove the asserted probability estimate. We never list all choices of $H$.

## Checks and limits

The [finite test](../experiments/using_one_colouring_with_the_other_positions_fair.py) checks every direction in four coordinates. In 5,264 admitted ordered pairs a common form appears only after spending the block. In 1,356 tests the full basis condition alone would have allowed the step but the switch to all ones loses the positive extension. On six overlapping terms with seven colours, conditioning on the common colour and setting all three ordinary bits to one gives miss probability $`1699/117649`$. Treating all six events as independent gives only $`47045881/13841287201`$. The test checks the bin argument on all 512 ordinary bit and bin draws.

At four graph vertices the triangle test separates cliques of order three from two-colourable graphs. Two switches per edge give 4,096 words. A version with four copies of each controlled permission on 7,752 signed positions gives 3,267 satisfiable words by direct Z3 replay. The seventeen-gate graph solver agrees on every word. With a specified planted triangle the first losing capacity is three questions with no condition, two after imposing either the parity of the three planted switches or one of the switches. This is a small adverse control, not an extrapolation of the asymptotic estimates.

The second replay uses twelve **single** permissions on the same 7,752 positions, fixing two pads by six signed clauses that allow either value of the third variable. It checks all 4,096 switch words against the signed clauses. The cover with the membership test has 7,749 binary ANDs and 7,750 binary ORs. All four combinations of the fixed-position predicates give the claimed function of the switches. On all 3,267 positive words in the face the program checks the two actual negative supporters below $G$ and the false-positive control. The membership test and the other arm add only constant, repeated or complemented readings on the face.

The mixed approximation, the choice of blocks, the catalogue realization and the combined probability calculation are written arguments. Lean checks the finite collision and rank lemmas, without a formal derivation of the full comparison. On the whole catalogue the cover has no requirement to fail support on positives outside the face. The [charge on all positive inputs](charging-only-the-inputs-used-at-a-first-unsupported-conjunction.md) consequently stays separate. Neither a proof of the unrestricted gate bound nor a refutation of such a bound follows.

## Clean replay

On the signed archive `2a7b8d105` all seven Python tests passed and all seventeen Lean modules, including the shared base, built with Lean 4.19.0 at trust zero. The printed axiom lists are contained in `propext`, `Classical.choice` and `Quot.sound`. The earlier coefficient $`3+1/3456`$ has a formal arithmetic implication given the structural counts. The [stronger coefficient](what-two-ordered-cuts-in-a-shared-sat-circuit-must-read.md#consequence-for-the-finite-size-calculation) and the full probability arguments remain handwritten.

Use the local mathlib project at `../math` with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.14.0 with Z3 4.15.4, and start at the repository root. The two Lean lemmas specific to the mixed comparison require just the imports of `RetainingThePositiveCoordinatesAfterChoosingEquations` and `RepeatedCollisionsAfterMarkingFreshVertices` and the file `SpendingOneColourBlockToRecoverTheOverlap`. The complete replay uses the following commands.

```bash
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
git archive 2a7b8d1056fced0163e70157cf1c3f891a671368 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in \
  CompactFusionMasks \
  TwoPositivePathsThroughOneGate \
  CountingTablesAfterFixingEveryDataWire \
  CountingOnlySlotsUsedInFailingProofs \
  KeepingTwoOccurrencesThroughRepeatedElimination \
  FollowingOneOwnerThroughCopiedSlots \
  ComparingDifferentCutsOnTwoPositivePaths \
  PickingAnEquationFromAnEmptyAffineSection \
  CountingFreshOnesInTheAffineConditionTree \
  RestoringFourteenTriplesAtAFalseInput \
  PayingForEveryZeroAtAWeightTest \
  FindingAReferenceAmongOverlappingSections \
  RetainingThePositiveCoordinatesAfterChoosingEquations \
  ChangingALiteralInEveryVisitedFailedProof \
  CountingActualRowsAtASplitOfTheRememberedAnswers \
  SpendingOneColourBlockToRecoverTheOverlap \
  RepeatedCollisionsAfterMarkingFreshVertices
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in \
  charging_only_wires_below_the_first_unsupported_conjunction \
  reading_the_same_sat_bit_between_two_different_cuts \
  charging_affine_conditions_on_a_first_dead_fragment \
  paying_for_every_zero_at_a_first_unsupported_and \
  comparing_two_ranks_after_a_reference_section \
  splitting_a_visited_negative_literal_in_a_local_response \
  using_one_colouring_with_the_other_positions_fair
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
