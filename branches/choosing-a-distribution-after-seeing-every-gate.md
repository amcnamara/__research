# Choosing a distribution after seeing every gate

**SIZE remains open.** Blocking every adaptive distribution in the gate-by-gate Fusion argument can cost almost quadratically less than computing the decision function. This happens even when the candidate is a minimum circuit for its own one-sided answer and every input is essential. The distinction already occurs with four inputs.

The cost in this counting argument has a circuit interpretation. Charge for the shared computation of a collection of bits and allow a free final disjunction of two-literal tests. Which two literals one can pair depends on the rule. We give the characterization, pay for the final layer and test the difference on the [same affine permission projection](charging-only-true-gates-on-sat-permissions.md#two-circuit-checks). Both binary operations producing the shared bits are charged, with arbitrary reuse, unrestricted depth and both signs allowed.

## A counterexample at the same budget

Use the conventions of [Oliveira, August 31, 2018, Section 1.1 and Definition 6](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=7). Write $X$ for positives of a nonconstant Boolean function $f$ and $Y$ for negatives. For a signal $g$ let $`[g]=\{y\in Y:g(y)=1\}`$. An exact witness $`(x,F)`$ has $`x\in X`$ and an upward-closed family of traces $F$ containing $Y$, excluding the empty set, accepting the input literals true at $x$ and rejecting their opposites. A weak witness dispenses with rejection of the opposite literals.

At a binary AND with inputs $`g,h`$, loss means $F$ accepts both child traces and rejects their intersection. For **active** loss require also $`g(x)=h(x)=1`$. Absence of active loss propagates acceptance to every true signal, using upward closure at ORs.

Consider the sentence after the probability display on [page 12 of those notes](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=12), with the following literal quantifiers. If binary circuit size of $f$ exceeds $s$, then for **each** candidate of size at most $s$ there is a distribution on exact witnesses making every candidate AND lose with probability strictly below $`1/s`$. The reverse implication follows by the union bound. The same-budget forward implication fails.

Take $`s=3`$ and $f$ the three-out-of-four threshold on $`a,b,c,d`$. Use the candidate
```math
H=(a\land b)\land(c\land d).
```
Every positive has a true bottom AND. If it is $`a\land b`$, some other bit, say $c$, is also one. On negatives $`[a\land b]\subseteq[\neg c]`$. Exactness rejects the right side, hence also the left. Both input literals are accepted. The other bottom AND has the symmetric argument. Thus one of those **two** ANDs has active loss probability at least $`1/2`$ under any law. Every positive admits an exact witness since every input pair has a negative match. For example accept a trace if in each input position some row of that trace matches the positive in that position.

A circuit with four essential inputs needs three binary gates. Equality forces a binary tree using each input once, by counting edges in the output cone. Monotonicity and essentiality then force every leaf positive. At an OR root the smaller side accepts with at most two ones. At an AND root a singleton side wrongly kills a weight-three input. With two inputs on each side both children would have to be ORs to accept every weight-three input, wrongly accepting a weight-two input. This proves the strict decision lower bound. The candidate attains its own minimum and only accepts genuine positives.

This addresses the reading where *all* small candidates must pass the probability test, wrong ones included. Requiring the test only for correct candidates makes it vacuous when none exist. The [formal completeness theorem there, Theorem 4](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=10), explicitly has a polynomial loss. Neither that theorem nor the sufficiency of the adaptive criterion is contradicted.

### A growing gap with simple candidates

On $`n=3m`$ inputs take any edge set $`E\subseteq[m]\times[m]`$ containing the diagonal. Put
```math
f_E=\bigvee_{ij\in E}(a_i\land b_i\land c_j),\qquad
H=\bigvee_i((a_i\land b_i)\land c_i).
```
Here $H$ costs exactly $`3m-1`$ gates, the essential-input minimum. It is the **same** candidate for all these functions. On a positive with edge $`ij`$, the gate $`a_i\land b_i`$ has an active loss for every exact witness by containment in the opposite of $`c_j`$ on negatives. Every input pair still has a negative match. The $`2^{m(m-1)}`$ edge sets give distinct truth tables by testing one row and column. Counting gate descriptions gives binary size $`\Omega(m^2/\ln m)`$ for almost every choice of the off-diagonal. The matching upper bound follows by the row grouping below.

Already with $`m=2`$ and one off-diagonal edge the same-budget implication fails. The [finite check](../experiments/testing_the_same_gate_budget_in_the_fusion_rule.py) exhausts every read-once output on four and six essential inputs, including signed leaves. It finds $832$ and $352256$ distinct outputs respectively. Each family includes its candidate and excludes its target. On six inputs the candidate accepts $15$ of $18$ positives and the two bottom ANDs force losses on sets of sizes $12$ and $8$ covering all $18$. The containment test works directly on the negative words.

## What the fully adaptive rule prices

A list passes at budget $s$ when for every single-output candidate of at most $s$ binary AND or OR gates, some listed law makes every AND loss probability below $`1/s`$. Use both signs of inputs and constants for free. Fully adaptive means there is no cardinality bound on the list. For each candidate success then means **one witness survives all its ANDs**. Necessity follows by the union bound, and sufficiency by taking a point mass separately for each candidate. The same applies with active losses.

A feature is one bit available at the input or computed by a binary gate in a shared network. A readout can inspect either sign of a feature. Let $R$ be the minimum number of binary gates needed before the following free readout to compute the target exactly.

| Rule | Free readout |
|---|---|
| Ordinary loss, exact inputs, $`R_2`$ | OR of conjunctions of any two signed features |
| Active loss, exact inputs, $`R_1`$ | OR of conjunctions of one signed feature and one raw input literal |
| Active loss, weak inputs, $`R_0`$ | OR of individual signed features |

Terms may be omitted. In the first row the features may coincide. The second row can express a lone feature by using both signs of one raw input in two terms. For each row let $`K_i`$ be the least number of gates in a single-output candidate for which no witness survives. With $`n\ge1`$,
```math
R_i\le K_i,\qquad
K_2\le 4R_2,\qquad K_1\le 4R_1,\qquad
K_0\le C(f)\le 4R_0+2n,
```
where $`C(f)`$ is binary circuit size. Interpret zero cost literally if there is no witness at all. For every row $`K_i\le C(f)`$ by propagation. Internal NOT gates cause only a constant factor by computing both rails. There is no assumption that the free terms, witness or candidate can be selected uniformly.

**Ordinary loss.** For a given bank of signals include all raw inputs, constants and gate outputs. Call $x$ compatible if, for every pair of signals, some negative has both their values at $x$. That negative may depend on the pair. At such a positive generate $F$ by the upward closure of the signs of these signals true at $x$. No generator is empty by using a repeated pair. No opposite sign is accepted, since the generator making it accepted would violate compatibility on that pair. Hence $F$ evaluates every actual signal exactly as at $x$. This precludes every ordinary loss, even for false ANDs.

Thus if the candidate has no survivor, each positive realizes some pair of values absent on all negatives. OR all such forbidden pairs over the candidate signals. This computes $f$ and proves $`R_2\le K_2`$.

Conversely, compute both rails for each of the $`t=R_2`$ gates using at most $`2t`$ gates. Pay one complementary AND per computed bit, then gather the $t$ results using ORs. If a witness survives, every true sign is accepted by propagation. No computed bit can have both signs accepted, since its complementary AND has empty trace. Raw signs already have this property. Thus every pair of signs true at $x$ has a joint match on a negative, or one sign would imply the opposite of the other on negatives. This contradicts the readout. For weak input signs the same ordinary argument works with an extra $`2n`$ gates to test and gather the raw pairs as well. The generated exact witness works for the lower bound under either convention.

**Active loss with exact inputs.** For a positive $x$ consider all true signals of the candidate including the true raw literals. For each such signal $g$, and separately for each raw position $j$, require a negative with $`g(y)=1`$ and $`y_j=x_j`$. This is necessary by propagation and rejection of the opposite literal. It also suffices by the [greatest exact family](charging-only-true-gates-on-sat-permissions.md#reconstruction-by-the-greatest-exact-family), which accepts a trace precisely if all those individual matches exist. Consequently, in the absence of a survivor we may read out the OR of every signal-literal pair absent on negatives. Conversely, compute both rails of the $t$ charged bits and gather both signs into a single output by ORs for at most $`4t`$ gates overall. A term witnessing a positive would require one accepted sign to imply a rejected opposite raw literal, a contradiction. If either exact readout uses zero gates there is a raw pair obstruction at every positive and hence no exact witness.

**Active loss with weak inputs.** Now use the family of all nonempty traces. It works if every true signal at $x$, including the true raw literals, has a nonempty trace. This is necessary for every witness by propagation. So the OR of signals with empty trace suffices in the absence of survivors. The converse pays for both rails and the OR, including the original literals if used. If each literal occurs on a negative the additive $`2n`$ is unnecessary.

The [Lean pair proof](../lean/ChargedFeaturePairs.lean) checks witness generation, the compatibility implication for a circuit supplying both signs and terminal tests, and the forbidden-pair readout. The [active projection lemmas](../lean/ActiveFusionProjection.lean) check the greatest exact family and selection of a forbidden raw partner. The gate counts, including gathering, are handwritten.

## Charging the readout

Let $`q=2(n+t+1)`$. Any two-feature readout can be implemented with
```math
O(q^2/\ln(2+q))
```
additional binary gates. View the chosen terms as a zero-one matrix between two copies of the signed features. Group rows into batches of $`\max(1,\lfloor\frac12\log_2 q\rfloor)`$. Precompute all subset ORs in each batch by adding one row at a time to previously computed ORs. Then take one subset per batch in each column, conjoin the result with its column bit, and OR across columns. The table cost is $`O(q^{3/2})`$ and the column cost is $`O(q^2/\ln(2+q))`$. Both rails of paid signals cost at most $`2t`$ gates. With a raw partner, group just the $`2n`$ raw rows to obtain $`O(q n/\ln(2+n))`$ gates instead.

For the growing graph example each of the $m$ disjoint diagonal triples must have at least two of its raw inputs used by some paid gates in any two-feature solution. Otherwise a term covering just that triple on the minimum positive cannot depend on all three bits. Indeed if two untouched raw bits are needed separately they exhaust the term. Hence $`R_2\ge m`$ by counting input slots, while $`R_1\le m`$ by computing all row pairs. This attains the indicated order of loss from the free readout even with active exact witnesses.

For the actual permission encoding, $`n=8\binom v3`$ and a zero requires the corresponding clause. Fix any integer exponent $k$. A successful adaptive rule at budget $`n^k`$ excludes that many binary gates. Conversely a failure through that budget gives an actual circuit of size $`O((n+n^k)^2)`$ by the readout bound. Thus each adaptive criterion, required for every fixed exponent at arbitrarily large lengths and with the exponent allowed to change in the reduction, is equivalent to **SIZE**. A linear or even quadratic example alone cannot prove it. A bank that computes affine elimination on the promise, including all its cancellations, is a legal bank in the criterion.

### Many candidate circuits sharing the same signals

For a class of banks take the union of the feature lists. If a positive matches every pair in this union on negatives, the resulting single witness works simultaneously for all the circuits. Conversely, if each bank tests both signs as above, any common survivor implies this joint compatibility, including for signals belonging to different banks. The same statements for the active rules follow using their respective partners and including both rails. Thus testing even exponentially many candidate wirings made from a fixed polynomial collection of jointly computable signals leaves one common survivor whenever the target exceeds the cost of that bank and its readout. A union of cheap banks can itself be expensive.

### Keeping a specified output in the ordinary test

The simple converse for $`K_2`$ used complementary gates. On permission inputs one can preserve a fixed output $H$, allowing the gate budget for that output in addition. For polynomially many charged signals select a power of two of addresses, repeating signals if needed. Reserve the address field and one bit $l$ in the cube of permissions satisfied by the all-zero assignment. Let $`E_0`$ contain one such positive for every address and value of $l$, fixing the other bits. Assume $H$ accepts these points if sensitivity is desired. Each address and value also occurs on a negative with every clause on a disjoint triple compulsory.

For feature $`T_i`$ at address $i$ use $`b_i=T_i`$ off $`E_0`$. On $`E_0`$ use the two hardwired values of $`T_i`$ at its own address selected by $l$. With $`A_i`$ the address predicate and $`D_{ir}=A_i\land[l=r]`$, test
```math
C_{ir}=(T_i\lor(D_{ir}\land\neg b_i))\land
       (\neg T_i\lor(D_{ir}\land b_i)).
```
This equals $`D_{ir}`$ everywhere. The tests have distinct nonempty traces. If both signs of $`T_i`$ are accepted then the terminal for $`r=1-l(x)`$ has an ordinary loss, since its output is contained in a rejected literal. That gate is false at $x$. Conjoin the OR of all terminals with $H$. The output equals $H$ everywhere. At each representative point the corresponding terminal matters, and changing the corresponding logical feature consistently on both rails changes the output with the hardwired comparison held fixed. Use separate copies of the computation of $H$ and the feature bank. The extra cost beyond those copies is linear in $n$ and the number of terminals by sharing the subcube indicator and a binary prefix tree. Semantic simplification can remove this entire comparison. The [mask argument](how-many-distributions-are-needed-to-count-boolean-gates.md#keeping-the-affine-decision-and-distinguishing-the-tests-on-sat) uses a different guard to make the **sampled signals** distinct too. There the same output identity holds for every fixed $H$ rejecting both reserved negative cubes, since the selected comparison agrees off their union. The sensitivity statement also needs acceptance on the representative cube. A hypothetical SAT decider of smaller size would meet both conditions.

## The affine control under a restricted optimization

The [bank experiment](../experiments/reading_two_literals_of_a_shared_permission_circuit.py) gives a finite cost check. It uses the same $1024$ restrictions of the $211119840$ physical inputs as the [shared elimination test](../experiments/sharing_boolean_elimination_under_the_affine_permission_guard.py), with $362$ positives. Optimize only over banks generated by positive conjunctions of the ten source bits. The readouts may still use either sign. Gate counts here are for one bank before the readout, so the dual and gathering bounds above still apply.

| Readout for which the bank was optimized | Charged ANDs | Positives covered by arbitrary pairs | By a raw partner | By a lone signal |
|---|---:|---:|---:|---:|
| Any two features | 14 | 362 | 232 | 0 |
| One raw partner | 19 | 362 | 362 | 0 |
| Single features | 28 | 362 | 362 | 362 |

Each entry counts the union of all allowed terms having no negative hits. For the lower checks, at a minimum positive the positive factors of a term must cover its entire support. A negative factor true there will stay true when deleting a bit. Thus only submonomials of the fourteen minimum positives need be generated, with one flag per product. Every selected flag needs two available proper children with that union, allowing overlap. In the first case one can replace each full minimum product by the two factors at its root and omit the gate. In the second, allow a full product or one missing just one input. In the third, all fourteen full products must occur. Removing their roots yields the first case, and adding them to the first case suffices. These arguments give both directions of each reduction. Z3 4.15.4 reports infeasible at $13$ and $18$ gates on $223$ and $237$ flags. The matching networks are checked by direct evaluation. These are finite solver checks without independent UNSAT certificates.

Without the monomial restriction a simpler component count gives at least seven gates here. Join raw-input components whenever a gate combines them. Every signal then depends only on a single final component, so every minimum support must meet at most two components. Of the partitions of ten names, exactly two with three parts and none with more satisfy this. The restricted optima above make no stronger unrestricted claim.

The finite guard uses one true representative in each of $32$ five-bit bins, synthesizing membership explicitly. It adds $1130$ gates including the last AND to the $99669$ gates of the specialized affirmative computation. All $32$ terminal traces were distinct and nonempty and all individual terminal and feature interventions were checked. This particular circuit agrees with the projection. It has no correctness promise off the restricted rows.

## Prior comparison and verification

[Cavalar and Oliveira, arXiv 2503.14117, Definitions 19 and 21 and Theorems 22 and 24](https://arxiv.org/pdf/2503.14117#page=12) compare covers by arbitrary pairs to intersection complexity with unions free. Their above-point condition accepts the true generators. Their canonical filters in the graph example, Claim 41 and Lemmas 42 and 43, already use an upward closure and disjoint pairs. Here the paid object is a single Boolean network with both operations charged. The uncharged terms arise when one asks whether that network defeats **every** distribution. The notes on Fusion already propose choosing the law after seeing the candidate. The change to that proposal is the actual free readout and cost, including the same-budget counterexample. Priority beyond these comparisons remains open.

Run the two new experiments with `python3 -B`, with Z3 for the larger one. Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` check `ChargedFeaturePairs` after `CompactFusionMasks` with `--trust=0 -DwarningAsError=true`. The dependency reports use only `propext`, `Classical.choice` and `Quot.sound`. The growth estimates, small decision lower bounds, guard and cost comparisons are handwritten. No implication from a restricted lower bound to a general SAT lower bound is assumed.
