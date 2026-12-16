# Holding several gate answers from one unsatisfiable input

There is a single law of satisfiable permission inputs with the following property. Fix a polynomial bound on the number of Boolean names. They can include all signals in an arbitrary shared circuit, their complements, and even extra functions of unbounded cost. Fix these names **before** the draw. For each such list, except with probability $`2^{-\Omega(v^{3/4}/\log v)}`$, the following holds.

* Even after seeing the positive input, choose any common binary affine condition of rank at most $`r=\Omega(\sqrt v\log^2 v)`$ through it. This can include actual input readings. A questioner may retain up to $`w=\lfloor v^{1/4}/L^4\rfloor`$ answers at once, where $`n=8\binom v3`$ and $`L=\lceil\log_2 n\rceil`$. Questions may depend on the full history. Answers can be forgotten in any order and the game can last arbitrarily long.
* The respondent can always produce answers such that **each retained tuple comes from one genuine unsatisfiable input satisfying the condition**. Every asked permission that is one in the positive input must receive answer one. We identify both signs of an input with the same question, complementing the answer if required. An answer need not persist once forgotten.
* For any polynomial circuit with a failed accepting proof at each positive, keep its actual names. Any such response strategy needs at least $`2^{w-2}`$ distinct backing negatives. The splits giving this bound occur at negated leaves **in the chosen failed proofs**. They can depend on the current answers, and the positives at which those proofs are taken can grow along a branch.

Here a zero permission requires the clause. A positive and a negative mean a satisfiable and an unsatisfiable catalogue input. Failure in the third assertion means that some visited name is absent on all negatives. It holds for every proof in an exact decision circuit. We also allow covers with false positives and competing supported proofs on the same positive.

No single negative can preserve all the positive bits of a satisfiable input. A held tuple only has to preserve the ones among its questions. In particular **the gate answers need not match their values in the positive computation**. The respondent can always answer zero on a dead gate. The result concerns how consistently those answers can be maintained against all checks on small sets of names.

## Eliminating partial answers

Use a monotone projection of the catalogue to a cube of free bits with copies and constants, specified below. Require all the backing negatives to be in this projection, and include the free-bit questions as well as the original names. The condition $H$ pulled back to free bits need only contain a point above the free sample $Y$. The claim with this relaxation uses its projected rank. More generally each negative can admit an arbitrary nonempty set of joint Boolean labelings of the helper names, fixed before sampling. Each held answer tuple must be extendible on its supporting input to one such labeling. Actual original gates use their ordinary deterministic values.

Make a table for every partial answer on at most $w$ names, including the empty answer. Delete an entry if any of the following applies.

1. No negative in $H$ realizes the entry.
2. The entry gives a raw permission zero where the positive input is one. Apply the same requirement to the free bits.
3. Some restriction has been deleted, or the entry has size below $w$ and neither answer to a particular further question survives.

Iterate the last rule to stability. If the empty entry survives, one can retain a surviving entry throughout all questions and erasures. If it is deleted, there is no strategy, by induction on deletion rounds. The procedure computes the largest possible family. Even if a smaller strategy is history dependent, the union of its possible positions closed under erasure is such a family.

With the initial absence flags in rule 1 given, deletion of the empty entry is **monotone** in the positive raw bits and the flags. It uses a fixed monotone circuit of size $`2^{O(wL)}`$ including all its flags. Indeed the number of entries has this bound, there is at most one round per entry with strict progress, and even checking every pair of entries in each round has this order. The flags themselves can be arbitrarily difficult to compute. A true flag is the assertion that a fixed error set contains no point of $H$. Its error set consists of the negative words realizing that exact tuple, **before imposing** $H$.

The related proof systems are useful comparisons. [Atserias and Dalmau, Theorem 2](https://www.cs.upc.edu/~atserias/papers/width/ccc03.pdf#page=4) give the correspondence between the Boolean pebble game and resolution width. [Bessiere, Katsirelos, Narodytska and Walsh, Theorem 2](https://cgi.cse.unsw.edu.au/~tw/bknwijcai09.pdf#page=4) give the polynomial equivalence between consistency checkers implemented by CNF propagation and monotone circuits. We grant these comparisons. Here the forbidden tuples may change after the sample through an arbitrary common affine condition. Specifying the actual circuit for the positive and granting all valid local constraints on negative labels is part of the test.

## Simultaneous control of the flags

The [overlap calculation](charging-overlaps-instead-of-listing-all-affine-sections.md) applies to this monotone deletion circuit as follows. In a proposed failure, put in the free sample $Y$ and the absence flags selected by its condition $`H_Y`$. If deletion succeeds, choose one monotone proof of that fact, carrying the true flags used in this proof. Each used flag has error zero on $`H_Y`$. We rule out these witnesses together without paying for a list of conditions.

Use the same two ranks, standing spaces and potential as in the overlap calculation. The only new monotone comparison is the one for the term step. On a current space $W$, put each flag to one if its fixed error set has density at most $`1/(8S)`$ on $W$, to zero otherwise. Keep fixed and active positive bits, substituting zero for positive pivot inputs. Here $S$ bounds the circuit and the number of flags.

The comparison accepts each retained sample whose used flags have only small error. On a uniform point of $W$ that is a negative and avoids all errors of the flags set to one, take any of its allowed joint labelings. None of the restrictions of this labeling can be deleted. All the positive demands put into the comparison are satisfied, since we only lowered some bits. All flags set to one are valid against this labeling. Thus the uniform acceptance probability is below one half as soon as SAT probability on $W$ is below $`1/4`$. The alternative case in the overlap proof is a common used flag with a large error set. The section densities vanish on that set, giving exactly the reference choice, pivot scan and signed restriction of that proof.

Here are the parameters that let the circuit be larger than polynomial. Use all logarithms to base two. Set
```math
a=wL,\qquad k=8aL,\qquad
B=\left\lfloor \frac{v^{3/4}}{512 wL^2}\right\rfloor ,
\qquad
r=\left\lfloor\frac B{1000(A+1)}\right\rfloor ,
```
where $`A\ge1`$ is a fixed constant with $`S\le2^{Aa}`$. Use a prime $p$ between $`\lfloor v^{3/4}\rfloor`$ and twice that integer. Use the same $B$ independent polynomial images of order $k$ with degree below $`2a`$, conditioned on distinct values. Take the same three-bank projection in each block. The bank cost stays below $`v/2`$ in sum for large $v$. The additional arithmetic and all pair checks cost
```math
O\!\left(B(ka\log^2 p+k^2\log p)\right)=O(v/L)
```
since $`w\le v^{1/4}/L^4`$. The discarded probability per block is at most $`k^2/p=o(1)`$. A specified set of at most $`2a`$ ones in one block costs at most $`\theta=2k/p`$ per position. Uniform SAT probability is at most $`2^{-6BaL}`$.

For clarity, change the [short term list](revealing-positive-terms-to-charge-an-adaptive-parity-condition.md#a-short-list-of-terms-from-a-monotone-circuit) to use $`T=wL^3`$ and $`\epsilon=2^{-aL}`$. The robust sunflower bound in [Cavalar, Kumar and Rossman, Theorem 1.3](https://arxiv.org/pdf/2012.03883v2#page=4) at rate one half permits the threshold $`T^j`$ at length $j$ because $`T/\log(a/\epsilon)`$ tends to infinity. At most $`2T^a`$ terms remain at any gate. There are at most $`S(4T^a+4T^{2a})`$ opportunities for compression or discarding. The compression error on fair inputs is $`o(1)`$ since $`\log T\le L/12`$ for large $v$. Consequently the short nonempty list covers all accepting inputs of the comparison. Counts by length are at most $`T^j`$ for $`j\lt a`$ and $`2^{(A+4)a}T^{2a}`$ at $a$, including the recorded truncations.

Let $`\lambda=\log(1/\theta)`$. A term can still be chosen to gain at least one unit of potential per record. For shorter terms use $`\lambda\ge\log T+\log(2a)+1`$. At length $a$ use $`\lambda\ge2\log T+A+4+(\log(2a))/a+1`$. Both follow from the formulas, in particular $`p/(2kT^2)`$ grows at least as a constant times $`L^4`$. Also $`\lambda\ge\log(2r)+2`$, so the same scan cost works. No witness is asked to prescribe an entire block before its quota. Finishing a block fixes only its additional ones in $W$.

At most $`Ba/4+Bk/4`$ bits have been fixed before the recording threshold. The extra log SAT cost for signs is at most $`2r`$. This keeps uniform SAT probability below $`1/4`$. A completed equation step costs at most $`(2A+9)a+t+D`$ beyond its paid discoveries in the notation of the overlap proof. The sum of the overlap dimensions $t$ and the sum of the effective drops $D$ are each at most $r$. Allowing a last unfinished step, the total charge stays below $`Ba/20`$. The event of any choice of $H$ deleting the empty entry therefore has probability at most $`2^{-Ba/5}`$, as claimed.

Equivalently, on the successful samples one may take all clauses on up to $w$ names valid on the negative table after imposing $H$, and add units for the positive bits of $Y$. No resolution refutation has width below $w$. Indeed a position falsifying a resolvent of width below $w$ can add the pivot and retain the falsification of one parent, then erase extras. It cannot reach a falsified axiom. Here the whole table need not have a short representation, and this conclusion holds even for an unsatisfiable collection of the stated clauses.

## The split occurs in a reached failed proof

Include every actual circuit name and all the free-bit questions. For a surviving position $s$ of size at most $`w-3`$, call a bit forced to one if the answer zero is unavailable in an extension by just that question. For an already held bit use its held value. Form $X$ by setting the forced free bits to one and the others to zero. It extends $Y$, so the projected catalogue input at $X$ is satisfiable. It may be outside $H$.

Take **any** failed accepting proof at that input. At any first dead name in the proof the answer zero is available above $s$. Extend by this name and both operands. Some operand of a rejected AND must be rejected on the genuine row supplying this triple. At a rejected OR both are rejected, in particular the one selected by the proof. Erase the other questions and keep just the original $s$ and the chosen rejection. Descend the actual proof in this way. Reuse of a name in other parts of the proof causes no difficulty. At each step we need only the retained position and three questions.

The descent ends at a true source receiving answer zero. It cannot be constant. It cannot be a positive copy, since every one in $X$ is forced. It is a **negative** copy of a bit that is zero in $X$. Both answers to this free bit are possible above $s$. One follows by construction of $X$, and the other by querying the bit with its rejected negative literal.

Keep that raw bit in the position and recurse separately at both resulting answers. Forced ones stay forced under extension by restriction closure. Thus the successive positives can only grow. At each node the proof may be chosen afresh from those actually failing at that positive. Positions in different branches disagree on a retained raw bit. Even when one input supplies many helper labelings, every pool of negative inputs backing all these positions must contain at least
```math
2^{w-2-|s|}
```
distinct inputs. Take the empty position for the full bound. For an exact decision, the clause collection above is now inconsistent even with the actual gate truth tables alone, the projection identities, output zero and positive units. A complete assignment respecting the units would already make SAT true.

This is a price of **jointly extendible** answers. The [two-negative example](maximum-affine-cost-with-two-supporting-negative-inputs.md) supplies individual support for every earlier name in a fixed computation and does not supply such an answering strategy.

## A sharp obstruction to counting the backing inputs as gates

Here is another law, with one special projection, and the list restricted to the actual names of the constructed circuit. Fix a power of two $h$ with $`h^2=O(n)`$ and $`h\ge4`$. Take the permission word consisting of just the forced omissions for the all-zero assignment. On $h$ different triples make the corresponding permissions $`A_1,\ldots,A_h`$ free. On other triples take $`(h+1)\log h`$ formerly zero bits as free binary addresses of $`h+1`$ pigeons in $h$ holes. There is room for these choices for large $n$. The rest is fixed. On this projection SAT is exactly the AND of the $A$ bits. When one vanishes, all eight clauses at that triple are required. Use the positive sample with all $A$ bits one and all addresses zero.

Start with **any** exact solver $C$ on the full signed catalogue. Check membership in the projection by one conjunction $M$ of fixed literals. Feed one copy of $C$ the all-zero word when $M$ holds and the original word otherwise, by masking each literal separately or using its paid dual. The all-zero word is unsatisfiable. OR this copy with the conjunction of $M$ and
```math
\bigvee_{j=1}^h\ \bigwedge_{i=1}^h (A_i\land B_j),
\qquad B_j=[\text{at least two pigeons choose hole }j].
```
Keep the displayed inner gates. Compute all equalities of each address to a hole by one prefix tree per pigeon, and count up to two by a scan per hole. The circuit costs the original size plus $`O(n+h^2)`$. Some collision always exists, so this is an exact decision on the original cube.

With only these names one can keep any $`h-1`$ answers. Use the elementary partial matching strategy, comparing the binary pigeon queries in the [proof of Lemma 9 on binary pigeonholes](https://arxiv.org/pdf/1809.02843#page=13). A question can require one of the following.

* Report a fixed value on the projection or a value depending on just one $A$ bit. Answer as if the $A$ bit were one. This covers the membership check and the input masking, including any dual names. The solver copy has only fixed inputs.
* Read a function of one address, including any prefix of an equality test. Keep a match for this pigeon.
* Evaluate a counter for one hole. Keep a match for this hole, responding as if exactly its matched pigeon uses it. A masked $A$ gate or a conjunction inside this hole's group is zero and can be answered with this same match.
* The outer disjunctions are zero on every negative in the projection, since every completed group requires all $A$ bits. No match is needed for them.

Keep only pairs required by a held question. When a new question needs an unmatched pigeon or hole, match it to an unused counterpart. There are at most $`h-1`$ pairs after the question. Realize all the answers by sending every unmatched pigeon into one unused hole, and setting one unqueried $A$ bit to zero. This is a genuine negative in the projection. With $h$ questions holding all $A$ bits exposes the failure immediately. Adding the missing unmasked prefix ANDs as helper names gives a loss with just three questions by forcing successive partial products. Thus the order of quantifiers matters. The small circuit control has a **particular** projection vulnerable to a change of the list. The high probability theorem starts from an arbitrary **fixed** list and then draws the sample.

## Tests and limits

The [signed circuit test](../experiments/splitting_a_visited_negative_literal_in_a_local_response.py) uses all 80 permissions for five truth variables. Z3 checks the whole decision, and direct evaluation checks 16,384 inputs on the projection, including 1,024 positives. There are 482 ANDs and 124 ORs. The program checks all 381 partial matches of size at most three for four holes, 980 extensions and 1,524 comparisons with genuine negatives. One additional name $`A_1\land A_2`$ lowers the first losing capacity from four to three. The program checks that both readings of that name still occur in the stable two-question table.

[Lean](../lean/ChangingALiteralInEveryVisitedFailedProof.lean) checks `LocalSplit.branch` for a selected proof in a shared DAG under the possible answers at a position. [The count](../lean/CountingActualRowsAtASplitOfTheRememberedAnswers.lean) checks `Strategy.pay` for distinct negative inputs. The table construction, distributional estimates, circuits and interpretation are by hand. An archive of `92815843b` passed all six Python tests of this investigation and built fifteen modules including these two with Lean 4.19.0, `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The printed axioms are contained in `propext`, `Classical.choice` and `Quot.sound`.

The backing rows are a resource only when one must store explicit inputs. Even the partial matching control gives many rows from a short rule. A shared circuit is not required to materialize them. The width conclusion concerns proofs from the stated local constraints. It does not limit the size of unrestricted resolution proofs, or establish the [missing gate bound](../OBLIGATIONS.md). The main argument and its priority have not been independently reviewed.
