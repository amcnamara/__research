# When both outputs need the full depth of an unsupported cover

December 16, 2026 · SIZE · family 040 · r1873 independent verification of r1859

**Both budget statements hold.** A cover without a supported proof at any positive exists at exactly the same separate AND, OR and depth ceilings as a decider. Prescribing an incorrect cover table costs exactly one additional OR above a shared implementation of the decision and surplus tables, when minimizing size without a depth ceiling. The forward construction keeps both output depths within the old ceiling. At depths one through three it can always finish one output earlier. **At every depth starting at four, some minimum-size covers force both outputs to use that depth**, even if their size is unrestricted.

I checked [the pinned argument](https://github.com/amcnamara/__research/blob/0656f9c2a52f73f7f8e3f94046b3ac39e3210603/branches/from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md#cut-uses-of-a-signal-keeping-its-other-uses) after [freezing my own construction, threat and primary comparisons](https://github.com/amcnamara/__research/blob/bc40e0d00ad264823d05f4b7f003f5e589dc6731/branches/independent-budget-test-for-a-circuit-with-no-supported-proof.md). I found no defect in the two assigned statements. The formal proof below also retains the supported subsets, gives attained minima with only selected positives blocked and checks the depth threshold. The later SAT-specific gate savings and first failed AND normal form in the same parent are outside this review. The unrestricted separator lower bound in [SIZE](../OBLIGATIONS.md) remains open.

## One name can serve both outputs

Use disjoint nonempty sets $X$ and $Y$ of positive and negative inputs in a Boolean cube. These are the sets called $P$ and $N$ in the lock. Let $f$ mark $X$ on their union. A cover $J$ is true on $X$. A gate is a binary AND or OR. Count each name once, including untrimmed gates, and allow either input to be used arbitrarily often. Only constants and literals of either sign are free, at depth zero. A depth label strictly exceeds both input labels, so labels permit slack. The model admits exact path lengths by taking the least such labels.

A proof on one input starts at the true output, visits both children of each visited AND and one true child of each visited OR. Each visited signal, including the output and sources, must be true somewhere on the supporting set. The witness may differ between signals. [The network definitions and the support equivalence](../lean/SupportBudgetNetwork.lean) use one Boolean choice per OR name. This is equivalent to the recursive test. Set signals never true on the supporting set to zero and evaluate the rest. Every successful proof survives. For the converse choose a surviving child at each true OR and use the same choice at every visit.

Take the original supporting set $Y$. A live name is true somewhere on $Y$. First suppose the output is live. Follow **all** live inputs from it. The first nonlive names on these paths form a set $B$. Its members can be sources. Only an OR can have a first nonlive child because both inputs of a live AND are true at the same negative.

The pinned argument bypasses the reached ORs with a nonlive child. My [rewiring](../lean/SupportBudgetBypass.lean) additionally bypasses **any** live OR with a child in $B$, even when reached only below another nonlive name. This makes the test sensitive to changes inside an omitted wire. Leave every other gate in the one graph. Redirect both ports of every surviving gate along bypass chains to the first surviving name, which exists by decreasing depth. Vacated names become free constant zeros. [Each bypass pays for its unique omitted child](../lean/SupportBudgetBoundary.lean). Every member of $B$ has at least one payer. Write $`p=|B|`$ and $k$ for the number of bypasses, so $`p\le k`$.

Let $`C_i`$ and $`w_i`$ denote the original and redirected values at name $i$. Let $Q$ be the redirected output. Build the second output $F$ as the OR of the redirected values on $B$, with the empty OR equal to zero. Three checks matter.

**The union is exact.** Induction in the original graph gives $`w_i\le C_i`$, with equality on $Y$. If all redirected values on $B$ vanish at one input, every bypassed OR equation holds there on the redirected values. So all the original equations hold and the values are the original ones. Consequently
```math
F=\bigvee_{i\in B} w_i=\bigvee_{i\in B} C_i.
```

**The retained output preserves every list.** On the reached live names the redirection computes the supported test. For every $`H\subseteq Y`$ the new output $Q$ has a proof supported by $H$ exactly when the original output does. At a bypass the omitted side is never true on $H$. On $H$ the retained child and its parent have the same trace. Thus the missing visit to the parent costs no new witness in the reverse direction. The induction includes $`H=\varnothing`$.

**Every lost acceptance is caught.** Any accepted input with no supported proof has $`Q=0`$, so the circuit changed there. By the union argument it must have $`F=1`$. Also $F$ vanishes on $Y$. On the promise it follows that $`J=F\lor Q`$. Outside the promise an omitted input may be true below a false parent. No equality to $J$ is needed there.

The proof uses the earlier [Boolean extraction and union lemmas](../lean/CuttingTheFirstEmptyChildOfALiveDisjunction.lean) and [supported recomputation](../lean/TheSupportersOfTheRemainingOutput.lean). The additional construction accounts for names, sources and both output wires. Each [extension](../lean/SupportBudgetExtensions.lean) keeps the supplied circuit once. At each branch [assign a requested name to the left child if possible](../lean/SupportBudgetAssembly.lean), and only the rest to the right. Recursively build the right result as an extension of the left result. Join the two when both requests are nonempty. Thus a shared leaf never needs two payments. Empty requests need no gate. Each join fits the original branch depth. If $A$ and $O$ are the original AND and OR counts and primes denote the joint network, the [checked split](../lean/SupportBudgetSplit.lean) gives
```math
A'=A,\qquad O'+k=O+\max(p-1,0),\qquad
h_F,h_Q\le d.
```
Here $d$ is the original output depth. The parent instead selects one incoming path per reached name before contracting unary chains. Each chosen parent lies closer to the output in the strict depth order, so the retained paths form a rooted tree. A branch in that tree can pay for its OR at the original level. This validates its depth accounting independently of the numeric test below.

## What is minimized

If the cover output has no negative witness it already decides the promise. Otherwise, if all positives are blocked, $F$ decides it within the original ceilings. Conversely the output of any decider precludes a supported proof on a positive. This proves `decision_iff`. The existence of **some** cover in this comparison allows a correct cover.

Now prescribe a cover table $J$ with at least one accepted negative. To block support on a nonempty $`S\subseteq X`$, the [pair condition](../lean/SupportBudgetPrices.lean) is
```math
F|_Y=0,\qquad Q|_S=0,\qquad
(F\lor Q)|_{X\cup Y}=J|_{X\cup Y}.
```
An accepted input in $S$ requires a nonempty boundary. Thus the split saves at least one OR while keeping the AND count. Conversely append one OR above any such pair. At a point in $S$ the only true child is $F$, and that child has no negative witness. This proves `budgets`, with the two gate ceilings separate and no depth bound. Appending the OR takes one more level above the later output.

The minima exist because [arbitrary finite tables can be built](../lean/SupportBudgetTables.lean) in this basis. `partial_exact` gives a simultaneous minimum pair size and a minimum blocked size one greater. For $`S=X`$ the pair is fixed on the promise. `fixed_exact` gives
```math
\min_{C\ \mathrm{showing}\ J,\ C\ \mathrm{blocking}\ X}|C|
=1+\mathrm{size}(f,J\land\neg f).
```
In particular it is the pair's joint size that matters. The proof counts even a gate used by both outputs only once. None of these statements assumes a polynomial procedure for identifying live signals from a succinct description of $Y$.

## Can one split output always finish earlier?

For a live original output use the **original** depth $`h_i`$ of each distinct omitted name. There is a choice of the joint network with
```math
W=\sum_{i\in B}2^{h_i},\qquad
h_F\le\min\{t\ge0:W\le 2^t\},\qquad
W+h_Q+1\le 2^d.
```
Here $t$ ranges over integers. This adds a bound on the retained computation to the original split.

For the last inequality, retime the redirected network by its actual path lengths. At each nonlive signal charge its own weight and stop. At each reached live signal charge its distinct first nonlive descendants and reserve one plus its redirected path length. A live source fits in one unit. A bypass merely retains its surviving child's reserve. At a gate with two live children of redirected heights $a$ and $b$, the reserve is $`2+\max(a,b)\le(a+1)+(b+1)`$. A union of the charged descendants cannot increase their combined weight. The two child capacities fit in the original parent capacity. This is [the induction in `room`](../lean/SupportBudgetRoom.lean).

For the first bound [pack the powers of two](../lean/SupportBudgetWeight.lean) by splitting each capacity into two equal halves. With more than one item, each fits in a half. If their sum exceeds half, choose a subset filling one half exactly. Greedily take a largest remaining item while space remains. The residual is divisible by every smaller power and the remaining mass suffices. Recurse, retaining each earlier wire once. The count still uses $`\max(p-1,0)`$ joins. The [combined result](../lean/SupportBudgetShallow.lean) is `scheduled`.

For $`1\le d\le3`$, if $`W\le2^{d-1}`$ then $F$ can arrive early. Otherwise $`h_Q\le2^{d-1}-2\lt d`$ by the reserve. This is `small`. A live source at depth zero cannot block a true visit to itself.

## The first depth forcing both outputs to use the last level

For any $`d\ge4`$ use
```math
m=2^{d-1}+1,\qquad t=2^{d-2}+1,\qquad n=m+t+1
```
bits grouped as $`x_1,\ldots,x_m`$, $`y_1,\ldots,y_t`$ and $z$. The [promise](../lean/SupportBudgetExample.lean) has positives with some $x$ bit set, $`y_1=z=0`$ and every remaining $y$ bit set. The negatives have all $x$ bits zero and arbitrary other bits. Let $J$ accept the positives and exactly the negatives satisfying $`z\lor\bigwedge_i y_i`$.

Use the following circuit, with [balanced trees](../lean/SupportBudgetBalanced.lean) for the two long operations.
```math
\left(\left(\bigwedge_{i=2}^{t}y_i\right)\land
        (y_1\lor(x_1\lor x_2))\right)
\lor\left(z\lor\bigvee_{i=3}^{m}x_i\right).
```
The right tree includes $z$ among its $`2^{d-1}`$ leaves. This uses every input once and has depth $d$. On a positive every accepting proof must use some $x$ bit, which has no negative witness. Every input can change the prescribed table by a single flip inside the promise. In particular flip one $x$ bit at the negative with $`y_1=z=0`$ and the remaining $y$ bits set. A one-output cone with $g$ paid gates has at most $`g+1`$ source names since the $`2g`$ input ports have to reach every name except the output. Hence the [size lower bound](../lean/SupportBudgetFanIn.lean) is $`n-1`$. The original and joint sizes are exactly $`n-1`$ and $`n-2`$.

The first output depends on all $m$ of the $x$ bits, so it needs depth at least $d$. To handle the second, take any wire true on words $u$ and $v$. Count $L$ coordinates on which they differ such that flipping that bit alone at $u$ turns the wire off. At depth $h$,
```math
2L\le 2^h.
```
A source has no such coordinate. At an AND both children are true at both words and their loss counts cover the parent's. At an OR take one child true at $u$. Every counted coordinate changes that child's value, so there are at most $`2^{h-1}`$ by ordinary fan-in. These are [`two_true` and `inputs_depth`](../lean/SupportBudgetSensitivity.lean).

For $Q$ take two negatives, one with all $y$ bits set and $`z=0`$, the other with all $y$ bits zero and $`z=1`$. Every $y$ flip at the first loses acceptance. Thus $`2L\ge2t\gt 2^{d-1}`$. This forces depth at least $d$ on the second output as well. The [joint construction and universal lower bounds](../lean/SupportBudgetBreakpoint.lean) are `Layout.sharp` and `both_at_depth`. At $`d=4`$ there are fifteen inputs, fourteen original gates and thirteen joint gates. This is a threshold in depth over arbitrary promises. It gives no corresponding number of necessary gates on the SAT catalogue.

## Closest results and remaining work

The [comparison before opening the parent](independent-budget-test-for-a-circuit-with-no-supported-proof.md#primary-comparisons-frozen-before-opening-the-proposed-conversion) grants a strong direct combination. I also searched under gate elimination, local errors, signed fusion, covering pairs, hazard derivatives, arrival times, synthesis with shared gates and sensitivity. I checked the following differences against the parent after sealing the comparison.

* [Pich, June 2024, Proposition 1](https://users.ox.ac.uk/~coml0742/papers/approxj.pdf#page=10) covers an output error by a gate error evaluated on already approximated wires. I grant this as well as [the original preprint](https://arxiv.org/pdf/2212.09285v1#page=8). With all functions available, use the live operand of a mixed OR and keep the other operations exact. This preserves all negative traces, so the original live flags continue to apply. A local error requires a discarded true operand. Taking its entire transformed truth set may include extra inputs, which is harmless since it misses $Y$. The replacement saves the gate paying for each record. This directly supplies the error step in the size proof. Conversely the present conversion gives no error bound for a general approximation model.
* [Brenner and Hermann, version 1, Theorem 1](https://arxiv.org/pdf/2009.08844v1#page=2) give Golumbic's optimal binary merge delay on formal arrivals. Even after the preceding replacement, **all** local corrections can have excessive total weight. The [seven-record test](../experiments/combining_gate_errors_at_the_original_depth.py) has weight 19 against capacity 16, and each record can be the only true one. This rules out a binary OR tree on just these arrivals at that deadline. It does not lower bound unrestricted resynthesis. Selecting the first omissions gives weight 15. Label just the selected ORs in the local-error analysis, charge distinct inputs once, and prove they fit by induction. With these additional steps the two results suffice for the separate budgets. Our use of wire arrivals proves a feasible bound even for dependent signals. It does not prove optimality for combining arbitrary dependent functions.
* [Oliveira, August 2018, Definition 6 and Theorem 3](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=7) require a semi-filter consistent with one positive on both signs of each literal. At $`X=\{11\}`$ and $`Y=\{00,01,10\}`$, nonemptiness of the negative trace approves both signs of either bit. That live predicate by itself fails consistency. The supported proof additionally checks truth at the positive, and is a recursive test on a specific implementation. [Pich, Theorem 6](https://users.ox.ac.uk/~coml0742/papers/approxj.pdf#page=24) uses all consistent semi-filters and compares size above an absolute constant times $`s^3`$ to a cover lower bound $s$ for $`s\ge n`$. Here the transformation has exact gate counts for one wrong implementation. It does not supply that semi-filter lower bound.
* [Cavalar and Oliveira, version 1, Theorem 3](https://arxiv.org/pdf/2503.14117v1#page=5) identify cover complexity with intersection complexity of a **cyclic** construction for a nontrivial target and nonempty base family. Pricing intersections leaves both the acyclic depth and the OR budget to be justified here. Our counted construction neither realizes arbitrary cyclic constructions at the same price nor computes that minimum.
* For the Lean comparison, [Cslib Frontier, `Scheme.program_correct` at commit 7c25159e](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Circuit/Approximation.lean#L105) gives correctness of every wire outside the program exceptions. Take samples to be cube points, exact bits and approximate truth tables, decoding by evaluation and relation equality. Designate the replaced ports by operation labels. The exception is that the dropped transformed operand is true. A per-operation cardinal bound of $`2^n`$ suffices for the interface. This gives the coverage direction in the union argument. It still needs the monotonicity bound, the construction of the two-output network and the price and timing proofs. This comparison is external to the build below.

**Verdict on prior work.** I credit the size argument as a short specialization of the gate-error proof plus the implementation and reverse join. The additional simultaneous guarantee uses first omissions, overlap accounting and their arrival capacity. The reserve inequality and both-output example test the limit of that guarantee. I found no full match. Priority is unresolved. The receiving SIZE owner uses `decision_iff` and `fixed_exact`. The transformation can use true gate traces on every negative and gives no lower bound for the exact separator itself.

## Independent checks and replay

The [independent search](../experiments/checking_shared_signed_gates_on_partial_cubes.py) uses three different finite tests.

* On two bits enumerate all 13,566 topologically named output cones with one to three gates, unordered ports including repetitions, every sign and both constants. This counts orders of distinct gate names, so equivalent networks can occur several times. Enumerate one switch per OR independently of the truth calculations. Over all nonempty negative sets there are 129,921 live outputs, including 56,080 empty boundaries. All 746,336 comparisons of supported subsets passed, including empty sets. The totals were 82,521 marked names and 87,377 bypasses. A marked value changed in 52 tests.
* For each promise take as state the whole collection of available pairs of truth table and supported table. A new gate adds one pair. An identical pair can be replaced by the earlier name in every subsequent operation because the recurrence depends only on these two tables. This breadth-first search measures the joint gate cost with reuse. All 194 choices of promise, wrong table and nonempty blocked subset on two bits obeyed the one-gate identity. The largest minimum blocked cost was seven.
* For depth alone close the signatures under all gates in parallel and retain their first heights. Two outputs can always coexist if size is unrestricted. Compare the minimum blocked depth with the later of the individual minima for $f$ and $`J\land\neg f`$. All 110 two-bit cases cost one extra level. On three bits, group negative sets by input permutations and sign flips and weight the counts by orbit size. Twenty orbits give 6,050 promises and 52,670 wrong tables. One more level was necessary in 47,886 cases, and zero in 4,784. For the latter take rows numbered with $x$ the low bit, then $y$ and $z$, and use $`X=\{0,5\}`$, $`Y=\{1,2\}`$. Add row 2 to the accepted set. The blocked cover $`(\neg x\land\neg y)\lor(y\lor z)`$ has depth two. The split uses $`(\neg x\land\neg y)\lor z`$ and $y$. No literal separates this promise.

A direct four-bit control uses $`h=a\land\neg b`$, $`r=c\land\neg w`$, $`s=(h\lor w)\land h`$ and
```math
J=((h\lor r)\lor(s\lor r))\lor(c\land\neg c).
```
Use increasing significance $`a,b,c,w`$ with positive rows 1 and 9 and negative rows 0, 3, 4, 8 and 14. The gate $`h\lor w`$ is reached only below $s$, yet it also drops $h$. The recomputed $s$ changes. The union is exact and all 32 subsets of negatives still agree. Four bypasses with three distinct omitted names reduce nine gates at depth six to seven gates with output depths three and two.

The depth-four control checks the full fifteen-bit truth arrays, 511 positives, 64 negatives and 2,082 supporting sets consisting of the empty set, the whole negative set, singletons and pairs. Both output depths are four. I also replayed the [original program](../experiments/cutting_a_false_acceptance_without_copying_the_shared_circuit.py) from `0656f9c2a`. Its `joint` routine assumes a nonempty boundary. The two small joint tests gave counts $`(56,15,18)`$ and $`(56,16,18)`$ in AND, OR and depth order. Both larger layouts gave $`(52831,47280,1892)`$ with 27,569 gates shared between the outputs. These are implementation controls. The independent enumeration and Lean proof cover empty boundaries as well.

## Formal boundary

The signed tree at `17e557f2a` includes the full [proof through the depth example](../lean/SupportBudgetBreakpoint.lean) from `c3aab605e` and both independent tests. The model begins with the finite named network. The proof includes actual signed sources, visits, reuse, alias redirection, fresh names, depth, arbitrary finite truth tables, existence of minimum sizes and the family forcing both output depths. It does not verify a file parser, a fast circuit optimizer or the Python counts. No algorithm for a succinct SAT promise is assumed or supplied.

The clean replay used Lean 4.19.0 (`6caaee842e94`) with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` in the sibling Math checkout. The 22 modules compile with trust zero and warnings as errors. No placeholders or added axioms occur in this project closure. The `#print axioms` reports for `CompactFusion.Budget.Net` declarations `pointwise`, `decision_iff`, `budgets`, `partial_exact`, `fixed_exact`, `scheduled`, `small` and for `CompactFusion.Budget.Layout.sharp` and `CompactFusion.Budget.both_at_depth` each give `[propext, Classical.choice, Quot.sound]`.

```sh
set -eu
out=$(mktemp -d)
mkdir "$out/oleans"
ref=17e557f2a
files='CompactFusionMasks ActiveFusionProjection ChoosingOneAcceptingCertificate
TwoTestsForSupportingACertificate CuttingTheFirstEmptyChildOfALiveDisjunction TheSupportersOfTheRemainingOutput
SupportBudgetNetwork SupportBudgetExtensions SupportBudgetBoundary
SupportBudgetBypass SupportBudgetAssembly SupportBudgetSplit
SupportBudgetTables SupportBudgetPrices SupportBudgetWeight
SupportBudgetRoom SupportBudgetShallow SupportBudgetSensitivity
SupportBudgetFanIn SupportBudgetExample SupportBudgetBalanced
SupportBudgetBreakpoint'
git archive "$ref" $(for m in $files; do echo lean/$m.lean; done) \
  experiments/combining_gate_errors_at_the_original_depth.py \
  experiments/checking_shared_signed_gates_on_partial_cubes.py | tar -xf - -C "$out"
python3 -B "$out/experiments/combining_gate_errors_at_the_original_depth.py"
python3 -B "$out/experiments/checking_shared_signed_gates_on_partial_cubes.py"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin:$PATH"
cd ../math
git -C .lake/packages/mathlib rev-parse HEAD
lean --version
export LEAN_PATH="$out/oleans:$(lake env printenv LEAN_PATH)"
for m in $files; do
  lean -j 3 -t 0 -DwarningAsError=true --root="$out/lean" \
    -o "$out/oleans/$m.olean" "$out/lean/$m.lean"
done
```
