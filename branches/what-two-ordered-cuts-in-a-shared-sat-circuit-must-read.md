# What two ordered cuts in a shared SAT circuit must read

Use the signed permission catalogue and the binary AND and OR model of the [two-path comparison](what-two-positive-paths-through-one-gate-must-decide.md). This gives a test at arbitrary size, then a constraint on the incoming signs at **every polynomial budget**. The latter will also apply to decision circuits extracted from [individual failed proofs](charging-only-the-inputs-used-at-a-first-unsupported-conjunction.md) if their union fits in that budget. Paths refer to the actual circuit receiving the test.

## A middle value

Take distinct positions $`i,j`$ in that order. Keep all other bits fixed on a square and write $`f_{ab}`$ for the decision at $`x_i=a,x_j=b`$. Suppose $`f_{00}=0`$ and $`f_{11}=1`$. On the row $`01`$ let $H$ and $K$ be two names, possibly the same. Assume the following.

* Each path from the **positive** source of $j$ to the output meets a name implying $H$ on this row.
* On this row $H$ implies $K$.
* Each path from the positive source of $i$ to the output meets a name implied by $K$ on this row.

Then
```math
H(01)=K(01)=f_{01}.
```
If the answer is true, pass to $`00`$. The output falls. At a falling gate some operand must fall. Following such operands ends at the positive literal of $j$. The intercepted name was true, so $H$ and $K$ are true. If the answer is false, pass from $`11`$ to $`01`$ instead. Some name on a positive path of $i$ that is implied by $K$ is now false. Both $K$ and $H$ are false. The proof permits arbitrary reuse and negative bypasses.

[Lean](../lean/ComparingDifferentCutsOnTwoPositivePaths.lean) proves `CompactFusion.DAG.Ordered.read` and `both`. The latter follows any further change at these middle values to both names. The intercepting sets can change with the input. For the applications $H$ and $K$ themselves are fixed across the tests used.

In particular, if all positive paths of $j$ pass through $H$ and all positive paths of $i$ pass through $`K=A\lor H`$, we need no hypothesis about a third label. Program $`x_i\lor(x_j\land F)`$ by swapping the labels in the [two-mode test](what-two-positive-paths-through-one-gate-must-decide.md#two-tests-for-a-deep-positive-path). The middle row supplies $F$ directly. Thus on the residual problem of that note both cones cost at least $`3m-O(E)`$ gates. This works even if $H$ receives a positive path of $i$. The earlier need for a third missing input concerned an attempted complementary read at $`11`$. In that test the premise excluding the third positive path is actually impossible.

## Exactly which third positions are forced

For now take **all** catalogue inputs, with fixed $`H,K`$ satisfying the three conditions on every eligible square. Say another label $k$ is compatible when some truth assignment $`\beta`$ satisfies clause $i$ and falsifies both clauses $`j,k`$. Then a middle response depending on $`x_k`$ while both endpoint tests hold at both settings exists exactly for the compatible positions.

Necessity follows by taking any satisfying assignment at the true middle answer with $`x_k=1`$. It satisfies $i$. The low endpoint and the false middle answer with $`x_k=0`$ force it to falsify $j$ and $k$. Conversely choose $`\alpha`$ falsifying $i$ and satisfying $k$. This is possible for two distinct signed clauses on triples, even on the same underlying triple. Apart from the three free permissions, allow exactly the omissions needed by $`\alpha`$ or $`\beta`$. Every other assignment differs in one coordinate from each of them. A triple containing these two coordinates, or the single common coordinate, excludes that assignment by the corner it falsifies. To justify using this observation when all three positions are freely set, note that $i$ and $j$ are both among the omissions needed by the two words, and so is $k$. No newly permitted corner is outside their union. Now $`\alpha`$ supplies the upper endpoint even when $k$ is required. The low endpoint fails even when $k$ is permitted, and $`f_{01}=x_k`$.

Both $H$ and $K$ must therefore receive a path from the **positive** literal of every compatible position. This conclusion uses no size bound. In a residual problem with a reserve, the same forced path holds for every free $k$ disjoint in underlying variables from $`i,j`$. Use the two-mode test with $`F=x_k`$, leaving every data bit except the three at one. A gate frozen by a separate data bit at one cannot transmit the change.

## Negative paths at polynomial size

Fix a polynomial size bound in $`n=8\binom v3`$. Outside a set of
```math
O((\log n)^2(\log\log n)^2)
```
**truth variables**, both names must also receive negative paths from compatible positions. More precisely every compatible position missing such a path to either name has its entire triple in that set.

Treat one name. Include all variables of $`i,j`$ in the exceptional set. For each other variable $u$ touched by a missing compatible position choose one such position $`k(u)`$ containing $u$. On a uniform truth assignment the event that $i$ is satisfied and $`j,k(u)`$ both false has probability at least $`2^{-9}`$ by compatibility. Thus at least a $`2^{-9}`$ fraction of the chosen variables work with a common assignment $`\beta`$. On those variables draw arrows from $u$ to the other variables of its selected triple if present. Every induced undirected graph has average degree at most four. Retain an independent set of at least a fifth by removing one vertex of degree at most four and its neighbours at a time. Now each selected clause has a private variable, and the other literals of all selected clauses are false together at $`\beta`$.

Use [Cavalar, Kumar and Rossman, version 2, Theorem 2.19](https://arxiv.org/pdf/2012.03883v2#page=12) on a prime number $p$ of switches. The Harnik–Raz function of [Section 2.2](https://arxiv.org/pdf/2012.03883v2#page=5) asks whether the permitted positions contain the image of a polynomial of the indicated degree on a given domain, with image larger than half that domain. It has a polynomial verifier in $p$, by evaluation and counting distinct values. The monotone circuit cost is $`2^{\Omega(\sqrt p/\log p)}`$. Choose a prime between a sufficiently large constant times $`(\log n)^2(\log\log n)^2`$ and twice that quantity, depending on the size exponent. This exceeds the budget in monotone cost. If the independent set has $p$ members, retain those switches.

Use a mode bit and fresh variables. In the upper mode require clause $i$ to be false by fixing its variables, and satisfy all switches by their private literals. In the other mode require $i$ true and $j$ false by using $`\beta`$ on their variables. Fix all nonprivate switch variables at $`\beta`$ as well. For each switch the private literal is false exactly when a new verifier input bit there is one. In this mode require the verifier to accept the new input. Thus these input bits are at most the switch permissions, and by monotonicity of the Harnik–Raz function feasibility is exactly its value on those permissions. The low endpoint fails in both modes. The upper mode is always possible at $`11`$, and at $`01`$ only the verifier mode is possible.

All controls can use proper ternary clauses touching fresh variables. Pin variables conditionally with mode and pad literals, impose the private literal relations with the mode and the fresh verifier bit, and gate the final verifier test by the mode. Ordinary gate definitions with fresh outputs stay total in either mode. Fresh variables suffice because $`p^{O(1)}=o(v)`$. All other unused permissions are one. The name under consideration is now a monotone circuit on the switches because no selected negated source reaches it. This contradicts the lower bound. The estimate follows for each name separately, then for their union.

## A layout that omits both signs when possible

Suppose a decision circuit of size $s$ is available. Let $V$ contain all variables of $`i,j`$ and have size $b$. We can make both names ignore incompatible positions entirely and omit the negative literals of all compatible positions inside $V$, at cost $`O(2^b(s+b^3))`$. The polynomial-size comparison at $`b=O(\log n)`$ is conditional on having the starting polynomial circuit.

Let $R$ ask for an assignment satisfying $i$ and falsifying $j$, respecting all other requirements. Enumerate the assignments on $V$ with these two properties. For each, test positively all permissions of internal clauses it falsifies, except $j$. Use a decision copy with its internal clauses fixed to enforce that very assignment by seven signs per triple. Permit omission of every external incompatible position in this copy, since any extension already satisfies its clause. Leave the other external inputs unaltered. Conjoin the test with the copy and OR the results. The internal permissions tested positively are all compatible.

Use three further copies $`A=f_{00}, B=f_{10}, D=f_{11}`$ and put
```math
H=x_j\land(x_i\lor R),\qquad
K=H\lor x_i,\qquad
o=A\lor(H\land D)\lor(K\land B).
```
At $`01`$ the answer is $`A\lor R=f_{01}`$. At $`00,10,11`$ it is respectively $`A,B,D`$ by monotonicity. Every positive path of $j$ passes through $H$. A positive path of $i$ may bypass $K$ through $H$, so take **both** names for its cut. They agree on $`01`$, as required. This proves that the exceptional set in the negative-path estimate cannot simply be discarded by a general argument preserving polynomial cost, unless one rules out the starting circuits.

## Consequence for the finite size calculation

Here is a refinement of [the three terminal estimates](keeping-the-surplus-when-a-permission-is-fixed.md). It uses only the **positive** conclusion. Write $`u=s-3m`$ for the surplus at the current stage and $`\preceq`$ for inequality up to $`O(E)`$, where $`E=O(n^{26/27})`$ has the same meaning as there. We retain the earlier comparisons, including the protection of a two-use label until one of its raw gates disappears.

**Mixed terminal.** In the old calculation $Q$ counts positive private marks meeting another positive mark at their sole exit, an OR. Now $`Q\preceq 0`$. Indeed choose the earliest sibling $H$. The only use of each of these private marks comes strictly after $H$, including those sharing the same sibling. A third private label on variables disjoint from those of this first meeting would not reach $H$ positively, impossible by the middle response test. Only $`O(v^2)`$ labels touch the six variables of the first pair. Substituting in the previous estimates
```math
U+S\preceq4u,\quad P\preceq U+Q,\quad
V\preceq P+S+Q,\quad g\preceq2V
```
gives $`g\preceq8u`$. The protection comparison therefore gives $`l\preceq8u`$ mixed labels at either other terminal. After bypassing their raw gates the residual size is $`3g+d`$ with $`d\preceq u+l\preceq9u`$.

**Two ORs.** The number $h$ of shared consumers of two positive marks is $`O(v^2)`$ by the same argument. For the earliest such consumer every later shared pair supplies two positives that cannot reach it. Its two own labels have no positive paths to the output avoiding it. Apply the common-gate case of the ordered test.

For the rest we describe a slot count which handles arbitrary forks. Use each distinct consumer $K$ as a start, including each shared one just once. Follow wires into the body slots of negative OR marks. From such a body there is at most one predecessor when traced backwards, ignoring the raw literal. Stop at a start. Give each unshared start's body slot, each entrance into the body of a positive mark and each exit slot to this most recent start if one is found. The body slot of a start is traced from **its operand**, so it may belong to an earlier start. For shared starts put a dummy unowned slot. There are $`g-h`$ starts, $`g-h`$ start slots and $`q\le2(d+h)+1`$ exits including the output.

Each start owns a start slot or an exit, by following the change from disabling one of its labels at a pivotal test. The path cannot escape first into a positive body and transmit a change, since all other positive ORs are held at one. Returning to its own positive would be a cycle. Thus except for at most $`2q`$ starts, a start owns exactly one start slot and no exits. Indeed give one point for each start slot and two for each exit. All starts receive at least one point and each exception at least two. Also discard the at most $`g/(v+1)`$ starts owning more than $v$ positive entrances.

For a retained start take one of its labels $i$ and the label $j$ of its unique next start. The latter is unshared. All paths from the first start go through the next or enter one of the owned positive bodies. Set the corresponding labels to one except $j$, whose own positive already leads through the next start. This ensures the common-gate test at that next start. The next starts are all distinct by ownership of their slots.

Choose the earliest such next start. If there are more than $`O(v^2)`$ retained starts, take another retained start with representative $k$ disjoint from the variables of $`i,j`$. Avoid the at most $v$ positions used for the first disabling, and avoid the at most two starts owning the positive bodies of $i$ or $j$. Perform **both** disablings by setting those further labels to one. A path from the positive of $k$ can transmit a change only through its own later next start, since the other exits are frozen. The next label of that later pair may also be set to one here. The first next start therefore cannot receive the required third change. This contradiction gives
```math
g\preceq h+2q\preceq4d\preceq36u .
```

**Two ANDs.** Here start at each positive AND and give each of the $t$ ORs with one forced-zero arm to its most recent start, tracing its unforced operand backwards. Give the $`q\le2b+1`$ exits to the most recent starts as before. No direct positive AND can feed another, by pivotality with the earlier label zero. Each positive reaches an exit in the unforced part, so each owns at least an OR or an exit. Therefore at least $`2g-t-2q`$ own exactly one OR and no exit. For such a start the OR is its direct successor and must feed some further positive AND on its route to an exit.

Use the [same forced-zero charges](keeping-the-surplus-when-a-permission-is-fixed.md#terminal-with-two-ands), with $`r,\rho,\sigma`$ the forced count, excess forced uses and single forced slots. The forced arm of the unique OR costs $`r+\rho`$ exceptions if internal to the forced part. Otherwise it must be the negative of the same label. Indeed when disabling that label while making a further positive AND pivotal, that OR must still be true. No other negative is then true. Further uses of the required negative cost at most $`\rho`$ exceptions. Extra positive uses at forced gates cost at most $`\sigma`$, and the only uncharged uses can enter negative bodies. Its own negative body would make its negative dispensable. As before the independent-set selector argument and sign test bound all remaining instances by $`O(E)`$. Hence
```math
2g-t-2q\preceq r+2\rho+\sigma,\qquad
r+t+b=g+d,\qquad b+\rho+\sigma\preceq d.
```
This gives $`g\preceq4d\preceq36u`$. [Lean](../lean/FollowingOneOwnerThroughCopiedSlots.lean) checks `CopySlots.single`, `only_next`, `own_arm` and `restore`, and `DAG.preserved` for freezing the body entrances. The assignment of slots and the circuit arguments are by hand.

**Total.** These coefficients all exceed or equal four, so the same [protection argument](keeping-the-surplus-when-a-permission-is-fixed.md#keeping-the-chosen-labels) applies. At the reduced stage at most $`80u+O(E)`$ labels have two uses. For the number $p$ of raw input slots we get $`3m\preceq p+80u`$. The [residual table bound](keeping-the-surplus-when-a-permission-is-fixed.md#recovering-the-original-size) now yields
```math
5m\preceq128(s-p)\preceq 128\cdot81u.
```
Restoring the earlier deletions and allowing for the reserve gives the size bound
```math
\left(3+\frac{5}{10368}\right)n-O(n^{26/27}).
```
This is a linear lower bound for the stated input and basis. It does not rule out polynomial circuits.

## Checks

The [split-path test](../experiments/reading_the_same_sat_bit_between_two_different_cuts.py) builds exact signed circuits on all 32 inputs at four truth variables. For 56 ordered choices on one underlying triple neither named gate alone intercepts either path family. The full ordered tests hold by a symbolic check over all inputs. Omitting one member from either cut can break the conclusion, as can using the other middle row. At six truth variables with one label fixed by symmetry, 9,328 of 25,122 ordered choices of the other two labels pass the exact compatibility test. Each of these supplies the two assignments and all the required SAT responses. All 448 disjoint third-position paths checked in the split layouts reach both names. These finite comparisons test the path hypotheses. They do not test the asymptotic monotone estimate. Priority remains open.
