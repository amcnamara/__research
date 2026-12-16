# Keeping the surplus when a permission is fixed

In the [signed catalogue lower bound](more-than-three-binary-gates-per-sat-permission.md) the improvement over three can be made explicit. For $`n=8\binom v3`$, counting binary AND and OR gates with input literals and constants free, exact SAT needs
```math
\left(3+\frac1{3456}\right)n-O(n^{26/27})
```
gates. The [fragment bound](charging-only-the-inputs-used-at-a-first-unsupported-conjunction.md) has the same coefficient. Each satisfiable row need only have one proof with a failed name. Each failed name must be false on **all** genuine negatives. The proof allows unbounded reuse of either operand. The coefficient is for this basis and encoding.

This proof replaces the limiting minimization by three finite sequences of deletions. In particular we must track an old label even when bypassing one gate can increase some input's fanout arbitrarily. The three sequences are comparisons beginning at the **same** circuit. Their costs are not cumulative.

The [ordered-cut refinement](what-two-ordered-cuts-in-a-shared-sat-circuit-must-read.md#consequence-for-the-finite-size-calculation) improves the coefficient by removing the slack charged to certain positive siblings. This note retains the earlier coefficient covered by the finite Lean calculation.

## The error allowance

Use the reserve, assignments and underlying-variable convention from the [test calculation](what-two-positive-paths-through-one-gate-must-decide.md). Keep the original $n$ and $`E=\binom{\lfloor v^{4/9}\rfloor}{2}v^2`$ throughout, even when the number of free data labels shrinks. Write $`A\preceq B`$ for $`A\le B+O(E)`$ with absolute constants. We need only circuits with at most $`4n`$ gates. At every stage $m$ denotes the number of free data labels and $s$ the current size. All other data are one. The auxiliary controls touching the reserve are unrestricted. Put
```math
u=s-3m,\qquad 0\preceq u.
```
The last inequality is the test-only bound. A fixed number of estimates using $`\preceq`$ may therefore ignore a bounded multiple of a negative surplus. There will be **no** such estimate per deletion.

A raw gate is one receiving a literal of the label directly. Count each literal slot separately. We will bound separately the numbers of two-use labels in the following three types, with one occurrence of each sign.

| Type | Operation at the positive | Operation at the negative | Bound |
| --- | --- | --- | ---: |
| Mixed | AND | OR | $`12u+O(E)`$ |
| Two ORs | OR | OR | $`70u+O(E)`$ |
| Two ANDs | AND | AND | $`52u+O(E)`$ |

These estimates hold in **any tidy residual circuit**, even before expensive deletions. Here tidying includes deletion of unused gates, constants as operands, equal operands and immediately complementary literals. Also remove the constant at any gate containing a raw literal and a gate of the same operation containing the opposite raw literal. Iterate without adding gates. If the circuit reduces to a source there is at most one free data label by pivotality, a negligible terminal case.

## Keeping the chosen labels

Call a circuit reduced if it is tidy and no data setting of a single free label to one removes at least four gates by direct propagation and tidying. We first recall why at a reduced stage the following exceptions are only $`O(E)`$. Every label is necessary positively. At most $`O(E)`$ lack a negative use. No label has four uses. Among labels with exactly two uses, those missing a sign are covered by the same exception. The other two-use labels have distinct raw gates and up to $`O(E)`$ exceptions neither gate contains another data literal. Setting that other literal to the controlling value would cut the sign in question, with bounded participation since no label has more than three slots.

Up to $`O(E)`$ exceptions there are only the three listed types, and in either last type the controlling gate has a unique consumer. This consumer is outside the two raw gates, has the opposite operation and has no raw data literal. These are the [four deletion cases](more-than-three-binary-gates-per-sat-permission.md#what-a-sequence-of-cost-three-would-have-to-contain) with every fourth deletion excluded directly. To recall the argument, the sole exit into the opposite literal of the same label gives either a constant or an absorption. Otherwise a gate forced constant at one has an external consumer. Two distinct external consumers of controlled gates pay four deletions. Two controlling gates with one common consumer make it constant, and so does a consumer of the same operation as a single controlling gate. A constant output at this setting is impossible since the reserve can change the answer. Propagation therefore gives four deletions, even if a constant must pass through the other raw gate first. A different label at the unique consumer can cut the controlled sign. Each sign test uses bounded participation. The argument uses the [two programmed tests](what-two-positive-paths-through-one-gate-must-decide.md#loss-of-a-sign).

Pick one row of the table to prove. Initially protect its labels except for pairs sharing a raw gate with another label of this type. There are only $`O(E)`$ exceptions even here since these labels each have two uses and the sign test applies. The protected raw pairs are disjoint. Drop a protected label only when a raw gate of its original pair is erased. While both remain the two literal slots stay exactly where they are. Any new use of that literal through a bypass would have required deleting one of its own gates.

1. If a single setting to one removes $`z\ge4`$ gates, perform it. Lose at most $z$ protected labels. The surplus falls by $`z-3`$, and $`z\le4(z-3)`$.
2. Otherwise we are reduced. Leave labels of the chosen type alone. Also leave the mixed labels. If more than $`O(E)`$ others remain, choose one that loses exactly three gates without touching any protected raw gate. Indeed, a three-use label loses its three raw gates. An eligible two-use label in either last type loses its two gates and the sole consumer above. Up to $`O(E)`$ exceptional labels none of these gates is a raw gate of a protected label. For a shared raw slot this uses the previous sign test at the protected label and for the sole consumer it uses absence of any raw operand. No fourth deletion is possible, so protection and surplus both persist.
3. Continue until a reduced stage with only $`O(E)`$ labels outside the chosen and mixed types.

Each step fixes one more label. We use an exception bound to **find** the step in part 2, never charging those exceptions then. If the final count $G$ of the chosen type satisfies $`G\preceq k u_{\mathrm{end}}`$ with $`k\ge4`$, the initial count is bounded by
```math
k u_{\mathrm{end}}+4(u_{\mathrm{start}}-u_{\mathrm{end}})+O(E)\ \preceq\ k u_{\mathrm{start}}.
```
Here and below $`u_{\mathrm{end}}\le u_{\mathrm{start}}`$ exactly. It remains to prove the three terminal estimates, writing $u$ for the surplus there.

## Mixed terminal estimate

After the [path normalization](what-two-positive-paths-through-one-gate-must-decide.md#an-accounting-lemma-with-slack), there are $`g=m-O(E)`$ pairs of marks. Use the notation of that calculation. Write $U$ for unoccupied core slots and $S$ for the sum of the positive parts of $`2a+b-h-2`$. The sum of the negative parts in absolute value is $`O(E)`$. Retaining the slack in that calculation gives
```math
U+S\preceq 4u.
```
Indeed the sum of $b$ is at most the sum of $h$ plus $`U+O(E)`$, and the number of core gates is at most $`s-2g`$.

Count the private positive marks with a positive sibling at their only core use and no marked use. Their number $Q$ satisfies $`Q\preceq u`$ by the [earliest sibling argument](more-than-three-binary-gates-per-sat-permission.md#mixed-gates). If this list has only $`O(v^2)`$ members we need no third label. Otherwise the earliest sibling lacks every one of these $Q$ private marks from its cone, hence lacks some positive of a label disjoint from both members of its pair. Its cone costs at least $`3m-O(E)`$.

The total number $P$ of private positives with just one core use and no marked use satisfies $`P\preceq U+Q`$. The opposite slot is either unmarked, occupied by a positive or occupied by a negative cutting the private positive, including absorption for the same label. Let $V$ be the number of positives with at least one core use. We have
```math
V\preceq P+S+Q.
```
For $`a\ge4`$ charge one slack unit, regardless of fanout. For other nonprivate positives with $`1\le a\le3`$, either charge a slack unit or there is a unit from another mark. Indeed when $`a=1`$ there is a marked consumer and hence $`b=1`$. For $`a=2,3`$ the self unit alone is insufficient. Receipts from negative senders at these bounded-use positive recipients cost only $`O(E)`$ by the sign test, as a zero at the positive cuts the sender at the AND, or the negative is absorbed at the same label. Each positive sender here is already among the $Q$ and sends only once. Finally $`g\preceq 2V`$ since the other positives each select two distinct negative marks up to the discarded arrows. Thus $`g\preceq12u`$. The protection argument now proves the mixed bound in the table for *every* tidy circuit.

## Holding the mixed labels at one

At either other terminal let $l$ count the regular mixed labels and $g$ the regular labels of the chosen type. The estimate just proved, applied by a separate comparison starting at this terminal, gives
```math
l\preceq12u,\qquad m=g+l+O(E).
```
Set these $l$ labels to one. Each of their two raw gates copies its body. Bypass precisely those $`2l`$ gates. Leave all others in place even if they could be simplified. Every other gate retains a path to the output since no body wire is discarded. No raw slot of the $g$ pairs has moved. A sole consumer of their controlling gate is outside the bypassed gates and retains the same operation. Define $d$ by
```math
s-2l=3g+d,\qquad d\preceq u+l\preceq13u.
```
This is an exact circuit, and $`0\preceq d`$ by the residual estimate. We now work on these remaining slots.

## Terminal with two ORs

Use $`P_i,N_i,K_i`$ as in the [OR case](more-than-three-binary-gates-per-sat-permission.md#two-or-gates). Let $h$ count consumers $K$ shared by two controlling positive marks. Then $`h\preceq u`$ using the earliest such $K$ **before** the mixed bypass. The test for two positive paths costs $`3m-O(E)`$ in its cone, which omits all later such gates. No bypass changes which consumers are shared.

Take each distinct $K$ once as a start, including shared ones. There are $`g-h`$ starts. The graph includes the copy slots of single $K$ gates and of all the $`N_i`$. A shared $K$ has no copy slot. All starts are retained by pivotality. There are $`d+h`$ gates outside the $`3g-h`$ listed gates, so at most $`q\le 2(d+h)+1`$ exits, counting the output. Use the intervals stopping at a fork as in the [path count](more-than-three-binary-gates-per-sat-permission.md#a-count-on-paths-with-one-predecessor). There are at least $`g-h-2q`$ successful intervals with distinct next starts.

As before, the first entries into positive bodies on paths leaving such intervals number at most $g$ altogether. Discard intervals with more than $v$ first entries, at most $`g/v=O(E)`$. In any remaining interval put their labels at one except for the two labels being tested. For a shared first start take either of its positive labels. A shared next start is impossible because it has no copy slot. If the path enters a positive of the first start, it creates a cycle. Entering the positive of the next start still goes through that next gate. Thus the next gate meets the two positive paths.

The cost of fixing up to $v$ further labels here is legitimate. Apply the common-gate test afresh to the smaller set of free data. Its cone lower bound is at least $`3(g-v)-O(E)=3g-O(E)`$. The earliest of these next gates omits all the later ones. The number of successful intervals is therefore $`\preceq d`$, giving
```math
g\preceq h+2q+d\preceq 5(d+h)\preceq70u.
```

## Terminal with two ANDs

Use the [forced zeros](more-than-three-binary-gates-per-sat-permission.md#two-and-gates) from $`N_i=\neg x_i\land B_i`$ and again let $`P_i=x_i\land A_i`$. Among the other gates count $r$ forced zeros, $t$ ORs with one forced operand and $b$ gates seeing no forced operand. Write $`\sigma`$ for the number among $r$ with only one forced slot, and $`\rho`$ for the total outdegree of forced gates above one use each, counting slots. The same sign test gives only $`O(E)`$ forced bodies of $`N_i`$. Counting the destinations of the forced edges gives
```math
r+t+b=g+d,\qquad
g+r+\rho+\sigma\preceq 2r+t,\qquad
b+\rho+\sigma\preceq d.
```

In the copy graph of the $`P_i`$ and the $t$ ORs take $`q\le2b+1`$ exits to the $b$ gates or output. Every $`P_i`$ reaches an exit. At each $`P_i`$ from which another start is reachable within the copy graph, choose a path to a next $`P_j`$, stopping at the first other start. This time allow forks. Let $S$ count such successes, and write $`F=g-S`$. Each failed start reaches a distinct exit slot, as tracing an exit backwards gives at most one most recent start. Thus $`F\le q`$. Successful paths have disjoint interiors by the same backward uniqueness. Each passes through at least one of the $t$ ORs. A direct $`P_i`$ input to $`P_j`$ anywhere would violate the single test on $j$ with $`x_i=0`$.

The following charges cover the successful starts, up to $`O(E)`$ exceptions.

1. Reserve the first OR on each successful path. Charge paths with more than one OR to their second OR. Also charge any extra use of a successful start directly at another of the $t$ ORs. The combined cost is at most $`t-S`$. No OR with a preceding OR in its copy slot can also have a start in that slot.
2. If the unique OR on a path receives a forced arm from one of the $r$ gates, charge at most $`r+\rho`$ such wires. Otherwise the arm is $`N_h`$. Necessarily $`h=i`$ by the test at $`x_i=0`$ with $j$ free. For $`h\ne i,j`$ put $`x_h=1`$, and for $`h=j`$ use $`x_j\land N_j=0`$. Charge any additional use of the required $`N_i`$ to $`\rho`$.
3. Extra uses of $`P_i`$ in the $r$ gates cost at most $`\sigma`$. Extra uses at exits cost at most $`q-F`$, since the exit slots reached from failed starts cannot also directly receive a successful start. Uses in negative bodies of other labels are allowed. Its own negative body would make $`N_i`$ identically zero and this possibility costs at most $`O(E)`$ by the sign test.

Any uncharged successful starts therefore have a selector $`P_i\lor N_i`$ with the negative arm private and with additional positive uses only in other negative bodies. Among these remaining labels, join two if either positive enters the other's negative body. Every induced subgraph has at most as many edges as vertices by the single body slot. Repeatedly taking a vertex of degree at most two and deleting it and its neighbours gives an independent set of at least a third of the remaining labels. Fix all data outside that set at one. By the [selector identity](../lean/TwoPositivePathsThroughOneGate.lean) and exact monotonicity, every negative on this set can be removed. The sign test bounds the set by $`O(E)`$. We conclude
```math
\begin{aligned}
S &\preceq (t-S)+(r+\rho)+\rho+\sigma+(q-F),\\[0pt]
g &\preceq d-b+2\rho+\sigma+2q\\[0pt]
  &\preceq d+3b+2\rho+\sigma\preceq 4d\preceq52u.
\end{aligned}
```
For the second line use $`S=g-F`$, $`F\le q`$ and $`r+t=g+d-b`$. This finishes the table.

## Recovering the original size

Start with the full catalogue and exhaust only settings saving at least four gates per label. Let $`m,s,u`$ refer to this reduced stage. Let $p$ count raw slots supplied by free data, with multiplicity. Every label apart from the listed types and $`O(E)`$ exceptions supplies at least three. Thus
```math
3m\preceq p+134u,\qquad s-p\preceq135u.
```
Do the three type comparisons **without** changing which stage supplies $p$. The [residual table estimate](more-than-three-binary-gates-per-sat-permission.md#what-a-sequence-of-cost-three-would-have-to-contain) at that same stage gives
```math
2^m\le 3^{16(s-p)+8}.
```
Using $`3^5\le2^8`$, we obtain $`5m\le128(s-p)+64`$, hence $`m\preceq3456u`$. This means $`10369m\preceq3456s`$. Restoring any earlier label with at least four gates preserves that inequality without further error. The initial reserve removes only $`O(v^2 v^{4/9})=O(E)`$ data positions from this count, giving the asserted bound.

## Exact arithmetic and scope

[Lean](../lean/KeepingTwoOccurrencesThroughRepeatedElimination.lean) uses a common natural error $e$ large enough for the finitely many local estimates and a nonnegative potential $`s+e-3m`$. The relations `Step`, `Arrival` and `transport` charge an arbitrarily long run without paying $e$ at every step. The terminal records are `Mixed`, `BothOr` and `BothAnd`. Each of the latter two requires the separate mixed comparison starting at its own terminal. The theorem `CompactFusion.Protected.from_dag` uses the [shared residual count](../lean/CountingTablesAfterFixingEveryDataWire.lean) with the actual data slots and proves
```math
10369m_0\le3456s_0+7900e+116
```
for the initial data size and gate count $`m_0,s_0`$, given the stated runs, terminal inequalities, distinct control tables and preliminary four-gate deletions. The circuit arguments furnishing these hypotheses are by hand. No optimum of the coefficient is claimed. Repeated three-gate eliminations spend no surplus in this calculation, but at budgets growing faster than the number of labels the upper bounds in the table are vacuous. The superpolynomial lower bound in [SIZE](../OBLIGATIONS.md) remains open.
