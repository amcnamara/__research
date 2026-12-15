# How many laws pay for the active readout?

**SIZE remains open.** Consider a list of probability laws on Fusion witnesses, fixed before seeing a circuit. At budget $D$ the list must offer, for every candidate of at most $D$ binary gates, one law under which every active AND loss has probability below $`1/D`$. Call the least list size $`A_D`$, using infinity for impossibility. The selection of the law and the law itself can be arbitrarily complex.

We can compute the order of $`A_D`$ over a growing range of budgets on one monotone alteration of the SAT permission problem. One law suffices at budget $s$. Raising the budget by a sufficiently large **constant factor** requires order $s$ laws. At a small constant fraction of actual decision size the list has order $`s^2\ln s`$. We allow arbitrary distributions in the lower bound. In the range with many laws, a matching upper bound uses only point masses.

These different costs occur on one function with precisely specified wrong answers. Genuine SAT labels are still the missing input to an application to unrestricted separation.

## Quantifiers and labels

Use the [maximal negative construction](why-the-active-count-needs-the-right-sat-labels.md) at $`\tau=1`$, with $`n=8\binom v3`$ permission bits and $`s\ge n^2`$. Take $`\log_2 s\le\gamma v`$ for the sufficiently small constant there. The table $U$ consists of $`M=m^2=\Theta(s^2\ln s)`$ maximal SAT negatives, with $m$ a power of two. The bits in each of its two addresses are literal input positions up to signs, and on this table every physical bit is constant or one address literal. Recognition costs $`O(n)`$ gates.

The cheap monotone decision $B$ accepts every SAT positive, is correct on all unions of complete affine packets and rejects $U$. Its binary size is $`O(nv^2)=o(s)`$. Independently mark each cell with the fixed probability $`p_0=1/(10^4\ln 3)`$. Write $E$ for the marked set and
```math
f=B\lor 1_E.
```
This is the function denoted $`B_E`$ in the maximal negative construction. Use the [three circuit costs](choosing-a-distribution-after-seeing-every-gate.md#what-the-fully-adaptive-rule-prices) from shared features. They distinguish which final comparisons are unpriced by the counting proof.

There are absolute constants $`C_0,c_0>0`$, the first large and the second small, such that with probability tending to one the following hold **simultaneously**.

* $`A_s=1`$. The largest budget for which one active law suffices is $`\Theta(s)`$.
* For every integer $`C_0s\le D\le c_0s^2`$,
```math
A_D=\Theta\left(\frac{D\ln D}{\ln(2+M/(D\ln D))}\right).
```
* The least candidate cost that blocks fully adaptive ordinary counting is $`K_2=\Theta(s\sqrt{\ln s})`$. For active counting it is $`K_1=\Theta(s^2)`$ with exact literal signs and $`K_0=\Theta(s^2)`$ with weak signs. Actual circuit size is $`\Theta(s^2)`$.

Here $`A_D`$ has the same stated orders for exact and weak inputs. The lower argument works with weak witnesses and the upper argument supplies exact ones. The list bounds are given only on the stated intervals. There is no determination of the first failing integer budget.

The [one-law construction](why-the-active-count-needs-the-right-sat-labels.md#choosing-the-changed-cells-and-the-witnesses-together) proves the first success with probability tending to one. Its additional sampling certifies existence for the given table. The remaining estimates follow below. All gates can have arbitrary fan-out. There is no restriction on the candidate being hardwired after learning the marks and all the laws.

## Why the two free readouts differ

There are at most
```math
\exp\big(O(t\ln(n+t)+(n+t)^2)\big)
```
different tables readable by free pairs from a bank of $t$ shared binary gates. Count the descriptions of the gates and one arbitrary bit per possible pair of signed features. The probability of any prescribed truth table on $U$ is at most $`(1-p_0)^M`$. For sufficiently small constant $`\epsilon`$ and $`t=\lfloor\epsilon m\rfloor`$, with high probability all those pairs fail to read the marks. Conversely, compute $B$, membership in $U$ and the individual row and column indicators. Conjoin membership with each row indicator and use the marked pairs with the column indicators, together with the term $B$. Binary prefix trees produce all indicators at cost $`O(m)`$ using the address bits. This proves $`R_2=\Theta(m)`$ and hence the ordinary assertion by the characterization.

For the exact active readout the raw partner on $U$ has only $`O(\ln m)`$ distinct possibilities, since every raw literal becomes an address literal or a constant. For $`s\le t\le s^2`$ the number of tables using at most $t$ gates followed by this readout is at most
```math
\exp(C_1 t\ln t).
```
Indeed, per paid signal one can choose any subset of these $`O(\ln m)`$ partners. Even between raw literals there are only $`O(\ln^2 m)`$ possible pairs on $U$. This count already includes any use of both signs and all choices of terms after learning the table. The same probability argument gives $`R_1=\Omega(s^2)`$. A bank with a free single-feature readout is weaker. For the upper bound charge the row-grouped pair readout as well. This gives $`O(m^2/\ln m)=O(s^2)`$ actual gates. This proves the assertions about the fully adaptive costs.

### Lists of positive points

Use the same count more precisely. For every $`s\le D\le s^2`$, every such input-partner readout vanishing on $`U\setminus E`$ has at most $`C_2D\ln D`$ hits on $U$, with high probability simultaneously. A fixed hit set of size at least that large lies in $E$ with probability at most $`p_0^{C_2D\ln D}`$. Take $`C_2`$ large relative to $`C_1`$ and sum the exponentially small errors. Also $`|E|\ge p_0 M/2`$ with high probability.

For a candidate of size at most $D$, take the OR of all pairs of one actual signal with one raw literal absent from its full negative set. Include all raw inputs as signals. This readout contains every point where the greatest exact family has an active loss. Indeed the loss of a true output means its trace misses every match for some raw position. The required exact family exists on all of $E$ by the row and column conditions in the earlier construction. In particular any pair of true input literals at a marked cell has a negative match.

Draw $L$ positive points independently uniformly from $E$, using the point law of that greatest family at each. For any one readout vanishing on negatives, the probability it contains the whole list is at most
```math
\left(\frac{2 C_2 D\ln D}{p_0 M}\right)^L .
```
Put $`r=M/(D\ln D)`$ and $`u=\ln(2+r)`$. Choose $`c_0`$ sufficiently small that $`\ln(p_0 r/(2 C_2))\ge u/2`$ throughout the claimed interval. A union bound over the readouts succeeds for $`L=\lceil(2 C_1+2)D\ln D/u\rceil`$. Even a candidate chosen after the list leaves one point free from all active losses. The lists can differ for different budgets.

## One test defeats every short list

The lower bound is deterministic once the table and the cheap $B$ are available. Assume there are $L$ laws with
```math
1\le L\le \eta D\ln D/u
```
for a small constant $`\eta`$ to be chosen. In particular $`L\le M`$. We produce one circuit of size at most $D$ in which **each** law has a gate costing at least $`1/D`$ active loss. The gate can differ by law.

### Extract a short menu of conflicts

Use the [linear-size two-centre mask](how-many-distributions-are-needed-to-count-boolean-gates.md#a-compact-sampler-independent-of-the-function), computing both rails, without the complementary terminal ANDs. For any witness the uniform mask is bad with probability at least $`1/512`$. Badness implies an active loss in that circuit or simultaneous acceptance of both signs of one of the two signals tested. This is the only code ingredient used below. The long walk is unnecessary.

For any fixed law a random mask therefore has probability at least $`1/1024`$ of being bad on mass at least $`1/1024`$. Select $`O(\ln(2+M))`$ masks so that every law has such a mask, by independent trials and a union bound. All these mask computations together cost $`O(n\ln M)=o(s)`$ gates. Retain the outputs even if a law is already defeated, and give every signal a path to a single output by ORs at the end.

Discard from consideration any law already losing with probability at least $`1/D`$ at one gate. In the mask chosen for any remaining law, the probability of an active loss anywhere is at most $`O(n)/D\lt 1/2048`$ for large $s$. Thus some tested signal $T$ has both signs accepted on mass at least $`1/4096`$. For each remaining law condition on its chosen conflict and retain the induced law $`\mu`$ on positive inputs.

We require just **one** shared signal $h$ vanishing on all negatives of $f$ with
```math
\Pr_\mu[h=1]\ge p,\qquad p=8192/D
```
for all these conditional laws. For each tested signal $T$ add the three gates
```math
(h\lor T)\land(h\lor\neg T).
```
At any conflict both children are accepted. The output has empty trace and equals $h$, so for the chosen signal of each law its unconditional active loss probability is at least $`p/4096=2/D`$. The wrapper count scales with the number of masks. All costs apart from computing $h$ are $`o(D)`$.

### One rounding for all laws

Partition the address table into $J$ blocks. Give each conditional law a row of nonnegative weights, the masses of its marked cells in each block. The row sum can be less than one. A common set of at most
```math
p J+L+1
```
blocks retains at least fraction $p$ of every row sum. Start with every block weighted $p$. Preserve all row sums at these values and preserve the sum of the fractional weights. If more than $`L+1`$ coordinates are strictly between zero and one, their columns in these constraints are dependent. Move in a nonzero dependence until one more coordinate reaches an endpoint, keeping the others within the cube. Iterate and round up every remaining fractional coordinate. Nonnegativity proves the assertion.

Take $h$ to accept all of $B$ together with the marked cells of the selected blocks, guarded by membership in $U$. It is one-sided for $f$. The retained fraction suffices, since every positive outside $E$ already satisfies $B$. The key question is the Boolean cost of using those particular blocks.

### Small budgets

First let $`C_0s\le D\le s^{3/2}`$. Then $`u=\Theta(\ln s)`$ and $`L=O(\eta D)`$. Choose a power of two $b$ between $`(\log_2 s)/8`$ and $`(\log_2 s)/4`$ and use consecutive blocks of $b$ cells. Precompute every indicator for each half of the block index by two binary prefix trees. This costs $`O(\sqrt{M/b})=O(s)`$ gates. Precompute also every Boolean function of the low $`\log_2 b`$ bits, by all subset ORs of their value indicators. This costs $`O(b+2^b)=o(s)`$ gates.

Each selected block needs only two index indicators and one such Boolean function, specifying exactly its marked cells. Conjoin the three and take an OR across the selected blocks. Their count is at most
```math
p M/b+L+1=O(s^2/D+\eta D+1).
```
Including the table guard and $B$, total cost is $`O(s+s^2/D+\eta D)+o(D)`$. Choose $`C_0`$ large and $`\eta`$ small, in that order. Then this case fits the budget with slack. Selecting individual marks here would have lost the factor supplied by the simultaneous lookup of a block.

### Large budgets

Let $`s^{3/2}\lt D\le c_0s^2`$. Use individual cells as blocks. The number selected is at most
```math
pM+L+1\le 2\eta D\ln D/u = \alpha M
```
for all sufficiently large $s$, since $`M/D=o(D)`$ uniformly here and $`\eta`$ is fixed. Thus $`\alpha=2\eta/(r u)`$. We can assume $`0\lt \alpha\le1/4`$. The selected marks form a sparse Boolean table at density at most $`\alpha`$.

Here is the synthesis estimate with the dependence on density. Compute all row and column indicators in $`O(m)`$ gates. Set
```math
d=\max\left(1,\left\lfloor\frac{\ln m}{4\ln(2e/\alpha)}\right\rfloor\right),
\qquad b=\lceil d/\alpha\rceil.
```
Group rows in batches of size at most $b$. In each batch precompute all subset disjunctions of size at most $d$. For $`d=1`$ they are already available. For $`d\ge2`$, even padding the last batch to $b$ rows, the count per batch is bounded by
```math
\sum_{i=0}^d \binom bi\le (e b/d)^d\le (2e/\alpha)^d\le m^{1/4}.
```
The first bound follows by inserting the weight $`(d/b)^i`$ in the binomial expansion. Each nonempty subset is obtained by adding one signal to a smaller subset. All such precomputation therefore costs $`O(m^{5/4})`$.

In each column and batch split the required rows into packets of at most $d$. Use one precomputed signal per packet. The total number is bounded by
```math
m\lceil m/b\rceil+\alpha M/d\le m+2\alpha M/d.
```
Take their OR per column, AND with that column indicator and combine the results. Counting all these operations gives
```math
O\left(m^{5/4}+\frac{\alpha M\ln(2e/\alpha)}{\ln m}\right).
```
Indeed $`1/d=O(\ln(2e/\alpha)/\ln m)`$ even in the singleton case. Here $`m^{5/4}=o(D)`$, $`\ln D=O(\ln m)`$ and $`\ln(2e/\alpha)=O(u+\ln(1/\eta))`$. The total, including guards and masks, is
```math
o(D)+O\big(\eta(1+\ln(1/\eta))D\big).
```
Choosing the same $`\eta`$ sufficiently small fits both cases. This proves the asserted list lower bound. In particular a single law fails from $`C_0s`$ onward, since success is downward closed in the budget.

## Scope and verification

The lower bound on list length needs no independence of the weights. It uses only the cheap base, a projected address table and the inclusion of **all** candidates, including wrong outputs. The [rounding proof](../lean/OneTableForManyActiveLaws.lean) checks `common_table` for arbitrary finite families of nonnegative real weights. Its intermediate lemma `corner` preserves signed sums before rounding. Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `--trust=0 -DwarningAsError=true` reports `propext`, `Classical.choice` and `Quot.sound` only. The probability, coding, lookup and asymptotic arguments are handwritten. The [mask proof](how-many-distributions-are-needed-to-count-boolean-gates.md#a-compact-sampler-independent-of-the-function) specifies the linear-wire encoder used to pay for a compact conflict. The rounding argument is the elementary extreme-point argument for a box under linear constraints. The sparse synthesis is by grouping rows as in Boolean table synthesis. We claim no priority for either ingredient.

The [anti-checker comparisons](how-many-rows-support-an-active-gate-count.md#checks-and-remaining-burden) concern hard samples and the power of one fixed law. [Oliveira, Section 2.4](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=12) considers the distribution after seeing a circuit. The quantity here interpolates between the two by counting the laws actually needed for computed active gates. We have not found this parameter with these costs in the comparisons under Fusion, semi-filter covers, one-sided anti-checkers or the approximation method. Independent priority review is open.

The separation between counting rules does not rely on witness search, NP membership of the modified function, uniform generation of the lists or any class equality. The law supporting the first success exploits altered SAT answers. To settle SIZE by this method one still needs hard laws **with the original labels**, at every fixed polynomial budget on arbitrarily large input lengths. The cost estimates here give no such law.
