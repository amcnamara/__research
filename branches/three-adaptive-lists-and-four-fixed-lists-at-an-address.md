# Three adaptive lists and four fixed lists at an address

December 17 UTC · BIAS · r1877 · family 947.

An [independent choice of translations](when-named-clause-failures-determine-the-moving-address-sign.md) had to reveal nearly everything about the query row before it could preserve useful sign information. Deliberate, correlated choices behave differently. On a bounded-occurrence recoding of **every** proper unique source, the following discontinuity concerns access to the genuine displacement.

* With three translations, even unlimited adaptive choice from all earlier named failures gives exponentially small signed advantage. This still holds with the true old word supplied and a sublinear number of individual query bits.
* Four translations fixed in advance suffice to preserve the signed advantage of any full-row score in distribution. They can all have uniform marginals. Even the best guess of the query restricted to the ones of the old word is then exponentially unlikely to be right.

The second statement gives a public way to remove the observation restriction. It leaves the cost of finding an orientation completely open. In particular the first statement cannot exclude a chooser with ordinary access to the printed coefficients.

## Which signed score

Use the [two private chains](aligning-private-signs-before-averaging-a-reprinted-address.md#actual-signed-reprints) of the same root bit, the same frozen base and fresh late coins. On the recoded old variables change the two coefficient rows by $`u+v`$ and $v$, respectively. All other positions of the changes vanish. The common displacement for all translations is $`b=u\cdot X`$ for the unique old word $X$ and a uniform query $u$. The full ordered vector of failures of the recoded old clauses at $`u+v`$ is the observation in a round. The generator knows the translations. It can evaluate these lists without the old word. This concerns the response available through those observations, with no other dependence on $u$ except explicitly charged bit reads.

For a bounded score $S$ with values in $`[-1,1]`$ at either proposed displacement, compare the true score with the **same** score at one shared fair displacement. The difference in expectations is
```math
 \mathbb E_u (-1)^{u\cdot X} f(u),
 \qquad f(u)=\mathbb E\big[(S(0)-S(1))/2\mid u\big].
```
Failure contributes zero on its own branch. The score may include all joint processing of the reports, even testing multiple moments at the proposed displacement. In the adaptive lower bound we require that the bounded difference can be observed from one three-round transcript. This includes drawing a fair proposed bit and returning the score times the sign of that bit. If a product uses additional transcripts, count **all** its rounds. The frequency here is fixed at $X$. The [moving frequency control](when-named-clause-failures-determine-the-moving-address-sign.md#control-outside-the-intersection-promise) explains why this distinction matters.

## The recoding

Let $x$ solve the original formula. For each source bit $i$, use a cycle of pairs $`A_j,B_j`$ grouped into blocks of four pairs. Give the blocks alternating signs and take an even number of blocks at least two and at least the occurrence count of $i$. Use one fourth pair per occurrence. Set $`b_j=0`$ on positive blocks and $`b_j=1`$ on negative ones. Interpret both sites of pair $j$ with this sign, so the signed literals $`s(A_j),s(B_j)`$ must equal $`x_i`$. Replace each source occurrence by the corresponding fourth $`s(A_j)`$ with the original polarity. Enforce implication around the cycle in the order $`A_j,B_j,A_{j+1},\ldots`$ by a ternary on each directed edge $`P\to Q`$,
```math
             (\neg s(P)\vee s(Q)\vee z).
```
For each edge use a private zero $z$. Force it by putting a binary tree of depth two below it, with clause $`(\neg w\vee w_0\vee w_1)`$ at each internal node $w$. Give each leaf its own [63-site zero gadget](when-named-clause-failures-determine-the-moving-address-sign.md#a-unique-bounded-degree-recoding-and-the-price-of-access), using one point of that gadget as the leaf. These clauses force all helpers to zero, uniquely. Each cycle forces equality of the signed literals. Every original solution has one extension. Its two bits on pair $j$ are both $`x_i+b_j`$ over the binary field.

Write $L$ for the number of pairs. There are $`512L`$ old sites since each edge adds $`3+4\cdot63`$ sites. Maximum occurrence is $`32`$. Distinct clauses meet in at most one position. In particular two different occurrence sites of a raw clause lie in different cycles. Size is linear with the minimal allowed block counts. One can add more opposite blocks as needed.

Select the first site of the second pair of each block as a center. In the true word, $`L/8`$ of these centers are one. At each such center the first three layers of incident clauses form a tree with respectively two, four and eight clauses. Each new clause contains its parent and two new children. To see this, at the center there are two cycle edges. Each newly encountered site through distance two belongs to just one further clause, either on the cycle or in a private pin tree. A source occurrence is farther away. No pin leaf is reached before distance three. The nearest centers on a cycle are eight edges apart. Thus the $`29`$ sites in each such tree are disjoint from those of the other selected trees. Clauses touching only the last layer and the exterior are unrestricted.

## Three rounds, including adaptive choices

Freeze the coins of a reader, giving it the entire old formula, the centers with value one and even $X$. In addition to three full reports grant $q$ probes of single bits of $u$ at arbitrary times. Grant extra reveals below. We bound the absolute signed advantage by
```math
 \min\left\{1,\ 2^q(1-p/2)^{L/8}\right\},
 \qquad p=(3/4)^8(1/2)^4(1/4)^2=6561/16777216.          \qquad (1)
```

For comparison, [Aldridge, version two, Theorem 5 and equation (1)](https://arxiv.org/pdf/2005.06617v2#page=15) counts hidden items in two-stage group testing. Its increasing-event inequality need not hold for signed tests, and an expected count alone does not bound the signed advantage after adaptive processing. We keep the exact conditional law of a shrinking tree after every answer.

Initially reveal everything outside the disjoint trees. Maintain a set of surviving trees. In each one, after $r$ reports the unrevealed part consists of the center and all sites through depth $`3-r`$. Conditional on the entire revealed history these parts are independent. Their laws are uniform subject to the internal clauses having **no failures at any of the previous shifts**. This is the initial law for $`r=0`$.

At the next shift, expose the outermost remaining layer. For each clause leading to that layer ask that its two children block a failure regardless of the parent, at every shift so far including the current one. Each shift forbids at most one pair of child bits, so at least $`4-(r+1)`$ pairs remain. Also require no failures on the smaller interior at the new shift. If either condition fails, reveal that whole tree and remove it. Otherwise keep the smaller interior. Clauses farther out have already been determined by the new reveals. Every clause still meeting the smaller interior is either blocked at the exposed boundary or was tested for nonfailure inside. Thus the actual report is determined, and conditioning on it and the new reveals gives exactly the claimed law. In particular each new mask can use all the previous information. A direct probe inside an unrevealed tree is granted the entire tree and removes it.

Here are the probabilities, conditional at the moment the respective shift is chosen. For one survivor let $d$ be the uniform probability of no failures at the first shift on layers one and two alone. Let $e$ be the corresponding probability on layer one alone at both first and second shifts. Both are positive. They are determined when the relevant shifts have been chosen. Let $k$ be the fraction of assignments to the eight depth-two sites that block all four incoming clauses at the first two shifts. The three stepwise probabilities of survival are at least
```math
             (3/4)^8 d,\qquad k e/d,\qquad (1/4)^2/e ,
             \qquad k\ge (1/2)^4 .
```
For example, in the second numerator we choose the eight exterior bits to block both shifts and the five remaining bits to give no failures at either shift. This already meets the previous conditioning, which accounts for the denominator $d$. The third numerator uses both incoming child pairs independently against three shifts.

It is essential to justify cancellation when the shifts are chosen globally from previous reports. Assign each survivor a charge, successively before the first round, after the first, after the second and at the end,
```math
          p,\qquad (1/2)^4(1/4)^2/d,\qquad (1/4)^2/e,\qquad 1.
```
Each lies in $`[0,1]`$. Indeed $`d\ge (3/4)^6`$ and $`e\ge (1/2)^2`$ by blocking each clause on its own child pair. The current charge is at most the survival probability times the next charge. For each round the next charge on survival is already specified **before** the report is returned.

Use the product over survivors of one minus half the charge. The conditional expectation of this product after a report is at most its current value by independent transitions given the history. A probe can increase the product by at most a factor of two. At the end, a surviving center is a completely free fair bit of coefficient one. Flipping it preserves all reports and negates the true sign, cancelling the conditional contribution exactly. On histories with no survivor the product is one. This proves (1), also for a reader stopping early by adding ignored shifts. [Lean 4.19](../lean/ThreeAdaptiveFailureLists.lean) checks the product step, probe factor and cancellation of denominators at trust zero with standard axioms. The conditional independence and construction are mathematical arguments.

## Four coordinated reports

Take an independent uniform common translation $d$. Use four masks indexed by the four choices of $`\alpha,\beta`$ in the binary field. To $d$ add $`\alpha`$ at every $`A_j,B_j`$ and $`\beta`$ at the private $z$ for each edge $`A_j\to B_j`$. Make no other changes. These translations are individually uniform and strongly dependent. In particular each pair of modified measurement chains has the required individual print law when the original base is fresh uniform. The common translation is optional for the identities.

Sum the four failure bits of the edge $`A_j\to B_j`$. The sum is one exactly when the two translated bits before adding $`\alpha`$ differ. In that case a unique $`\alpha`$ makes the two signed literals one and zero respectively, and a unique $`\beta`$ sets the pin to zero. Equal bits give sum zero. Undo the two bits of $d$ in this parity. The lists thus give all
```math
 w_j=u_{A_j}+u_{B_j},\qquad
 u\cdot X=a+P\cdot x,\qquad
 a=\sum_j b_j w_j,\qquad P_i=\sum_{j\text{ on cycle }i} w_j .
```
All sums in the display are binary. The vector $`(a,P)`$ is uniform since every cycle has at least one pair and the sign vector is nonconstant on each cycle.

Given $w$, resample a uniform full row by choosing fresh independent first bits, setting the partner bits by their sums and drawing the helper bits afresh. This is the exact law conditional on $w$ and preserves the displacement on **every** old solution. Thus any bounded full-row response can be run on a simulated query, with its own print and failure data recomputed, preserving its joint law with the genuine displacement or with the matched independent fair displacement. The equivalence is in distribution. There is no claim to recover the actual row conditional on its entire observation, nor to keep the original ancillary lists when recomputing a response. The reverse simulation from a uniform original challenge $P$ chooses a fair $a$ and uniformly fills the linear fiber by ordinary binary elimination, translating the proposed displacement by $a$. Both simulations use polynomial time and at most a linear number of fresh bits for the row. Any cost for evaluating the old response, guessing the base or operating on the signed physical print remains.

In contrast, on a center pair with both true bits one, suppose its two translated bits are equal and both adjacent **external** cycle edge pins in the translated row are one. This occurs independently across center pairs with probability $`1/8`$. Flipping both bits then preserves all four lists, since neither occurs in a source clause. The events themselves persist under the flips. Giving away which events occur leaves a fair independent orientation for each successful pair. Thus the probability of guessing all bit values on the support of $X$ is at most $`(15/16)^{L/8}`$, or $`2^q`$ times this with $q$ extra bit reads. For the latter assertion, even adaptive probes have at most $`2^q`$ answer strings. This is a limitation on recovering the whole row, compatible with exact recovery of the required projection.

The [earlier covering array](collective-source-updates.md#exact-access-to-the-word-from-translated-raw-failures) already recovers all used bits from a constant number of masks at bounded occurrence. Here exactly four suffice for the signed comparison on this recoding, while even three adaptive lists cannot carry an inverse-polynomial fixed-frequency signal with sublinear direct probes. The equivalence restores full-row access precisely where the limitation ends. A generator already knows that row. None of these arguments supplies the signed correlation with the unknown solution on all sources, or excludes unrestricted public search.

## Checks

The [tree check](../experiments/three_adaptive_rounds_of_signed_failure_lists.py) uses seven clauses on three variables with one allowed word. Its extension has $`49{,}152`$ sites, $`500{,}743`$ clauses and $`24`$ disjoint center trees. In both sign patterns $`d=1617/4096`$. With the first offset translated to zero the calculation examines all $`8192`$ choices on the second exposed subtree and all $`1024`$ pairs of later choices on the five innermost bits. The minimum product of the three survival probabilities is $p$. Two active pairs can be flipped while retaining all four complete lists. Resampling at the public projection keeps the true parity.

The [physical check](../experiments/four_shifted_failure_lists_on_a_signed_address.py) retains a short signed pair of aliases between fixed endpoints. Two disjoint point-line gadgets set the helpers to zero. Only four sites are measured for this control. The full $`1305`$ designated old rows are checked after renaming and signing on every query at each print. The twelve complete pairs on $`1{,}110{,}940`$ names satisfy all $`4{,}615{,}660`$ clauses each. With zero common translation the four offsets are $`0,3,4,7`$ in little-endian order. Rows $`8,11`$ give identical four reports and the same root address $`20`$, change mask $`172`$ and calibrated score $`1/8`$. Row $9$ gives the opposite pair parity, address $`21`$, mask $`149`$ and score $`-1/8`$. This score uses the known reduced orientation. The full-sized statement is the tree argument above.

```sh
python3 -B experiments/three_adaptive_rounds_of_signed_failure_lists.py
python3 -B experiments/four_shifted_failure_lists_on_a_signed_address.py --literal
```
