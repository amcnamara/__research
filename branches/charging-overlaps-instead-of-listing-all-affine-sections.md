# Charging overlaps instead of listing all affine sections

Fix any polynomial budget for a shared binary AND and OR circuit on $`n=8\binom v3`$ signed clause permissions, with both literals of each input and constants free. A zero permission requires that clause. A dead name is false on **every** unsatisfiable catalogue input. Use the sampling law below, independent of the circuit. For each circuit, with probability
```math
1-2^{-\Omega(v^{3/4}/\log v)}
```
on the satisfiable sample, **every proof of every true dead name** costs
```math
\Omega\!\left(\frac{v^{3/4}}{\log^2 v}\right)
```
independent binary affine equations. This applies simultaneously at all first dead ANDs in all failed accepting proofs. A cover may be wrong on the negatives. The [selected proof argument](charging-only-the-inputs-used-at-a-first-unsupported-conjunction.md) supplies such gates even if the cover also has successful proofs with support.

The cost permits stopping anywhere on a proof at a name true throughout a common affine condition, leaving only positive input literals and true constants at unstopped leaves. Choose both the proof and the condition after the sample. We measure rank **after** the monotone projection to free bits, count all dependent equations only once and let the proof use the fixed literals for free. The common condition can be an intersection of different conditions through the sample. We prove more. On the free bits its solution space need only contain **some extension** of the sample, meaning a point preserving all its ones.

Two changes from the [earlier polynomial rank bound](revealing-positive-terms-to-charge-an-adaptive-parity-condition.md) matter. A frequent stopped gate gives a reference family of equations from one of the retained witnesses. We pay for the equations actually shared. We then choose signs on all the reference equations, keeping the original ones of the remaining samples in the sense just described. The cost of these signs telescopes in a second rank. Requiring the whole hidden space to survive the choice can be expensive even for one gate, as shown at the end.

## Sizes and samples

All logarithms here have base two. Put
```math
L=\lceil\log n\rceil,\quad a=L,\quad k=8L^2,\quad
B=\left\lfloor\frac{v^{3/4}}{512 L^2}\right\rfloor .
```
Take a prime $p$ between $`\lfloor v^{3/4}\rfloor`$ and twice that integer. Use $B$ independent blocks of $p$ bits. In each block the positive sample consists of the $k$ positions in the image at $`1,\ldots,k`$ of a uniform polynomial of degree below $`2a`$ over the field of order $p$, conditioned on distinct values. Denote the whole sample of free bits by $Y$.

Use the [three-digit clause projection](charging-a-common-parity-condition-at-the-first-unsupported-gate.md#a-sparse-satisfiable-input-on-almost-as-many-bits-as-the-catalogue) with disjoint truth variables per block. A block is feasible exactly if the allowed positions contain such an image. The whole catalogue is satisfiable exactly if all blocks are feasible. Original permissions are constants and copies of free bits. The digit banks per block need at most $`12k\lceil p^{1/3}\rceil`$ truth variables and all remaining arithmetic, range and distinctness tests cost $`O(ka\log^2 p+k^2\log p)`$ more as in the [block construction](revealing-positive-terms-to-charge-an-adaptive-parity-condition.md#sampling-the-inputs). The leading term summed over blocks is at most $`((96/512)2^{1/3}+o(1))v`$. All tests fit.

We use two different measures.

* In the positive law any specified $j$ ones in a block, $`j\le2a`$, have probability at most $`\theta^j`$ where $`\theta=2k/p`$. Indeed, assign an argument to each position and use independence by interpolation before conditioning. The discarded probability is at most $`\binom k2/p=o(1)`$.
* On independent fair bits the probability of SAT is at most $`(p^{2a}2^{-k})^B\le 2^{-6BL^2}`$ by a union bound in each block.

Take $S$ large enough to count all names including sources, plus the gates to OR all dead names together. Fix $`A\ge1`$ with $`S\le 2^{AL}`$. Set
```math
r=\left\lfloor\frac B{1000(A+1)}\right\rfloor,\qquad
\tau=1/(8S),\qquad \lambda=\log(1/\theta).
```
For large $v$ we have $`r\ge1`$, $`\lambda\ge\log(2r)+2`$ and $`\lambda\gt 5\log L+\log(2a)+1`$.

## Keeping a family of witnesses

Start with the event of samples admitting a proof of the stated kind with rank at most $r$. If empty there is nothing to prove. For each such sample keep one witness consisting of the proof, the stops and an affine space $`H_Y`$ of that rank or less supporting the stops. Fix these witnesses throughout. The argument retains a nonempty subfamily at each selection. It can use the actual conditional frequencies within the retained family.

Independently track an affine comparison space $W$, initially the entire free cube. Some coordinates are fixed at one. Some are pivots with values affine in the remaining active coordinates, which freely parameterize $W$. Each pivot is zero **in the retained samples**. It need not be zero on $W$. Use original gate values on $W$. At every stage require that $`H_Y\cap W`$ contain a point setting all ones of $Y$ to one. In active coordinates let $K$ be the direction of this intersection, and $E$ the coordinate subspace of changes preserving all active ones of $Y$. Both can depend on $Y$. With $V$ the space of all active changes put
```math
h=\dim V-\dim K,\qquad
\rho=\dim E-\dim(E\cap K).
```
These two ranks start at most $r$. Fixing any common sample ones preserves the required point. It cannot increase $h$ and leaves $`\rho`$ unchanged. In the active description it restricts the domain of the equations for $K$ to a coordinate subspace containing $E$.

**Recording ones.** A recorded one is a position newly identified among active coordinates and fixed at one. As soon as a block has at least $a$ records, specify its entire positive sample, fix its other ones and call the block finished. Leave the remaining zeros active unless chosen as pivots. Record a term of length at most $a$ all at once before finishing blocks, so no block needs more than $`2a`$ records. Extra ones fixed by finishing do not count as records. Stop on reaching at least $`Ba/4`$ total records.

Write $m$ for the positive probability of the retained family conditional **only** on the exact samples already specified for finished blocks. Write $j$ for the current number of records in unfinished blocks. Keep
```math
\Phi=\log m+\lambda j\le 0.
```
The bound follows by ignoring all other information and using block independence. When finishing a block with $b$ records, some full value for that block increases $m$ by a factor at least $`\theta^{-b}`$, since the total original probability of its permitted values is at most $`\theta^b`$. Choose it. This pays for removing $b$ records from $j$. This argument takes no independence for granted in the retained family.

Before stopping, the total cost in log uniform SAT probability on $W$ from fixing ones is at most $`Ba/4+Bk/4`$. Indeed fewer than $`B/4`$ blocks are finished. Each otherwise free bit fixed costs at most a factor two. The sign choices below will cost at most $`2r`$ more in log probability, so SAT stays below $`1/4`$. The signs estimate uses only the ranks and uniform averaging.

## A step with no frequent error at a stop

If at least half the retained mass consists of witnesses whose every stop is false on at most a $`\tau`$ fraction of $W$, keep those witnesses. Use the [monotone comparison](revealing-positive-terms-to-charge-an-adaptive-parity-condition.md#refining-a-space-without-charging-an-equation-twice) on active bits. Replace by one all original names with such small error. For remaining literals keep their fixed values if fixed, keep active positives, and use zero for pivot literals and active negatives. Keep remaining gates and OR the original dead names in this comparison.

On uniform active bits this circuit accepts with probability at most $`S\tau+1/4\lt1/2`$. Outside the replacement errors every comparison name implies its original value at the corresponding point of $W$. A true dead name there implies SAT. But on each retained sample the comparison accepts. The stopped names have been set to one and every unstopped positive leaf still needed by the proof is a sample one. In particular none is a pivot. We never require that the sample belong to $W$.

By the [short term list](revealing-positive-terms-to-charge-an-adaptive-parity-condition.md#a-short-list-of-terms-from-a-monotone-circuit), obtained there using the robust sunflower theorem of [Cavalar, Kumar and Rossman, Theorem 1.3](https://arxiv.org/pdf/2012.03883v2#page=4), every accepting active input contains a listed nonempty term. At most $`L^{5b}`$ listed terms have length $b$ for $`1\le b\le a`$. Some length and term therefore retain at least $`1/(2a L^{5b})`$ of the mass before this step. Record its $b$ positions. By the bound on $`\lambda`$, the net gain in $`\Phi`$ is at least $b$, including any resulting block completions.

## An equation step

Otherwise choose one gate or literal which is a stop for at least $`1/(2S)`$ of the retained mass and is false on a fraction $`\mu\gt\tau`$ of $W$. Keep that subfamily for the following selection.

### Choosing one reference by a second moment

Index witnesses now by $i$. Over uniform points of $W$, write $`f_i`$ for the indicator of $`H_i\cap W`$ divided by its density. Each has mean one and vanishes on the chosen error set. Thus their mean $f$ under the retained witness law has
```math
\mathbb E_W f^2=1+\mathbb E_W(f-1)^2\ge1+\mu.
```
Consequently there is one reference $i$ with $`\mathbb E_j\mathbb E_W f_i f_j\ge1+\mu`$. Let $U$ be its direction in active coordinates. For a witness of direction $K$ put
```math
t=\dim V-\dim(U+K).
```
This is the number of independent shared linear forms. The normalized pair intersection is zero for inconsistent signs and $`2^t`$ otherwise, by the dimension of $`U\cap K`$. The level zero contributes no excess over one. Hence some $`1\le t\le r`$ retains a fraction at least $`\mu/(r2^t)`$ in this subfamily. Keep that level. The choice of $U$ costs no enumeration of arbitrary equation lists. It is one choice justified by averaging inside the event whose mass we bound.

### Finding zero pivots

Take a full row rank system of linear forms with kernel $U$. Start with no selected columns. As long as an active column is independent of the selected ones, take any such column. Inspect the corresponding position in the present witness family.

* If a fraction at least $`1/(2r)`$ have a one, retain those samples, record that one and fix the position. Finish blocks as necessary. Their newly fixed ones also cease to be active.
* Otherwise keep the samples with zero there and select this column as a pivot. Its value on $W$ remains unrestricted until the equation signs are chosen.

Selected columns cannot be fixed to one by finishing a block. At most $r$ selected zeros together cost a factor at most two in mass by $`(1-1/(2r))^r\ge1/2`$. Every one recorded gains at least one unit of $`\Phi`$ after its selection cost. If the recording threshold is reached mid-scan, end the argument at that point.

### Choosing signs and paying the two ranks

Work in the coordinates from the beginning of this step. Let $F$ be the subspace of changes fixing just the ones set during the scan and any resulting block completions. For every remaining witness $`E\subseteq F`$. The chosen pivot columns span the columns still in use. Since the sample is zero on the pivots, the values of **all** the reference forms obtained by varying in $F$ can already be obtained by varying in $E$. Equivalently
```math
F=(F\cap U)+E.
```
Sample a uniform point after the new ones were fixed and impose its reference signs. Each choice gives an affine space with direction $`F\cap U`$ in the old coordinates. Solve the selected pivots, substituting into all earlier pivot expressions. Every other remaining coordinate stays freely active. The average uniform SAT probability over these choices is exactly its value just before choosing signs.

For a fixed witness take a base point of $`H_Y\cap W`$ preserving all sample ones. In the translated $F$ the choices retaining such a point are precisely
```math
(F\cap U)+(E\cap K).
```
Indeed a chosen point must agree modulo $U$ with a point in the translated $`E\cap K`$. The probability is $`2^{-D}`$ where
```math
\begin{aligned}
D&=\dim F-\dim((F\cap U)+(E\cap K))\\[0pt]
 &=\big(\dim E-\dim(E\cap K)\big)
    -\big(\dim(E\cap U)-\dim(E\cap U\cap K)\big).
\end{aligned}
```
The second line uses $`F=(F\cap U)+E`$. It says exactly that the effective rank $`\rho`$ drops by $D$. In the new active coordinates, preserving all remaining sample ones gives the direction $`E\cap U`$, since the eliminated pivots were zeros.

Group witnesses by $`0\le D\le r`$, keeping at least a $`1/(r+1)`$ fraction with the same $D$. For them the expected compatible fraction is $`2^{-D}`$. Signs increasing uniform SAT probability by a factor greater than $`2^{D+1}`$ have probability at most $`2^{-D-1}`$ by Markov's inequality. Hence some remaining choice of signs preserves at least a $`2^{-D-1}`$ fraction of this group. Keep the compatible witnesses for that choice. No change to the original stops or proofs is made.

Finally the actual rank $h$ drops by at least $t$, because
```math
\begin{aligned}
h'&=\dim(F\cap U)-\dim(F\cap U\cap K)\\[0pt]
&\le\dim U-\dim(U\cap K)=h-t .
\end{aligned}
```
The first inequality just restricts the domain of the hidden equations. Along the entire construction, at most $r$ scans are completed and the sums of $t$ and $D$ over completed scans are each at most $r$. This proves the uniform SAT probability estimate promised above.

## Total cost

Apart from a possible last scan cut short by the stopping threshold, every step records a one or decreases $h$. If the threshold has not been reached, one of the two cases applies, so the argument terminates at the threshold. Each recorded one has gained at least one unit in $`\Phi`$, after paying for the term or the individual query that found it. The remaining costs for a completed equation step in log mass are at most
```math
\log(2S)+\log(8Sr)+t+1+\log(r+1)+D+1
\ \le\ (2A+9)L+t+D .
```
These pay for choosing the stopped name, obtaining the overlap, scanning the zeros, grouping by effective drop and retaining compatible signs. An incomplete last scan costs at most $`(2A+9)L+r`$ beyond its paid one queries. The total is at most $`BL/20`$ for large $v$. Since $`\Phi`$ ends nonpositive and starts at the log probability of the proposed cheap witnesses, that probability is at most
```math
2^{-Ba/4+BL/20}=2^{-BL/5}.
```

This argument uses the ranks of the original restrictions. There is no degree bound on the names or their substitutions. No procedure for choosing a cheap condition or even for deciding which gates are dead was assumed.

## Why a list of superspaces can be expensive

On $`2q`$ bits $`u,w`$ compute the name $`g=[u\cdot w=0]`$ by a binary inner product with both signs paid internally. This takes $`O(q)`$ gates. For every binary symmetric $q$ by $q$ matrix $T$ with zero diagonal, the graph $`w=Tu`$ has rank cost $q$ and makes $g$ true. Any larger affine space containing this graph is a union of its cosets. On the coset $`w=Tu+b`$ with nonzero $b$, the product is $`u\cdot b`$, equal to one half the time. Hence the larger space has error at least $`1/4`$. Even allowing dimensions spread throughout a larger ambient space, take products of these graphs with all the extra coordinates to get the same conclusion. The [old requirement of a containing space](charging-a-common-parity-condition-at-the-first-unsupported-gate.md#a-list-of-larger-spaces-chosen-before-the-sample) with error below $`1/4`$ forces **every one** of the $`2^{q(q-1)/2}`$ distinct graphs to occur in the list. This is a bound for preserving every proposed condition. It gives no such bound for finding one usable choice.

The [tests](../experiments/comparing_two_ranks_after_a_reference_section.py) install the product at $`q=3`$ inside a full 32-permission SAT circuit. They replace one assignment term by two cases according to $g$. The case distinction is on one side of an AND with the remaining omissions on the other. Z3 verifies the decision on the whole cube, the absence of support for the two conjunctions and the availability of genuine negative supporters for all their proper predecessors. On the six varying permissions all 2,825 linear subspaces are tested. Exactly 171 make the product zero throughout, none has dimension above three, and all 120 strict enlargements counted over the eight graphs meet the error bound.

For four active coordinates the same program enumerates $K$, $U$, a set of sample ones and a subset to fix. With the pivot condition, $D$ is smaller than $t$ in 19,814 cases, equal in 101,173 and larger in 50,600. In the 192,022 cases violating the pivot condition the actual fraction is strictly below the prediction from the effective rank drop alone. The two prices serve different purposes.

## Verification and remaining step

[Lean](../lean/FindingAReferenceAmongOverlappingSections.lean) checks `SectionOverlap.reference` and `level` by expanding the variance and counting level masses. [The second file](../lean/RetainingThePositiveCoordinatesAfterChoosingEquations.lean) checks `TwoRankCharges.original`, `compatible`, `effective` and `factor` on finite-dimensional binary spaces, including the exact compatible fraction after translating. The scan, the monotone comparison, the signed projection and the global probability calculation are by hand. A clean archive of `a93982ef7` passed the tests above and the previous four circuit tests in this investigation, and built thirteen modules including these two under Lean 4.19.0, `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The printed axiom lists are contained in `propext`, `Classical.choice` and `Quot.sound`.

This strengthens the necessary affine cost and avoids a list obstruction. It is not a superpolynomial gate bound. In particular there are $`Bp=o(n)`$ free coordinates here. The [two-negative construction](maximum-affine-cost-with-two-supporting-negative-inputs.md) can impose the maximum cost for conditions **through the sample** at the first dead AND by adding only $`O(Bp+1)`$ gates to any exact solution. Its weight replay also works for the relaxed extension rule there, since the conjunction fixes the tested weight and hence any extension of the sample on which it holds equals the sample. The missing implication for [SIZE](../OBLIGATIONS.md) is a lower bound against unrestricted sharing and cancellation. No independent priority claim is made.
