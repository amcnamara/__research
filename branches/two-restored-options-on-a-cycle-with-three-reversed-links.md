# Two restored options on a cycle with three reversed links

December 15, 2026. Family 947.

**Result.** On a single signed reading with three unavoidable reversals the two cases for the tails can both refute in degree three while their unsplit system, even with a bit naming the cases, needs degree four on exterior readings. Restoring every scalar reading separately from that bit still costs four on a growing subfamily. The original option indicators give a cubic refutation without a split. Two exterior options suffice. No one exterior option suffices on that subfamily.

Here are the exact refutation degrees for $`n=9k+1`$ cells with $`k\equiv1\pmod 3`$ positive. The signed request is a single original literal. The costs distinguish the representations available **before** proof search.

| Equations over the field of order three | Degree |
|---|---:|
| Exterior readings and the projected square products | 4 |
| Add just the equal versus distinct bit | 4 |
| Instead restore all interior readings and all vertex slopes | 4 |
| Exterior readings with two specified exterior option bits | 3 |
| Native exact-one indicators | 3 |
| Original signed clauses | 4 |

[Executable checks](../experiments/two_option_names_on_a_single_three_reversal_request.py) · [Formal propagation](../lean/AlternatingTwoAffineCoefficientsOnASignedCycle.lean) · [Public three-link reader](../experiments/reading_three_unavoidable_reversals_on_a_ternary_chart.py).

Use ordinary polynomial calculus over $`\mathbb F_3`$. Allow arbitrary linear combinations and multiplication by a variable, charging each product before cancellation. Charge the field or Boolean equations at their formal degree. Affine substitution expands one multiplication into elementary steps at the same cap. To eliminate linear equations, expanding the difference on a monomial takes just the affine equation times factors of total degree one less. Use [the earlier square chart](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name) for these costs.

The [substitution lemma of Atserias and Ochremiak](https://arxiv.org/pdf/1711.07320v2#page=21), version two, Lemma 7, assumes Boolean evaluations and substitutions with unit coefficients. In the terminology of constraint encodings and polynomial ideal membership, [Bortolotti and Mastrolilli](https://arxiv.org/pdf/2609.28243v1#page=13), version one, Lemma 3.13 and Corollary 3.15 give a bounded-degree transfer for fixed interpretations. A linear factor loss in derivation degree leaves the difference between three and four undecided. We check the leading terms and every restored definition directly.

## The case selector already exists

In centred coordinates a square with inputs $`X,Y`$ and outputs $`Z,U`$ gives

```math
X+Y=Z+U,\qquad p=X-Y,\qquad q=Z-U,\qquad pq=0 .
```

Positive links pass the value unchanged and negative links send its negative. At exactly three negative tails $`a,b,c`$, summing conservation gives $`a+b+c=0`$. The tails are either all equal or all distinct. The distinct bit has two expressions.

```math
D=(a-b)^2=-(a^2+b^2+c^2).
```

The difference follows at two by eliminating $c$. Natively each square is the sum of the two nonzero option indicators. Thus $D$ is **affine** on actual indicators. The same holds after an affine recoding at any link. For $`v=a-b`$ multiply $`D=v^2`$ by $v$ and use $`v^3=v`$ to obtain $`Dv=v`$. Multiplying the definition by $D$ and using this lowered line gives $`D^2=D`$ at three. Each reading has its field equation at three by Frobenius and the Boolean equations.

If the two native proofs after fixing $D$ have degree at most $d$, carry $D$ and $`1-D`$ respectively through every line. The new axiom times its selector costs at most three and the old multiplications cost at most $`d+1`$. Add the two final lines. This is the [selector simulation](../lean/SelectingAnAffineProofTranslation.lean) at cap $`\max(3,d+1)`$. Even adding an explicit variable for this bit gives no lower cap above the floor of three since it has the affine replacement. We next remove the split on a particular family.

## A single actual request

Take $`n\ge7`$ cells around a cycle. Cell $i$ sends a long link $`b_i`$ to $`i+2`$ and a short link $`a_i`$ to $`i+1`$. Negate precisely $`b_0,a_0,b_1`$ and request $`b_0=1`$. This is `graph(n,2)` in the [consecutive-step generator](../experiments/checking_the_ternary_span_and_two_link_transport.py), with the three signs on tails 0, 1 and 2, and `K[4]` in the signed print. These signs are minimum under cell sign changes. Cut sizes are even. Reducing three to one would require a cut of size at most four. A nonconstant cyclic binary side sequence has at least two changes along step one. Exactly two gives an interval and at least four more step-two changes unless a side is a singleton. If there are four changes and no step-two changes it alternates, impossible at this size. No singleton meets all three negative links.

Set $`m=n-1`$ and write

```math
P=b_{n-1}-1,\qquad Q=b_1-1,\qquad T=P-Q,\qquad
d_0=P+T=Q-T .
```

Put $`s_1=-b_1`$ and $`s_i=b_i`$ for $`2\le i\le m`$. Define $`d_i=s_{i+1}-s_i`$ for $`1\le i\lt m`$. The projected system after affine elimination is exactly

```math
\sum_{i=0}^{m-1} d_i=-1,\qquad T^2=1,\qquad
F_i=(d_i-T)(d_{i+1}+T)=0 \quad(i\bmod m).
```

Indeed the negative tails sum to zero, so $`a_0=1-Q`$. Cell 1 gives $`a_1=-1+P`$ and the product $`-(T-1)(T+1)`$. Thereafter $`a_i=T-s_i-s_{i-1}`$ for $`2\le i\le m`$. The product at cell 2 is $`F_0`$, then come $`-F_1,\ldots,-F_{m-2}`$, and cell 0 gives $`F_{m-1}`$. The sum follows by telescoping. Conversely start with $`b_1=1+d_0+T`$ and recover the sequence by differences. The sum gives $`b_{n-1}=1+d_0-T`$ and closes the conservation identities. The signs of the individual product factors are recorded in `chart`.

If some $`d_i\ne T`$, every subsequent value is $`-T`$ by the products, including $`d_i`$ itself. Thus all values agree and the query is impossible precisely when $`3\mid m`$. Otherwise choose all $`d_i=-1/m`$ and either sign of $T$. The [public reader](../experiments/reading_three_unavoidable_reversals_on_a_ternary_chart.py) supplies the actual choice by keeping the boundary readings. The proof comparison does not require that search.

## Passing the contradiction along the cycle

Assume $`3\mid m`$. The equal case is $`Q=0`$, the distinct case $`Q^2=1`$. If $`Q^2=0`$ then $`Q=0`$ follows at three by the field equation. So $`P=T`$ and $`F_0`$ forces $`d_1=-T`$ after multiplication by $T$. Each next product forces the same value at three. In the distinct case $`F_{m-1}=(d_{m-1}-T)Q`$ multiplied by $Q$ forces $`d_{m-1}=T`$ at three. Propagate backwards. Each constant sequence contradicts the sum. This gives two cubic proofs after a split.

For a direct proof without extra names, split instead at $`T=1`$ and $`T=-1`$. With $T$ fixed, multiplying two successive products by the other end factors and subtracting gives $`-2T(d_i-T)(d_{i+2}+T)`$ at three. Iterate from zero. Summing over all second indices, including the wrap to zero, gives $`d_0=T`$. Starting at each index gives the contradiction. Carry $`(1+T)/2`$ and $`(1-T)/2`$ through the two proofs. Their products with the assigned equations follow from $`T^2=1`$. This costs at most four.

**Cubic repair.** With two option indicators, those for $`b_1=1`$ and $`b_{n-1}=1`$, the squares $`Q^2,P^2`$ have affine names. Equivalently supply just the one product $`Td_0`$, since

```math
Td_0=Q^2-P^2,\qquad PT=Td_0-1,\qquad QT=Td_0+1.
```

Use the two directions of the [one-option calculation](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name) at cap three. Start with $`A=P`$ and an affine $`B=AT`$. For any affine $`x,y`$ the two products $`A(x+T)`$ and $`(x-T)(y+T)`$ imply $`B(y+T)`$ at three. Multiply the second by $A$, subtract the first times $`y+T`$, then add $`(B-AT)(y+T)`$. Also

```math
A-BT=-(B-AT)T-(T^2-1)A .
```

These two derivations are [Lean checked](../lean/AlternatingTwoAffineCoefficientsOnASignedCycle.lean). The two coefficients alternate indefinitely. Starting from $`F_0`$ gives the forward products for every second index. To restore $P$ from $`B(y+T)`$ multiply by $T$ and use $`P-BT=0`$ times $`y+T`$. Summing gives $`P=0`$. Now $`Q=-T`$ and the backward propagation above finishes. This uses linearly many affine operations on the cycle with no branching. All definitions of the two needed options are available natively at two. This removes the split there even when the projected root below survives.

## Why the projected cubic root survives

Eliminate the sum and take leading homogeneous parts, writing $`S=\sum_i d_i=0`$ for the homogeneous constraint. Work in the polynomial ring modulo $S$. The $m$ adjacent products together with $`T^2`$ are independent quadratics. At $`T=0`$ a combination of adjacent monomials divisible by $S$ must vanish because there are no squares. This eliminates the adjacent coefficients, then the remaining one.

Consider a leading cubic dependency among their linear multiples and the field cubes of a free basis. Omit $`T^3`$ from the field list since $`T(T^2-1)`$ is the identical full row. At $`T=0`$ we have

```math
\sum_i L_i(d)d_i d_{i+1}+\sum_i c_i d_i^3 = 0 \pmod S ,
```

where one $`c_i`$ is zero by the free basis choice. Put opposite values on any nonadjacent pair, zero elsewhere. All their coefficients agree, and the complement of the cycle is connected for $`m\ge6`$. Thus every $`c_i`$ vanishes.

Retain just $`i,i+1`$ and an index $j$ adjacent to neither. On their sum-zero plane the only edge term is $`L_i d_i d_{i+1}`$. As a polynomial it is zero, so $L_i$ is zero on that plane. Varying $j$ shows that modulo $S$ only $`d_{i-1},d_{i+2}`$ can occur in $L_i$. Putting ones on each consecutive triple now shows the remaining multipliers occur in cancelling pairs. For some $`r_i`$ each pair contributes $`r_i d_{i+2}`$ to $L_i$ and $`-r_i d_i`$ to $`L_{i+1}`$.

Restore $T$. The coefficient of $T$ in the cubic dependence is a quadratic with no squares. It must vanish identically as before. The term $`d_i d_{i+2}`$ has coefficient $`2r_i`$, since the linear-in-$T$ part of the adjacent row is $`d_i-d_{i+1}`$. These unordered distance-two pairs are distinct. Thus all $`r_i`$ vanish. The coefficients of $`d_i d_{i+1}`$ then eliminate all remaining $T$-parts of the edge multipliers. The multiplier of $`T^2`$ is zero too.

The full rows therefore have no new degree drop. The span of the quadratic rows, their linear multiples and the field rows is already closed under every permitted multiplication, including after cancellation. There are $`m+1`$ quadratic pivots, $`m(m+1)`$ multiplied pivots and $`m-1`$ extra cubic field pivots. This gives rank $`m^2+3m`$ and proves exact degree four for the projected equations.

For the two special options the degree cannot drop to two either. Write $`u=P^2,v=Q^2`$. Even giving the Boolean rows and $`P(u-1)=Q(v-1)=0`$, the extra leading quadratics are independent modulo the old ones. The terms $`u^2,v^2,Pu,Qv`$ separate by the new variables. For $`P^2,Q^2`$ at $`T=0`$ put opposite values on index zero and a nonadjacent index. The two coefficients must sum to zero. At $`T=0`$ the adjacent coefficients then vanish as before. The difference $`Q^2-P^2=Td_0`$ is independent of $`T^2`$ modulo $S$. This proves closure at two.

## A single option and every scalar slope

At ten cells use full degree-three elimination over the field of order three. The script rechecks closure by multiplying every resulting lower pivot by every free coordinate and reducing again. The counts include all monomials through degree three.

| Starting from the projected system | Columns | Rank | Contradiction |
|---|---:|---:|---|
| No extra names | 220 | 108 | no |
| Just the bit for $`Q^2`$ | 286 | 169 | no |
| All ten interior readings, with all slope equations | 1,540 | 1,170 | no |

Each of the twenty exterior square names tried singly fails, as does $`Q^2`$ together with any **one** interior reading. Both special exterior names together suffice by the proof above. The test of all slopes together **with** the case bit also refutes at ten. This last outcome is a finite comparison.

For the interior comparison each cell keeps $`D_i=q_i^2-p_i^2`$ using the four slope equations

```math
(D_i+1\pm p_i)^2=(D_i-1\pm q_i)^2=1 .
```

The [local calculation](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name) exchanges these with all actual interior readings and vertex slopes at cap three, including the local product. The ten-cell calculation was run both on these equations with products and directly on both recovered signed slope charts before any products were added. The two signed versions also have rank 1,170. At seven cells the direct slope charts already refute at three.

For $`m=9k`$ and $`k\equiv1\pmod 3`$ substitute the nine differences periodically, preserving $T$. The sum stays $`-1`$ and every projected product maps to a base product. Each one of the $k$ copies of a pair of difference factors has the same factors up to individual signs as the original cell. Concretely cell 1 maps to itself, and the sequence of cells $`2,\ldots,n-1,0`$ maps periodically to $`2,\ldots,9,0`$. Hence the corresponding $D_i$ may simply be identified. Signs interchange two slope tests and the field rows transfer directly.

Any given long reading is a base reading up to sign and an additive constant. Indeed $`s_j=-b_1+\sum_{i=1}^{j-1}d_i`$ and an extra period contributes $`-1`$. The same holds for short readings since $`a_j=T+s_j+d_{j-1}`$ for $`j\ge2`$. At a new period boundary $`j-1\equiv0\pmod9`$ this last form is constant, by $`b_1=1+d_0+T`$. If a square name is retained, the square of $`\pm x+c`$ is affine in the old square name and $x$. The defining quadratic transfers, and the bit relations follow at three. Thus a refutation in any of the surviving comparisons would pull back to one in the corresponding ten-cell calculation. This also covers one case bit with one interior reading. The equality bit is the complement of the $`Q^2`$ bit because the original request already sets $`b_0=1`$.

## Which minimum switchings give the two options

There are exactly four triples of negatives obtainable at minimum size in this drawing. At a four-edge cut that preserves three negatives, the singleton must meet two negatives, so it is cell 0 or 1. At a six-edge cut all three negatives must cross. In a binary description of the two sides, the first four positions must then be $`0,1,1,0`$ up to complement. If there are only two changes around the short cycle this isolates the adjacent pair $`\{1,2\}`$. Otherwise the two long changes already visible at indices 0 and 1 exhaust the remaining budget. All later positions must alternate until the first two are reached again. This is impossible at even length and gives $`n-1`$ short changes at odd length, too many. Together with no change this exhausts the cuts. A simultaneous flip of all cells leaves the same case bit.

Here is the case bit of each minimum chart in the original coordinates. Negating the readings at the switched cells gives the signed tail readings. Take the square of a difference of any two of them.

| Cells switched | New negatives by original link name | Bit for all distinct |
|---|---|---|
| None | $`b_0,a_0,b_1`$ | $`Q^2`$ |
| $1$ | $`b_0,a_1,b_m`$ | $`P^2`$ |
| $0$ | $`b_1,b_{m-1},a_m`$ | $`(d_{m-1}-T)^2`$ |
| $`1,2`$ | $`b_2,a_2,b_m`$ | $`(d_1+T)^2`$ |

At ten cells only the **first two rows together** allow a cubic refutation among the six pairs of case bits. The [signed test](../experiments/which_two_reversal_triples_supply_a_cubic_exclusion.py) reconstructs the four charts without the cell order. On the 900-clause request −503, the two useful triples give original literals (−240, 197) and (440, −508). Pick either option from each pair. Its indicator is the complement of the corresponding bit, since the requested tail is fixed and equality to it is tested. For the other signing, requesting 120 gives (−173, −295) and (−182, 490). All four single choices of a case bit fail. At seven cells all six pairs work.

The periodic substitution preserves all four displayed square arguments, so the other five pairs still fail at every size in the table at the start. An order-free rule on this family is to choose both minimum triples containing the requested link. The probe can test the resulting two names on the original chart. This distinction concerns the proof obtained after the public square partition is given or recovered.

## Native quadratic lower bound

The two restored exterior options are enough for degree three. To rule out two even with all the native inputs, use a linear substitution into first and second moments as in the [two-reversal test](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md). The following gives the changes and the finite certificate.

Use blocks $`(b_i,A_i,B_i,W_i)`$. Use the constant one for $`b_0`$ and set the unused block coordinate there to zero. For a raw colour with first and second moments $`x,L`$ use the indicator images $`(1-L,-L-x,x-L)`$. The exterior outgoing readings are $`z=b_i,t=a_i+2`$ with second moments $`B_i,A_i`$. Put $`a_0=-1-b_1,\ a_1=1+b_{n-1},\ a_2=b_{n-1}-b_2`$ and $`a_i=T-b_i-b_{i-1}`$ thereafter. Here $`T=b_{n-1}-b_1`$.

The two incoming raw readings are $`x=\pm b_{i-2}`$ and $`y=1+s a_{i-1}`$. The first sign is negative at cells 2 and 3. The sign $s$ is negative at cell 1. Their second moments are

```math
X=B_{i-2},\qquad
Y=A_{i-1}+2s(1-2s)(a_{i-1}+2)+(1-2s)^2.
```

Set $`w=-(A_i+B_i-X-Y-1)`$ and $`V=1-X-W_i-2w`$. The four interior transmissions, in row order, have the following pairs of moments.

```math
(w,W_i),\quad
(-z-w,2-B_i-W_i),\quad
(-x-w-1,V),\quad
(-t+x+w+1,2-A_i-V).
```

The top left transmission arrives with a unit shift. Summing the three moments at every vertex gives first moment zero and second moment two. Thus both sets of vertex totals and all link totals hold identically. Impose the following six additional affine zeroes. These are restrictions for a lower bound and need no proof from the original system.

```math
\begin{aligned}
&B_0-1,\quad 1-A_0+b_1+B_1,\quad -1-b_1-B_1+W_1,\\[0pt]
&A_1-A_2-B_2+W_2+b_{-1},\\[0pt]
&-1-A_0+B_0+W_0-b_1-b_{-2}+B_{-2}+A_{-1},\quad -A_1+B_{-1}.
\end{aligned}
```

The requested indicator is one. For three affine indicators summing to one, their Boolean equations imply their pair products at degree two by multiplying the sum by each entry and solving the three pair sums. Two is invertible. It therefore suffices to check that the Boolean equations after substitution have no nonzero affine combination of degree below two, meaning that any linear combination losing all quadratic coefficients vanishes entirely.

At lengths 7 through 11 the ranks with or without the lower columns are respectively 94, 112, 130, 148 and 166. For a larger cycle the only globally reused or restricted blocks are in $`[-2,2]`$. For cell $j$ with $`[j-2,j+2]`$ disjoint from those blocks, retain quadratic coefficients wholly on its five free blocks. Only rows at $`[j-2,j+4]`$ can contribute. The leading rank is 82, dropping to 64 on removing the eighteen rows of cell $j$. This fixed calculation uses $`j=5`$ at length 11. Every coefficient of cell $j$ in a dependency must be zero. The remaining cells are in $`[-4,4]`$ and their blocks lie in $`[-6,4]`$. These eleven positions and their rows agree exactly with the restriction of the length-eleven chart. Thus no affine drop is possible at any larger size either. The surviving quadratic space is closed under permitted multiplications. This completes the native lower bound.

## Printed costs and scope

There are $`6n`$ edges in the expanded graph, $`18n`$ options and $`54n`$ original SAT bits. The $`90n`$ signed clauses use the [degree-four entrance](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table). Every pure row meets each colour at most once. With just one requested option the [alternating-cube invariant](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) still forbids a degree-three refutation. This proves the raw cost with the request as a unit or its four-clause expansion. The script checks all 164 and 236 cubes respectively per signing at seven and ten cells.

Both signed shuffles at seven cells reject literals 316 and −138, and at ten cells reject −503 and 120. On those same prints requesting the centre admits a checked word. The [reader](../experiments/reading_three_unavoidable_reversals_on_a_ternary_chart.py) also checks both signs through 8,190 clauses. On the separate eight-cell `EIGHT` control, tails 4, 6 and 8 give the unique minimum triple. At literals 321 and −28 on the 720-clause prints, the one hit requires all three tails nonzero. This checks that the equal branch cannot be discarded to obtain a witness.

The signed archive replay passed. Lean 4.19 at trust zero checked `step` and `back` with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and `propext`, `Classical.choice`, `Quot.sound`. The rank and word checks are Python computations. The infinite reductions and exact degree bounds are mathematical arguments. This example needs a split or a higher degree if confined to the projected chart with the case bit. It leaves open whether a single false request can survive cubic closure on **all** native indicators while both tail cases fail separately. The earlier public decision on these cycles already supplies witnesses. No unrestricted search bound follows.
