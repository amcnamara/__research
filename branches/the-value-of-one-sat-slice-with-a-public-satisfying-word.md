# The value of one SAT slice with a public satisfying word

**Two-sided relative error of one percent in a single projected distance suffices to decide ordinary SAT.** The regular syndrome is reached on both answers. The reduction can hand out a satisfying word, its full lift inside the delay, and the true marked bit in advance. Either orientation of this bit works. This places a cost on a proposed distance calculation. The requested bit on these canonical instances is easy.

The earlier [nearest-slice test](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md), 72a1eca5, recovered an assignment from an approximate minimizing **word**. Its value comparison used unreached negative inputs. Here we distinguish the best value from the cost of the supplied default even when no word is requested.

## Which distance

Use the [cubic encoding](protecting-a-forced-prism-sign-with-three-tensor-indices.md) and the [regular construction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) with a public order on the label blocks. Each variable block has two records in bit order. Each proper clause block has the seven satisfying triples in lexicographic order on the sorted variable names. These are the blocks of [gate_space](../experiments/check_protected_offsets_by_full_binary_prism_tensors.py). We specify a permutation of whole blocks **before** encoding. This hypothesis matters. The case of a fixed global order with all variable blocks before all clause blocks remains separate.

Write $L$ for the total number of labels, $Q$ for the least power of four at least $64L$, and $n=Q^2$. The encoder $E$ evaluates the label polynomial over the field of size $Q$, then takes each binary linear functional, including zero, on that value. A selected bit at index $j$ contributes coefficient one on $X^j$, starting at zero. Each nonzero word has relative weight in $`[63/128,1/2]`$.

In the symmetric binary cubic space, inconsistent pairs have zero entries, and each one-index sum with the others fixed is independent of the block used. Write $`\mu`$ for the total on any product of three blocks and $K$ for the kernel of this total within the space. A normalized representative $R$ has total one. The syndrome specifies these conditions on both cores and zero on the added checks. Let $x$ be the all-ones encoder row at field point one and a functional taking one to one. Write $`\pi_x`$ for contraction on the first index. Measure Hamming distance on the $n^2$ actual bits of this projected slice,
```math
 D_{\min}=\min_{V\in\pi_x K}
       \left|E\big(\pi_x R+V\big)E^\top\right|.
```
The algorithm may receive $R$, the code, the lift and the named slice. The value is independent of the representative.

Take an odd number of blocks. The contracted matrices have block total one because contraction adds that many ones. Each is symmetric with the same incompatibilities. A rank-one matrix must be $`aa^\top`$. The diagonal block restrictions force exactly one selection per block and all selections agree on shared variables. Conversely every genuine selection gives this matrix by contracting its normalized cube. A matrix of rank at least two has two independent columns. Their two encodings and their XOR all have weight at least $63n/128$. Their union has at least half the sum of these weights. Each resulting active row after encoding on the left costs another $63n/128$ after encoding on the right. This gives relative cost at least $`(3/2)(63/128)^2>1/4`$.

A true selection costs $`|Ea|^2`$. At a field root all linear forms vanish. Else exactly half vanish. Consequently, on the satisfiable inputs used here we have an exact expression
```math
 \frac{D_{\min}}{Q^4}=\frac14\left(1-\frac{\max_a Z(a)}{Q}\right)^2,
 \qquad
 Z(a)=\deg\gcd\left(\sum_j a_j X^j, X^Q-X\right),
```
where the maximum ranges over true selections. The gcd counts distinct field roots because the second polynomial splits with no repeated roots. We use only the stated selector cost and this elementary field calculation.

## Nine linked copies of a proper formula

Let $F$ be an arbitrary proper 3-CNF with $v$ variables and $c$ clauses. In each copy start with [Program](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py) of the preceding test, with no extra inputs. Its 26 variables and 121 ternaries fix a unique assignment, including marked value $`\eta`$ and three zeros $f,g,h$. They also admit normalized cubic tables with both values of the marker. This last fact follows from the [four-vertex local count](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md#a-proper-input-with-one-genuine-selection) and keeps the marker out of the row space.

Add a control $d$, a variable $z$ forced to one by $(z,f,g)$, and the original $v$ variables. Parenthesized signed triples denote disjunctions. For each original wire $w$ add $(d,-w,f)$. For each signed clause $(a,b,e)$ of $F$ use a fresh $u$ and add
```math
 (d,u,f),\quad(-a,u,f),\quad(-d,a,-u),\quad(u,b,e).
```
These force $`u=\neg d\lor a`$. At $d=0$ every original input is zero and every gate is one. At $d=1$ the last clause tests precisely the original disjunction.

For each of the $v+1$ signals $s$ consisting of $d$ and the inputs, create a local duplicate $t$ by $(-s,t,f),(s,-t,f)$. From copy $i$ to its successor modulo nine add the two outgoing clauses
```math
 (-s_i,s_{i+1},t_i),\qquad (-s_i,s_{i+1},-t_i).
```
Together they force an implication. All nine signals must agree. Every crossing record has all three bits equal in a true assignment. Hence even the edge wrapping to the first copy uses the same lexicographic record. Every row is proper. These counts give $29+2v+c$ variables and $126+5v+4c$ clauses per copy, with the outgoing rows charged to their source.

Use the same default inputs, constants, gates and duplicates to extend either normalized table of the old program. Its activation mode need only satisfy the three-slot conditions. No added row needs any varying old symbol. Padding below also uses only fixed values. Across distinct copies take products of the local moments on the requested slots, using lower moments obtained by summing out unused indices over any block. A crossing record has a fixed label. This preserves all fiber sums and conflict zeros. In particular two normalized tables still differ at the marked diagonal of the first copy. Their difference is a marked kernel word.

## Selecting the coefficient positions without solving SAT

Write $I$ for twice the per-copy variable count plus seven times the clause count so far. Choose the least integer $`h_0\ge2`$ for which
```math
 Q=4096^{h_0},\qquad r=(Q-1)/585\ge 10(I+180),
 \qquad P=\lfloor r/20\rfloor.
```
Here $`4096=1+7\cdot585`$, so $r$ is an integer and $9r$ divides $Q-1$. We use exactly $r$ labels per copy. Indeed $`Q/4<64\cdot9r\lt Q`$, as required for the original choice of field. Successive field sizes differ by a constant factor. Thus $Q=O(I+1)$.

Add $P-1$ fresh adjacent pairs of bits forced to $(0,1)$ by two ternaries using $f,g$ per pair. Each pair costs 18 labels. The remaining deficit $D=r-I-18(P-1)$ is at least 180. Fill it with $`u_0`$ single zero variables forced by one clause each and $`w_0`$ repetitions of the first constant clause. Choose $`0\le u_0<14`$ so $`w_0=(D-9u_0)/7`$ is integral and the final number of blocks per copy is odd. Two choices seven apart make the quotient integral and nonnegative. Changing between them changes the number of single-variable blocks plus their forcing clauses by 14 and the clause repetitions by nine, flipping the parity.

Order each copy's variable blocks first and its clauses, including outbound rows, second. Put the 26 old variables first, followed by $P$ adjacent pairs. Place $(d,z)$ in slot $j$ among these pairs, filling the other slots with the forced pairs. Append all remaining variables. Use the same order in each copy except that the **last copy only** reverses $d,z$ within their slot. Keep the clause order fixed. No row tests two of the movable variables of a single copy. Their order against any other wire in the same row is preserved, including at the wrap.

* On any alternative $d=1$, we have $d=z=1$. At this placement the nine full selection patterns coincide. The swap in the last copy has no effect. Moving the pair in all copies can change the common short pattern. For each placement the polynomial is divisible by $`1+X^r+\cdots+X^{8r}`$, which has $8r$ distinct field roots. Indeed the $9r$ roots of unity exist in the field and removing the $r$ roots of $X^r-1$ leaves exactly these roots.
* Before swapping the default has the same polynomial $`D_0(X)`$ at every placement. All pairs read $(0,1)$. Reversing the pair in the last copy toggles four consecutive coefficients, so its new polynomial is
```math
 D_j(X)=D_0(X)+X^{8r+52+4j}(1+X)^3 .
```
Here $52$ is twice the old variable count. The field point one cannot be a root because the number of selected records is odd. For $`a\ne0,1`$ of order $o$, the equation $`D_j(a)=0`$ fixes at most one residue of $j$ modulo $o$, since $a^4$ also has order $o$. Hence at most $1+P/o$ placements see this root.

Partition the nonzero points into groups of common order, with zero in its own group. A group of size $b$ has $`b\le o`$, from the degree of $X^o-1$. For each point in that group the number of root hits times $b$ is at most $b+P$. The bound also holds on the singleton zero. The number of groups is at most $`2\sqrt Q+1`$ by pairing divisors of $Q-1$. Thus the average root count is at most
```math
 Q/P + 2\sqrt Q + 1 < r.
```
In fact $`P\ge1433`$, $Q=585r+1$ and $`\sqrt Q\ge4096`$ put each of $Q/P$ and $`2\sqrt Q+1`$ below $r/2$. Compute the first placement with at most $r$ roots by binary polynomial gcd, using repeated squaring for $X^Q$. This is deterministic polynomial time. It needs only the default.

## Decision and cost on the original regularized system

With no solution of $F$, the default is the sole assignment. When $F$ has a solution, there is an alternative. For an estimate within one percent of $`D_{\min}`$ in either direction, divide by $Q^4$. The resulting value lies respectively above and below $123/500$, since
```math
 \frac{99}{400}(1-r/Q)^2
 \;>\;\frac{123}{500} \ >\space
 \frac{101}{400}(1-8r/Q)^2 .
```
The gap between the outer expressions exceeds $1/1000$ even using $`1/586\le r/Q <1/585`$. Both orientations of the marked sign have the same proof. A deterministic polynomial estimator on these reached cases would give $`\mathsf P=\mathsf{NP}`$. A bounded-error polynomial quantum estimator would give $`\mathrm{SAT}\in\mathsf{BQP}`$, hence $`\mathsf P=\mathsf{NP}`$ under the external premise $`\mathsf P=\mathsf{BQP}`$. The construction supplies no such estimator.

For clarity, charge the entire [regular lift](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay). The dense length is $B=Q^6$. Include the marker equation and all its running parities with the others. Using the parent notation, let $`n_c`$ be the number of columns in one duplicated-incidence core, $g$ the number of initial five-column zero groups and $`u_c`$ the number of field triples. Set
```math
 D_c=2n_c+5(g+u_c),\qquad k=\max(2,\lceil128D_c/B\rceil),
 \qquad N=kB+8D_c,\qquad t=N/8 .
```
The final circulant has length $`k(B-3u_c)+7D_c`$. The canonical syndrome repeats the checks at both cores and has zero in all added rows. Every genuine choice lifts at cost at most $`kB/8+D_c=t`$. Every marked kernel difference costs more than $2t$ by the forced-bit bound, and there exists such a difference by the two normalized tables above. Unmarked short differences remain allowed. The square matrix has three ones in each row and column. Its side is $O(B^2)$. Even its dense description is polynomial in the original input length.

The slice can be read at any fixed chain layer. Ties copy the same dense word, all omitted forms are identically zero, and every dense kernel word lifts. Hence the possible variations of this slice are exactly the encoded contractions used in $`D_{\min}`$. Auxiliary choices cannot lower its price. Whole-word distance and the least number of gates for acquiring the protected phase are separate questions. For example the default alone computes its own cost but on YES the better cost lies beyond the one-percent test. Returning $`\eta`$ already gives the required phase bit on both canonical inputs.

## Checks and limitations

[Constructor](../experiments/projected_distance_on_reached_regular_sat_syndromes.py) and [checker](../experiments/check_public_default_and_alternative_in_one_actual_prism_slice.py), aeca65cf. The clean archive under Python 3 also ran [the preceding signed projection test](../experiments/check_projections_of_unique_three_sat_syndromes.py).

* At each orientation, start with all eight signed clauses on three variables, then replace one with a repeat of another. The first input has only its default. The second has exactly one alternative. Each protected formula has 26,208 variables, 29,385 proper clauses, 258,111 labels and $`Q=2^{24}`$. The first of 1,433 slots sufficed in all cases. All four defaults had zero field roots. Alternatives had 229,432 and 229,435 roots, giving normalized distances about 0.24320915 and 0.24320906 against 0.25.
* The test scans every local label position at the chosen slot. It checks the default change and the repeated alternative at the first, middle and last slots. An initial check required the alternative polynomial to be identical between slots. This fails because the $(1,1)$ pair moves. The corrected check compares each placement before and after the final swap, which is the property used above. Other controls checked 512 cyclic bit patterns, 56 padding cases and 2,044 gcd counts against direct field evaluations.
* [ProjectedSatPlacement.lean](../lean/ProjectedSatPlacement.lean), 32cc1269, uses [finite filtering](../lean/PrismSyndromeAnchorFilter.lean). Given the order-group size and hit bounds, `slot` proves the averaging step. `defaultCost` and `alternativeCost` prove both threshold inequalities after clearing denominators. Lean 4.19 with `--trust=0 -DwarningAsError=true` reports only `propext` and `Quot.sound` on these three results. Field and selector identities, the charge for each helper and the reduction are mathematical arguments above. The large $Q^6$ word and the regular matrix were not enumerated.
