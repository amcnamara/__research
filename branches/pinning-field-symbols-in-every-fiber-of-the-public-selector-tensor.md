# Pinning field symbols in every fiber of the public selector tensor

**The test improves some public lists, but fails on growing guarded YES formulas.** For the public selector equations of any fixed order $`d\ge2`$, including twenty, on this family a false diagonal survives *every* set of at most $`cL/\log Q`$ simultaneous field evaluations, for an absolute $`c>0`$ and all sufficiently large $L$. The diagonal stays fixed. It satisfies the projected linear equations but need not pass a literal selector check. The witness tensor may depend on the set. One-point lists admit the entire binary polynomial alphabet at every point outside zero and one, so the sum of reciprocal list sizes is at most $`1+\log_2 Q`$. The same equations imposed using one tensor across enough points force a genuine selection.

This addresses [producing a pair from the public formula](verifying-a-public-pair-without-a-supplied-lift.md) in family 947. The obstruction concerns a particular algebraic filter. The formulas exposing its failure can themselves be easy. Selecting a genuine diagonal by another computation, changing the formula first, or generating a verified pair directly remain possible.

## Which lists to use

There are $L$ binary labels in the normal order of [gate_space](../experiments/check_protected_offsets_by_full_binary_prism_tensors.py). Each variable has two records and each proper ternary clause has seven satisfying records, lexicographic on its sorted variable names. A selector picks exactly one from each block without disagreements. These are tests on the public formula and its public expansion. No syndrome representative or purported selector is an input.

Regard each order-$`d`$ symmetric binary table as a multilinear form $T$ on label masks. Set conflicting pairs of records to zero with any remaining arguments. This includes distinct records in one block. Replacing one slot by the sum of singleton masks from any block gives the same contraction. Write $`\tau`$ for the mask of the first block. Normalize $`T(\tau,\ldots,\tau)=1`$. For all remaining arguments $J$, symmetry in characteristic two removes the mixed terms in

```math
 T(g,g,J)=T(g,\tau,J).
```

Indeed, replace the second copy of each surviving singleton by its full block using conflicts. Thus for $`v_i=T(e_i,\ldots,e_i)`$,

```math
 T(g,\ldots,g)=T(g,\tau,\ldots,\tau)=g^\top v.
```

In particular $`\tau^\top v=1`$. For each $z$ in the field of size $Q=2^m$, try each $y$ in that field. Keep $y$ if the same normalized $T$ works for **all** the equations

```math
  \sum_{i=0}^{L-1} z^i T(e_i,J)= y T(\tau,J)
       \qquad\text{for every remaining tuple }J.
```

Use all $m$ binary planes together. This implies $`P_v(z)=y`$ for $`P_v(X)=\sum_i v_i X^i`$. Thus the list $`S_z`$ lies inside the affine diagonal image. It retains the image of every genuine selector $s$, by $`s^{\otimes d}`$. The same test on a set of points requires a common tensor for that set.

[The routine](../experiments/pinning_public_field_lists_through_all_selector_slots.py) at `117d26e5` first eliminates the unpinned equations and then checks the extra rows on a normalized representative and the homogeneous kernel. There are at most $L^d$ unknowns before elimination, polynomially many equations for fixed $d$, and at most $Q^2$ single-symbol trials. The plain list enumeration in one field row uses at most $2^m=Q$ entries. All clocks are polynomial on YES and NO at polynomial $Q$. Enumerating growing point sets or all their joint symbols would need a separate time bound.

Grant [the field-list interpolation criterion](verifying-a-public-pair-without-a-supplied-lift.md#a-test-for-lists-of-field-values), `8460049c`. Reject an empty list. With $`0\le g\le m`$ guessed leading binary coefficients and $`L-g\ge2`$, sufficient strength is

```math
 C=\sum_z \frac{1}{|S_z|}\ \ge L-g.
```

The decoder may decline below this value. For an affine space of dimension $r$ the parent bound is $`C\le L-2+(Q-L+r+2)/2^r`$, and fixing $g-1$ leading bits when $`g\ge1`$ shows the passing affine case was already enumerable. Our pinned sets need not be affine. Check the returned binary labels for one record in every block and literal compatibility **before** using the [archived split and two verifications](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e`. In the full public one-percent construction the rank-one support of a verified selector suffices by the parent theorem. The new code stops at label verification.

## When pinning cuts the list

For two disjoint positive ternary clauses, a column fixing both clause records fixes every remaining value. At order at least three take $J$ to contain those two records, repeating one if needed. Some such $J$ has $`T(\tau,J)=1`$ by block normalization and the repeated-singleton identity. For this column all incompatible labels have zero coefficient, leaving the unique value in every block. So $`S_z`$ consists exactly of evaluations of genuine words. Before pinning, the two clause blocks can be arbitrary odd subsets and determine all variable bits by summing compatible records. Each genuine pair exists and their affine span realizes this entire space, of dimension twelve.

At $L=26,Q=65536$, [the normal-order census](../experiments/check_false_diagonals_at_the_public_guarded_field_slots.py) at `38c6bccd` gives

```math
 C_{\rm affine}=2625/128 <25,\qquad
 C_{\rm pin}=5389369556909/4019587110 >1340.
```

In 61,696 rows the sizes were 4096 and 49. At this scale, ordinary enumeration is already cheap. At $Q=256$ a single signed clause $`(\pm1,2,-3)`$ at order three gives strengths $29/4,61/8$ before and $2701/70,2721/70$ after. All point lists after pinning match the seven genuine evaluations as sets. These larger comparisons use the strength calculation only. A direct large interpolation run was stopped for cost. For one binary clause $(1,2)$ with $L=7,Q=16,g=0$, `117d26e5` actually runs the archived decoder. The plain score $13/2$ declines, the pinned score $15/2$ returns the three genuine selectors and each passes the block and agreement tests. Opposite unit clauses give the empty answer. These checks do not run a new physical pair.

## A common diagonal with many different witnesses

We use [the cubic mask change](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md#a-change-of-coordinates-that-survives-every-rejection) at `12aabc94` and the [permuted label order](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md#the-same-encoder-after-every-tentative-pin) at `fdfc85df`. The extra requirements here are joint field symbols through all slots, a fixed diagonal and the two-clause expansion of the actual public reduction.

Let $U$ be a matrix whose columns flip independent Boolean choices. A flip toggles a pair of labels in each affected block. In the starting tensor the two labels of each affected pair have slices equal to the same bit times the total slice and its complement, with the same orientation in all blocks of a flip. Every other label in an affected block has zero slice. In the construction below two labels from different flips never conflict. For a conflict between labels of a common flip their Boolean values are opposite. For a conflict of a changed label with an unchanged label, the latter has zero slice.

For any binary matrix $A$, applying $P=I+UA$ to all coefficient indices preserves legality. Equivalently, pull back each mask by $`P^\top`$. All block masks are fixed. In a changed pair the two masks act on $T$ as $`g,\tau+g`$ for the same $g$ across that flip. Thus a new forbidden contraction vanishes by $`T(g,g,J)=T(g,\tau,J)`$. A zero slice on an unchanged coordinate stays zero. The new diagonal is $Pv$ by the linear diagonal identity.

Let $M$ evaluate label polynomials in any collection of field positions, viewed as a binary map onto the joint image $W$. Suppose $MU$ spans $W$ and choose $S$ with $`MUS=I_W`$. To keep the original diagonal $v$ and realize $y=Mv$, set

```math
                  P=I+US(M-y\tau^\top).
```

Then $Pv=v$ and $`MP=y\tau^\top`$. The transformed tensor therefore passes **every bit plane in every remaining fiber at once**. This step makes no independence assumption about the evaluation points. The choice of $S$ can depend on the queried positions.

## Public guarded source

Take the [public forced marker and two modes](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) with either prescribed sign. The outer guard variable is $b$. Include the four padded marker clauses and replace every source clause with literals $`a_1,a_2,a_3`$ by

```math
               (b\lor a_1\lor h)\land(\neg h\lor a_2\lor a_3)
```

with a fresh $h$ per row. Use the [outer impossible injection](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer) with $d(2d+1)$ colors. **Even pin $`b=0`$** and fix the public marker correctly. The obstruction resides in the source itself.

Take as source the [proper Pigeons formula](../experiments/rechecking_the_cubic_encoder_after_a_tentative_sat_pin.py) with $q=d(2d+1)$ colors, one segment of $4H$ bits and either sign for its own distinguished variable. Use $r$ for its mode and $f$ for its forced zero. Three bits are forced zero by seven ternary exclusions. Each of $q+1$ pigeons has successive residual bits splitting $r$ into the sum of its $q$ Boolean color indicators. Equal colors are forbidden across pigeons. Thus $r=1$ is impossible, and at $r=0$ the internal indicators and residuals vanish. One clause forces the inner distinguished sign at $r=0$. Write the segment in variable order $`x_0,\ldots,x_{4H-1}`$. Its clauses, in order $`j=0,\ldots,4H-1`$, are

```math
  (r,f,-x_{\pi(j)}),\qquad
  \pi(j)=
  \begin{cases}
      j & j<2H,\\[0pt]
      j\mathbin{\mathrm{xor}}1 & j\ge2H.
  \end{cases}
```

Use the variable order with the outer mode first, then the remaining outer data and source, and the new $`h`$'s last. In a genuine selection every $`x_i=0`$ and each segment gate $h=1$. There is exactly one original source assignment. For fixed $d$ the number of genuine expanded selections is bounded independently of $H$, since only a fixed number of other gates and marker padding bits remain. A disjoint extra source can be included, using any one genuine assignment there.

For a false table set $r=1$, choose the $`x_i`$ arbitrarily and fix the other constants. Keep the real outer mode $b=0$. On each expanded row choose $h$ equal to the negation of the first source literal. This respects both rows wherever the source row is satisfied. In particular $h=0$ throughout the segment. Each block depends on at most two inner pigeons. Push the signed injection marginals on up to $2d$ pigeons through these choices. For clarity, at level $j$ use $j$ fresh colors reserved one per position. For each nonempty set of positions fill them with their reserved colors and recurse on the rest, multiplying by $`(-1)^{|S|-1}`$ for set $S$. When deleting a position the nonempty sets avoiding it cancel their partners containing it, by induction. The singleton at that position gives the lower table. This is the construction from [Ciardo and Živný, Proposition 7, used by the parent](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer). The empty level has mass one. Each tuple of blocks gets its marginal on the ordered union of its pigeons. All local records agree on overlaps, forbidden pairs vanish, and consistency gives block sums. Reduce modulo two. This builds a normalized tensor with the chosen $4H$ bits, despite its impossible inner mode.

Each $`x_i`$ now affects just its own variable block and one right clause record with literals $`(-h,f,-x_i)`$. In the latter the sorted names are $`f,x_i,h`$. Both values with $f=h=0$ are present, at offsets zero and two among the seven labels. All other records there have zero slice. The only conflicts with supported unchanged records would have to use $`x_i`$, and it occurs nowhere else. The flip hypotheses above hold, including when two chosen bits are different. A zero-based label index increasing within each block gives four indices per flip

```math
        u+2i,\quad u+2i+1,\quad w+14\pi(i),\quad w+14\pi(i)+2
```

for fixed starts $u,w$. The stride fourteen pays for both clauses of the outer guard.

## Joint span and the limit of this filter

Remove zero and one from the queried positions for the moment. Let $D$ be the sum of the degrees of the **distinct** minimal polynomials of the remaining positions. Their product $p$ is squarefree. Take $`D\le H`$. Simultaneous evaluation of binary polynomials of length $L$ has image isomorphic to $`W=\mathbb F_2[X]/(p)`$, since $`L>D`$ and exactly the multiples of $p$ vanish. There are no conditions if $D=0$. In $W$, both $X$ and $1+X$ are units, and squaring is an automorphism since $W$ is a product of finite fields. The flip images are $`A_i+B_{\pi(i)}`$ with

```math
           A_i=X^u(1+X)X^{2i},\qquad
           B_j=X^w(1+X^2)X^{14j}.
```

Suppose a binary functional $`\ell`$ annihilates all flip images. The sequence $`\ell(A_i+B_i)`$ satisfies a monic recurrence of order at most $2D$ by applying Cayley–Hamilton to multiplication by $X^2$ and $`X^{14}`$ on the two summands of $`W\oplus W`$. Its first $2H$ values vanish, so it vanishes everywhere. In the swapped part subtract the unswapped equation at the partner index. Thus $`\ell`$ kills, for $`0\le j\lt H`$,

```math
        A_{2H+2j}+A_{2H+2j+1}
          =X^{u+4H}(1+X)(1+X^2)X^{4j}.
```

The displayed elements span $W$ by the fourth-power automorphism applied to its power basis, followed by multiplication by a unit. Hence $`\ell=0`$. This proves the required span. At zero the first coefficient is fixed in the fake table by $b=0$ and untouched by the flips. At one the all-ones mask sums all block masks. These two positions automatically satisfy their own diagonal values in every fiber.

For each of $`2^{4H}`$ fixed false diagonals **any** collection with $`D\le H`$ therefore passes, including adaptively selected positions checked afresh or maintained together up to this limit. This allows at least $`\lfloor H/m\rfloor`$ field locations. In the public field rule $Q$ is the first power of four exceeding or equal to the maximum of $64L$ and fixed constants. For fixed $d$ the segment has $`H=\Theta(L)`$ in the exhibited family. At a single point $z$ of binary degree $`e>1`$, varying the chosen bits varies the diagonal linearly by $U$, so the list has exactly $2^e$ values. All but $`O(\sqrt Q)`$ positions have full degree since each proper divisor of $m$ is at most $m/2$ and the degree-$`e`$ population is at most $2^e$. At full degree all but a bounded number of the $Q$ values are false for the fixed-base family. Consequently, for $`H\ge m`$,

```math
 C \le 2 + \sum_{e\mid m,\ e>1} 2^e 2^{-e}
      \le m+1 < L-m
```

eventually. Erasing entire rows cannot increase this score. Even a common candidate tested on these sets can be false. Adding a fixed number $t$ of genuine source record pins need not restore strength either. Use $t+1$ disjoint inner gadgets and leave one untouched, fixing the others to their genuine records. Each source row and its two expanded blocks involve at most one gadget. For this last assertion take any mutually consistent pins from a genuine selection. The constants in the growth bound may depend on $t$.

There is a complementary limit. If one tensor must serve a set with joint binary evaluation map injective on the label space, then each column $T(-,J)$ equals $`v T(\tau,J)`$ since all its images agree. Symmetry and normalization give $`T=v^{\otimes d}`$. Conflicts and block parity then make $v$ a genuine selector. For example one can use $O(L/m)$ full-degree points in distinct Frobenius orbits, with total degree at least $L$, as $`Q\ge64L`$ supplies enough such points for large $L$. Thus on a fixed false diagonal the smallest **number** of joint field locations rejecting it is of order $L/m$ in this family. Choosing the values at that scale is the unsolved step.

The [scalar prediction comparator](verifying-a-public-pair-without-a-supplied-lift.md#a-single-scalar-prediction-suffices) also permits independent row complements. For an arbitrary fixed prediction on field points and binary functionals, take the uniform false diagonal over the segment choices. At each full-degree point the evaluation is uniform. Parseval gives mean absolute normalized Walsh coefficient at most $`1/\sqrt Q`$, already allowing either row sign. Charging one for the remaining points gives $`O(Q^{-1/2})`$ average across all positions. This concerns guarantees over the surviving false diagonals. It gives no bound against a predictor correlated with a genuine word. In particular one can recognize these specific pigeon formulas or simplify pure literals before the test. Neither the existence of a polynomial public producer nor a complexity separation follows.

## Checks

* At `38c6bccd` run `python3 -B experiments/pinning_public_field_lists_through_all_selector_slots.py` and `python3 -B experiments/check_false_diagonals_at_the_public_guarded_field_slots.py` with NumPy. Both clean archive commands passed. In a compact order-two model, an impossible four-pigeon injection into three colors with twelve extra Boolean pairs admits every one of 4096 field values at point 2 despite a unique genuine word. Each extra one conflicts with the genuine mode. The test forms all corrected entries and checks each contraction and diagonal. At $Q=16384$ the same 32 fixed false diagonals passed each of five joint probes with ranks 14 or 28, including Frobenius duplicates.
* The proper guarded replay uses the order-two pigeon count $q=10$ for both guards and $H=64$. It checks the true expansions, label offsets and the joint rank calculation, using the one-percent field-size rule at $L=27996$, $Q=4194304$. Both marker signs gave rank 44 for points 2 and 3, rank 22 for 2 and 4, and rank 44 for all three. Counting degree classes bounds strength by $9434111/2097152$. The order-twenty result uses the proof with $q=820$. No order-twenty physical table was written.
* [FixedFieldPin](../lean/FixedFieldPin.lean), `4f5ab8a5`, checks the right-inverse correction on the joint image, the unchanged diagonal assuming its linear identity, and the opposite-label cancellation assuming the repeated-mask identity. The conflict hypotheses, image rank, reduction and cost are proved above. In the signed clean archive set `d` to its absolute `lean` directory. In the math workspace with Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, run `lake env lean --trust=0 -DwarningAsError=true --root="$d" "$d/FixedFieldPin.lean"`. The three declarations `all_tests`, `pinned_diagonal` and `opposite` each report only `propext` and `Quot.sound`.
