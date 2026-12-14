# What survives in the normalized charge diagonals with every conflict edge erased

**In the correct normalized layout, the numbered affine forms alone give the signed common integer.** They identify both signs of every varying demand, the sign of the fixed shift, and the two lists of injections. Even the absolute polarity is visible. The decisive operation compares the last indicators of two five-color lists on the two halves of a varying shift. A discrepancy of field-two marginals that can survive normalization is itself a visible form.

## Input and promise

Use the exact printed [two charge graphs](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py) with 13 or 14 sites, or [their growing injection version](../experiments/two_injections_for_growing_cubic_charge_demands.py) with $k$ positive and divisible by 15 and $n=2k+13$. Write $k=0$ in the small cases. Retain the actual clause multiplicities, the three zero pads and the two copies of the marker bit $b$. The varying demands are $`x_i`$, and the last shift is a pinned $`\kappa\in\{0,1\}`$. At each prime $q=3,5$ every one of these controls, counting $b$ once, acts on a different edge. For a control $c$ the outgoing color $Y$ used at the tail equals the ordinary edge color $X$ minus $c$ modulo $q$. The two shifts at one site use the same bit. The three colors entering each conservation test lie on a signed zero-sum plane.

Take the **unpinned** normalized symmetric cubic over the binary field, with incompatible entries zero and the standard block contractions at total one. The input to [`received`](../experiments/reading_both_charges_from_normalized_diagonals_alone.py) is the list of its affine forms $`d_i=T_{iii}`$, in any order with every copy retained, and the marker form (or its complement, read in that orientation). Bit zero in the implementation is the constant coefficient. Independent parameters may undergo any invertible affine change. No pairs, graph, alphabet, literal positions, register boundaries, token names, prime labels or polarity choices are sent. Erasure concerns the inputs to this reader. The conflicts have already constrained the affine space in the printed matrix.

This is a promise theorem. The [numbered input projection](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines) gives the required forms on the genuine layout. Arbitrary other layouts or formulas need separate validation. One safe use on an uncertain layout is to propose the tuple to the previous full field and interval certificate, with no rejection from a failed recognition or a count prediction alone. The question of finding an address pair in an unrelated public formula stays open.

## Two bounds on the affine space

A block is a variable with its two labels or a clause with its seven satisfying records. Write $`M_{ij}=T_{iij}=T_{ijj}`$. The [marginal identities](the-small-side-of-a-shuffled-demand-class.md#why-the-ten-smaller-copies-really-coincide) give

```math
        d_x=\sum_{R\text{ assigning }x}d_R,\qquad
        M_{xt}=\sum_{R\text{ assigning }x}M_{Rt}
```

for each incident clause, each literal label $x$ and every label $t$. A record $R$ setting $x$ has $`M_{Rx}=d_R`$. These are identities before any new trial fixing. Each pad record assigning a forbidden pad word has all $`M_{Rt}=0`$, by contracting over the clause forbidding that word. Consequently the true label of any pad bit $h$ has $`M_{ht}=0`$ for every $t$. A record forcing such a pad bit has zero diagonal. The same holds for any record violating a binary exclusion padded with a positive pad. Contract its pair with the pad over the exclusion block. Every compatible option would have that pad true. Thus a padded binary clause, on its three possible assignments, has all three record diagonals forced by its two literal marginals and total. Fewer options can only reduce freedom. The unpadded OR steps with disjoint inputs have just the three assignments left by the padded implications and pair exclusion. A positive three-color clause leaves the three singleton choices. All these restrictions give identities of affine **forms**, including the ordinary prefix XORs, the equality of the marker copies and the value of the pinned indicator.

Conversely grant the [consistent local laws for at most three observed labels](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#why-extra-binary-consequences-are-safe). Freeze $b$, the injection, its compatible site signs and the independent free bits. The remaining flows at the two odd primes use independent uniform colorings with the defect placed away from the inspected owners. A prescribed local pattern of positive probability can be frozen by choosing incident colors at the observed owners first. The cubic completions use at most three further owners. The odd-denominator conditional laws reduce modulo two to normalized tensors. In particular, every equality of affine forms on at most three labels holds pointwise on this local support. For a fixed control assignment each edge is uniform, distinct edges have independent colors, each star is uniform on its conservation plane, and two stars admit all compatible color choices with equal weight. This uses connectedness after deleting two vertices as in the cited proof. There is no assumption of a global solution on a false marker.

The token choices can all be fixed at once. Across the resulting points the only binary affine relations among the control bits $`b,x_i`$, free bits and leaf indicators $`\ell_{ri}`$ of the tokens are

```math
                   \sum_i \ell_{ri}=1\qquad\text{for each row }r.
```

Indeed leave any chosen site unused and toggle it. Toggle the marker and free bits independently. Once their coefficients vanish, move a chosen token between two available sites, completing the others away from both. This forces all coefficients on that row to agree. There are thirteen spare sites. In the small cases all controls except the pinned bit are free.

## Which forms have visible complements?

Call a nonconstant form mated if its translate by one also occurs. Use the two multiplicities in either order unless the orientation matters. The following table lists all mated classes. The last indicator of a five-color list with no fixed comparison is distinguished as the side of size 12 in a $12,4$ pair.

| Source | Multiplicities |
|---|---|
| Marker including its copy, free bit | $4,4$ and $2,2$ respectively |
| Varying site | $1,1$ when $k=0$, otherwise $k+1,k+1$ |
| Token leaf before the last, last leaf, interior cuts | $k+5,1$ and $k+8,4$ and $5,5$ |
| Ordinary or variably shifted three-color list | $5,1$ |
| Ordinary or variably shifted five-color list | $9,1$ and $12,4$ and $6,5$ |
| Fixed comparison at three colors | $14,3$ |
| Fixed comparison at five colors, shift zero | $21,3$ and $27,9$ and $13,10$ |
| Fixed comparison at five colors, shift one | $21,3$ and $24,6$ and $8,5$ |

Here is the count and its protection against extra affine relations.

* For a token, each OR step contributes four copies each of the previous prefix, the new destination and the remaining suffix. Include both literal labels of each bit. The two final comparisons and the final prefix make the last leaf counts different. Each leaf is additionally seen in one link and $k-1$ same-sign exclusions. The site links contribute $k$ copies of each site polarity. The only other nonconstant token events are a link remainder $`[x_i=s]+\ell_{ri}`$ for a row of sign $s$, or a collision remainder $`1+\ell_{ri}+\ell_{r'i}`$. Their leaf signatures modulo the row totals are nonempty, distinct from one another and cannot give mates. This uses the preceding coefficient argument and the fact that a link has only its emitted polarity. Color and vertex records cannot depend on an injection once the controls are fixed. For example, compare the same local colors while changing the injection, or take binary expectations over odd color denominators and use the coefficient argument on the controls.
* For three colors count the three exclusions and singleton clause. For five colors count the ten pair exclusions, three OR steps, two final comparisons and literal labels. The first four singletons have nine copies apiece, and the last has twelve. Joint absences of two colors that lack a prefix mate have size three of five. At a fixed comparison identify the two alphabets by the prescribed rotation. For each color the matched clause contributes the hit and the miss. The other clause contributes the two separate hits and the joint miss of consecutive colors. Collect the two sets of prefixes in this same numbering. This gives the two fixed rows of the table for five colors and the single fixed row for three.
* These fixed comparisons are forced already in the isolated normalized block system. [Exact binary elimination](../experiments/exact_normalized_diagonals_by_three_block_marginals.py) with all seven padding exclusions and the pin gives affine dimensions 2 and 4, equal to the dimensions of the hulls of the three and five honest color readings. The local laws retain those readings. A variable comparison fixes the control within its record. Its nonempty records occur only on one side of the control and are proper subsets there, hence have no mates. Two nonempty such events cannot complement each other even across different shifts. The lists at a variable shift have no additional identifications since a proper nonempty subset is not invariant under a one-step rotation.
* At a vertex the possible nonzero masses of a forbidden-corner record, given the controls, are $1/q^2,(q-2)/q^2,(q^2-3q+3)/q^2$ by two, one or zero hits. None can have a mate at another vertex by these masses. None is a one-edge event. The two-hit event fixes a point of the plane, the one-hit event requires one color and forbids two choices on its line, and the no-hit event varies on an allowed line. For $q=3$ the latter has one and two completions on the two allowed lines. The two-owner extension excludes equality to a function of an outside edge. In particular the only possible complementary mass at $q=3$, a two-of-three event, gives no extra mates.
* A label empty on all local readings may have a nonzero affine form. A visible mate would be always one on those readings. The only such labels are forced constants from the padding and pinned clauses. Hence these additional nonzero forms are unmated.

The counts identify $`\kappa`$ by the presence of the $13,10$ pair exactly at zero. Take the pairs with both counts at least sixteen if any, and otherwise those with both counts one. This returns exactly one representative for every varying site. In the first case infer $k=(n-13)/2$. The marker is supplied separately.

## Distinguishing the two sides of a varying shift

All sums of forms here are binary. Let $`\mathcal U`$ be the set of nonconstant unmated forms, and $`\mathcal D`$ the set of last indicators identified by $12,4$. Given a candidate event $t$ for one side of a site or the marker, test for **distinct** $`X,Y\in\mathcal D`$ and forms $U,F,R,S$ such that

```math
 \begin{aligned}
 X&=U+F,\qquad Y=R+S,\\[0pt]
 U,F,R,S,R+t,S+1+t&\in\mathcal U,\quad
             \mathop{\mathrm{mult}}\nolimits(U),\mathop{\mathrm{mult}}\nolimits(F)\ge2,\\[0pt]
 U+R&\in\mathcal U\cup\{0\}.
 \end{aligned}
```

**The test succeeds exactly for $`t=[c=0]`$**, with $c$ the underlying control. The last check includes a genuine ambiguity of the cubic.

For sufficiency use the ordinary and shifted last indicators on the five-color edge at that control. Take $`U=M_{tX}`$, $`F=M_{\bar t X}`$, $`R=M_{tY}`$ and $`S=M_{\bar t Y}`$, where $`\bar t=1+t`$. These pairs are a device for the proof. The test uses only the diagonals.

For a comparison active on side $a$ between ordinary tag $`X_i`$ and shifted tag $`Y_j`$, the prohibited assignment is $(a,1,0)$. Among records on that side the three remaining diagonals at $(1,1),(0,1),(0,0)$ on the tags are

```math
             M_{aX_i},\qquad M_{aX_i}+M_{aY_j},\qquad a+M_{aY_j}.
```

Indeed the sum on the active side with either tag prescribed equals the corresponding pair marginal, by contracting over the comparison block and enforcing both literal readings. On the inactive side simultaneous hits have diagonal zero. For such a record the other active comparison forces a different shifted tag in its pair marginals. The padded exclusion with the already hit tag forces that pair marginal to zero, by the pad argument. Thus the two inactive single hits expose $`M_{\bar a X_i}`$ and $`M_{\bar a Y_j}`$ separately. Each tag is compared once on each side. This gives both copies needed for the ordinary tag, the two shifted tag pieces, and both complemented pieces within their respective halves. The middle active entry on the equal pair is $U+R$. It is empty on the local law. It can survive as an unmated form or vanish. The test accepts both possibilities.

For necessity, first freeze the controls and injection. Events on a color or star with odd denominators have a well-defined binary mean by reduction modulo two. The mean adds under XOR because joint denominators are odd as well. The possible probabilities of **unmated** non-token events lie in

```math
     \frac{1}{225}\{0,9,27,117,25,75,45,135,150,180\}.
```

This is the vertex list above, ordinary unmated pair misses of size three in five, and the variable comparisons on their indicated side with one, $q-2$ or $q-1$ colors. Repetitions of a form require pointwise agreement of the underlying events. In particular a variable comparison of size $q-1$ on its side has only one copy. Its missing color fixes that record among the active misses, and every inactive miss has smaller size. A repeated unmated form therefore has binary mean identically zero only if semantically empty. Otherwise its mean is either identically one or the indicator of one half of a varying control.

1. Both $U,F$ are repeated, so neither is a token remainder. Their binary means add to one since $X$ has mass $1/5$. If one is empty, the other agrees everywhere with $X$. There is no such unmated label. Unconditional singletons have their visible mates, vertex events cannot be one-edge events, and a variable comparison disappears on one side. Hence the means select opposite halves of a common control. Each form on its own half is precisely the terminal event there, by $X=U+F$. Independence of distinct edges and primes forces the five-color edge of $X$ and that control's own comparison.
2. For $R,R+t$ there is no token contribution. A lone token remainder has nonzero leaf signature, and two such remainders with the same signature have the same emitted expression, so they do not differ by $t$. To see this even in a comparison with another color label, take its binary mean conditional on the bits. This mean is constant or affine in a single control. Apply the row-total argument above. The same reasoning applies to $S,S+1+t$.
3. Compare the probabilities of $R$ and $R+t$ with the named control toggled and other relevant controls fixed. Such toggles exist in the local law by placing tokens elsewhere, or by prescribing the other bit and completing the controls. The probabilities coincide when $t=0$ and sum to one when $t=1$. Each probability either stays fixed or vanishes on one side, since only that control's comparison records change their mass. This forces both to vanish when $t=0$. Otherwise the two probabilities on the active side would both be unchanged and equal to $1/2$, or one would be zero and the other one. Both alternatives are excluded. Thus $R,S$ occupy the two respective halves, and $Y=R+S$ forces precisely the two last-indicator portions on the specified five-color shift.
4. If $X,Y$ belong to different controls, activate both $U,R$. Their XOR has probability $8/25$ by independence, absent from the list. If they are on the same control but on opposite halves, $U+R$ has probability $1/5$ on both halves for every control setting. No unmated form does. An unrelated comparison can be turned off, and even if a token remainder is considered it is deterministic conditional on all choices. Thus the distinct $X,Y$ belong to the same shift and the portions use the same half. At shift one the two last indicators select distinct colors, giving XOR mass $2/5$, again impossible. Only the zero shift remains.

The [Lean checks](../lean/UnmatedShiftEvents.lean) verify the odd parity, two-side constraint and excluded numerators, and the final interval implication. They take the classification of affine labels as input.

## Reading the common integer

For each varying site choose the first numbered representative and recover its zero event by the test. Do the same for the marker. In the growing case use the two leaf counts in the table to recover the positive leaf forms. No other counts coincide for $`k=15,30,\ldots`$. Compute a basis of the combinations of leaf forms that are constant, by elimination after deleting their constant coefficients. Group leaves by their equal membership vectors across the basis. Exactly the row totals generate these combinations, so this recovers every token row. For a leaf $`\ell`$, find the unique site event $`D=[x_i=s]`$ for which $`D+\ell`$ occurs. The link remainder is present and has exactly that polarity. The distinct signatures and free site coefficients exclude every other choice, including any unrelated color form. The groups consequently give $k$ rows of each sign, each reaching all $n$ sites. Injectivity per sign is part of the promised emitter. The reader does not infer it from the affine row totals on an arbitrary graph.

In a genuine word the recovered leaves put $`W=\sum_i x_i`$ in $`[k,n-k]`$. Conversely any such assignment permits both injections. Summing the signed conservation equations cancels every ordinary edge and gives

```math
               W+b+\kappa=0\pmod q,\qquad q=3,5.
```

These equations suffice by a spanning tree fill at each prime. Fill the clauses with their own records. To return the first representative with coefficient $+1$, count either $V=W$ or $V=n-W$ on the same numbered labels in both fields. The two offsets are the reductions of $`-b-\kappa`$ or $`n+b+\kappa`$ respectively. Complementing does not change the interval. Its length 13 for $n=2k+13$ gives only $`b=\kappa`$, with $W=k$ or $k+13$ according as $b$ is zero or one. At fourteen sites either marker extends, with $W=14$ on a mismatch. Every step uses scans of fixed powers of the list length and binary elimination, with no search over injections or hidden color choices.

## Verification and scope

The [local checker](../experiments/check_terminal_indicators_on_normalized_affine_shifts.py) eliminates the compatible cells of each triple of distinct blocks subject to its three pair margins. Insert the resulting equations on pair margins into one binary system with matching singleton entries and block totals one. Conversely any solution admits each triple independently. Repeated blocks use the pair and singleton tables, with unequal names in a repeated block zero. This proves equivalence with the symmetric normalized system. Direct tensor elimination agreed on all five small comparisons, including six ternaries with raw homogeneous basis size 695. A single clause gives diagonal dimension six. Two and three exclusions on one scope give five and four, respectively, against six on the [free-coordinate relaxation](recovering-signed-loss-despite-ambiguous-anonymous-corners.md). Thus the earlier hypothesis of independent pair parameters can genuinely fail.

The isolated variable shifts have 167 and 495 columns and dimensions 7 and 13. Their honest affine hulls have dimensions 5 and 9. The empty active off-diagonals on the zero shift span the full space of forms vanishing on those readings, by their ranks 2 and 4. Quotient by every subspace of these relations, covering 5 and 67 intermediate projections. The mated counts survive throughout. At five colors each comparison finds the correct pair of terminal forms and only the zero side. Adding the fixed comparison pin gives 174 and 502 columns and ranks 2 and 4 for both signs. The checker verifies the paired counts there as well.

The [large check](../experiments/check_both_charges_after_every_conflict_pair_is_erased.py) generates **every** numbered diagonal on an affine restriction inside the true normalized image. It withholds the construction from the reader. Here is why the restriction is available.

* On a fixed injection and control vector take the normalized odd flow law modulo two. To vary an ordinary edge use differences of conditional solutions at two colors. These generate all changes of its color marginals of even total, changing no other edge marginals. They affect only the two incident stars. At any other star, deleting its vertex and then the nonincident edge leaves a connected graph, since deleting the vertex leaves a two-vertex-connected graph. Thus the color and that star are independent. For a varying shift do this separately on each control half. Each half is attainable and these differences do not change any control. The comparison entries can therefore be actual split color marginals with their prescribed half totals.
* To vary the star table at one vertex, combine the solutions conditional on each legal star reading with coefficients having zero marginals on all three edges. The total is zero, and every other star stays unchanged by the two-owner extension, including neighbors whose conditional law depends only on the joining color. This realizes all zero-margin perturbations. For prescribed unary marginals $A,B,C$ of total one, one particular table on the signed plane has value $`A_i+B_j+C_l`$ at $(i,j,l)$. Summing along any fiber cancels the other two totals.
* Start by spanning the allowed bit and leaf marginals by affine combinations of fixed control choices. Adjust edges and then stars as above. All remaining labels in the generator follow their genuine local record laws. This realizes the generated columns, including the chosen lower-dimensional parameterization. A further arbitrary restriction can of course destroy the distinguishing events. Correctness on the full image follows from the two bounds, independently of the numerical compression.

For seed 20261231 the two signings give the following outputs. Each column set was permuted. The reported count uses the first observed polarity, $V=n-W$ in all six files.

| Sites | Number of observed forms with copies | Distinct forms at zero / one | Kept on $`b=\kappa`$ at zero / one | Kept on $`b\ne\kappa`$ |
|---:|---:|---:|---:|---:|
| 13 | 239985 | 70770 / 70772 | 13 / 0 | none |
| 14 | 240317 | 70842 / 70844 | 14 / 1 | 0 |
| 43 | 886405 | 244070 / 244072 | 28 / 15 | none |

At 43 sites the first three returned terms use labels 1219, 1614 and 3173, testing respectively one, zero and zero. Every one of the 1290 destinations was checked against its withheld site, row and sign. The wrong trial at both signs has residues 2 and 4, leaving the neighboring counts 14 and 29 outside the recovered interval. These are runs on the normalized diagonal observation, with neither the enormous numbered amplifier nor the full 886405-label tensor materialized. The result gives the promised integer, leaving reconstruction of unrelated signed clauses and arbitrary conflict graphs open.

Run `python3 -B experiments/check_terminal_indicators_on_normalized_affine_shifts.py` and `python3 -B experiments/check_both_charges_after_every_conflict_pair_is_erased.py`. The Lean arithmetic uses `Std` on 4.19 at trust zero.
