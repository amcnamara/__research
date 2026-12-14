# Count the affine images seen by one prefix

[One crossing action](compressing-cubic-crossings-by-their-actions-on-prefixes.md) charged information about the measured cubic label in the later record. At the same selected cuts, that record can determine the label completely **while its entire output set is independent of the record** for each prefix used in the proof. The subfield test below saves $r$ bits up to constants, even though the labels together span the ambient space.

[Salehi and Malak, Entropy 27 (2025), Definition 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC12295830/) recall the characteristic graph for distributed computation. Two source values that give different answers at a common feasible receiver input need separate names for exact evaluation. Here the information inequality needs a set containing the answer. Agreement of translates as sets permits different answers at the very same input. We grant the distinction criterion, the [common direction calculation](syndrome-filtered-signs.md) and the [fixed-prefix affine formula](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action) at `41a261100`. The additional step is to allow a different quotient for each representative and average its cost against the original projector.

## A quotient for each row

Use the parent normalization. A pure $m$-qubit state is measured to give controls $Z$. The binary decoder computes

```math
 X_k=Z_k\left(d_k+\sum_{l\gt k}G_{kl}X_l\right),\qquad
 Y=c+\sum_k h_kX_k .
```

A filter of probability $`p\gt0`$ retains only points of the cubic graph $`S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}`$. Take rank cap $R$, precision parameter $`0\lt\epsilon\lt1`$, left threshold $`\rho=\epsilon/2`$ and right threshold $`\sigma=\epsilon^2/(8R)`$. The truncations are on the unfiltered state. Use the [same pooled lists and cuts](compressing-cubic-crossings-by-their-actions-on-prefixes.md#pooling-suffix-weights). The first right hit is $J$ and the last preceding left hit is $I$. We retain the virtual endpoints. With $`\Delta`$ the sum of squared Schmidt tails beyond $R$ and $`E=(\sqrt{(m-1)\epsilon}+\sqrt\Delta)^2`$, the retained mean gap is at most $`1+E/p`$.

Fix a positive-probability pair $`I=i,J=j`$ and set $`g=j-i`$. A tape has earlier total $u$ and earlier action $D$. Its representative rows are all earlier control words $a$ giving $u$ at $D$. Their common weights $`w_a`$, the diagonal of the earlier truncated column-space projector, sum to more than $`\rho`$ on these rows and to at most $R$ overall. The representative can have zero probability under the filter.

With $a$ fixed, freely substitute gap flags $`x\in\mathbb F_2^g`$ and later suffix flags $s$ into the earlier triangular equations. The total is affine, since the fixed prefix controls only multiply by constants. Write it as

```math
 y=b_a+L_ax+T_as,\qquad
 W_a=\mathrm{im}L_a,\qquad d_a=\dim W_a\le g.
```

This includes the offset and the actual right sum. For every representative of the tape its label belongs to $`B_a(s)=b_a+T_as+W_a`$. The same set may be obtained from the later action and listed right sum by the parent formula. This argument enlarges the possible gap flags. It never assumes that the alternative prefix or all gap assignments pass the filter.

## Three ways to pay

All logarithms use base two. The following estimates hold separately on every selected pair.

**Information.** For each retained tape sample $A$ from the weights restricted to its representatives and renormalized. Given the pair, the relative entropy of this conditional draw from the normalized common weights is at most $`\log_2(R/\rho)`$. This is the logarithm of the reciprocal common probability of its representative set. Averaging and dropping the relative entropy of the marginal draw gives the same upper bound for the information between the tape and $A$. Define $B$ to be the actual coset $`B_A(s)`$. Given $A$ it is already determined by $Y$. The [cubic slice estimate](fair-cubic-label-entropy-at-any-guard-width.md#a-whole-layer-of-fresh-controls) gives

```math
 H(Y\mid i,j)
 \le \log_2(R/\rho)+H(B\mid A,i,j)
       +\log_2(3/2)+\tfrac12\mathbb E[d_A\mid i,j].
```

Thus globally one may charge $`I(Y\,;\,I,J)+H(B\mid A,I,J)`$, plus $`\log_2(3R/(2\rho))+\tfrac12+E/(2p)`$. If the coset term is large, take the better bound pair by pair with the earlier action estimate. This is a proof distribution. A procedure to obtain the true projectors from an arbitrary circuit is not assumed.

**Distinct cosets.** Choose one retained tape per distinct label at these cuts, globally across all later actions and right sums. For a row $a$ let $`M_a`$ count labels represented by it and let $`K_a`$ bound the number of distinct cosets that they use. Within the cosets let $`n_f`$ be the counts for this row. A nonzero difference belongs to at most two ordered pairs of cubic labels. Since each label is assigned once and all within-coset differences belong to $`W_a`$,

```math
 M_a^2\le K_a \sum_f n_f^2\le K_a(M_a+D_a),
 \qquad D_a=2(2^{d_a}-1).
```

Write $`S=\sum_a w_a M_a`$, $`U=\sum_a w_a K_a`$ and $`V=\sum_a w_a D_a`$. If $N$ labels occurred, summing their representative weights and applying Cauchy–Schwarz gives

```math
 N\rho\le S,\qquad S^2\le U(S+V),\qquad
 N\le (U+\sqrt{UV})/\rho .
```

Thus the counts can be averaged before taking the square root, even with different directions at different rows. [TranslatedGapRows.average and price](../lean/TranslatedGapRows.lean) verify the two numerical implications after the per-row inequality and the representative charge. The label multiplicity and entropy steps remain written arguments.

**Full suffix hull.** For a supplied row mark reachable flags strictly after $j$ in descending order. Mark a site if its constant is one or its guard reads some marked site. The span of actual suffix flags on the full control cube is the coordinate space on these marks. Induct from the end. A zero-constant guard reading a marked site is a nonzero linear functional on the already proved span, so it is nonzero on at least one actual assignment. Toggling the new control there provides the new coordinate difference. Constant one works on the all-zero assignment. An unmarked site stays zero. This proves the span claim without joint feasibility of arbitrary marks.

Let $`u_a`$ be the rank of the marked columns of $`T_a`$ modulo $`W_a`$. Elimination therefore gives an upper bound $`K_a\le 2^{u_a}`$ for the actual number of cosets, with equality on a full free suffix when every point of the corresponding quotient is reached. Alternatively, pool all possible outputs for this row into one affine slice of dimension $`d_a+u_a`$. The representative count gives

```math
 N\rho\le \tfrac32\sum_a w_a\,2^{(d_a+u_a)/2}.
```

Both ranks take polynomial time per supplied row by evaluating the affine map at zero and the unit vectors. This statement does not bound the number of nonzero leverage rows. It also permits strict overcounting of attainable cosets by an affine hull.

## A connected comparison on the retained law

Fix $`r\ge5`$, let $`F=\mathbb F_{2^r}`$, $`K=\mathbb F_{2^{2r}}`$, $`k=2r`$ and $`b=2r`$. Take $`\gamma\in K`$ with $`\gamma,\gamma^3\notin F`$. For example use $`\gamma^2+\gamma=\beta`$ where $`\beta\ne1`$ is outside the image of $`x\mapsto x^2+x`$ in $F$. This image has half the field size and $`\gamma^3=(1+\beta)\gamma+\beta`$. In one binary basis for $F$ use the two maps on $`F^2`$

```math
 P_c(x,y)=(\gamma^c x,\gamma^{3c}y),\qquad c\in\{0,1\}.
```

Their images are complementary $k$-planes. The cubic graph in $`F^2`$ spans it. For example an annihilating trace functional has the form $`\mathrm{Tr}(a x+b' x^3)`$. As a polynomial on nonzero $x$, the two exponent orbits modulo $`2^r-1`$ are the distinct rotations of a single one and of two adjacent ones. Each has length $r$. The polynomial has degree below $`2^r-1`$, so vanishing everywhere forces every coefficient zero. The trace functionals exhaust the binary dual since the trace polynomial is nonzero of degree below the field size and multiplication by any nonzero field element is bijective.

**State.** Use a branch bit $e$ with probabilities $`3/4`$ for one and $`1/4`$ for zero, an independent fair chart bit $q$, and an independent uniform subfield point $`t=(x,x^3)`$. Use the pure state with positive square roots of these probabilities on the following distinct control strings, ordered as written.

* The first control is $e$. Two banks follow, each with two blocks of $k$ controls. All controls of bank $q$ are one and the other bank is zero. These are the first $`i=4k+1`$ sites.
* The next $k$ controls are copies of $e$. They end at $`j=i+k`$. Write $X$ for this free gap word when allowing arbitrary controls, and $l$ for its last bit.
* The remaining free controls are $`z=t+p_q`$ and $q$, where $`p_0=v`$ and $`p_1=u`$ are distinct vertical unit vectors in $`F^2`$.

**Guards and columns.** Every prefix permission reads $l$. The first control has permission $l$ and column $`h=P_0u`$. In bank $c$ the first block permissions form the word

```math
 z+(1-c)v+cqu+l\mathbf 1 .
```

Its decoder columns form $`P_c`$. The second block permissions are $`X_s+l`$ for $`s\lt k`$ and $l$ for $`s=k`$. Choose a placement bit $o$ shared by both banks. The second block columns are those of $`P_{c+o}`$ with chart subscripts modulo two, but add $`P_c\mathbf 1+h`$ to the last column. All gap and suffix sites have zero column and permission one. The decoder offset is zero. Each old column is nonzero, each later site is read, and the graph is connected through $l$. Every crossing bit is observable in the sense of the parent. The two placements have identical guards, states and spectra.

Let $`D_c`$ have the columns of $`P_{c+o}`$ with its last column **replaced by their sum**. This is still a basis. When the first control is one and bank $c$ is active, the output under arbitrary gap flags is exactly

```math
 P_c(z+(1-c)v+cqu)+D_c X .
```

The last-column correction cancels both the first control and the first block's dependence on $l$. Forgetting the first control because it vanishes on accepted tapes leaves an extra bit of quotient rank on the aligned second chart. The representative used in the proof starts with one.

In an actual control string $`c=q`$. For $`e=0`$ the label is $`P_q t`$. For $`e=1`$ it is shifted by the nonzero last vertical basis column of $`P_{q+o}`$, since $`D_q\mathbf 1`$ equals that column. This takes it off the graph. Graph membership alone gives $`p=1/4`$.

**Actual selected pair.** Fix $`R=2`$, $`\epsilon=3/4`$, so $`\sigma=9/256`$. At cut one the truncation is exact. The crossing permission is $l$, so for the accepted class the right sum is the label and its largest atom is $`2^{-r}\lt\sigma`$, attained at zero. At every cut from two through $`j-1`$ the prefix distinguishes $`(e,q)`$ by its first two controls, and the suffix still contains $l$ and $q$. Given these two bits the prefix is fixed. The four squared Schmidt weights are $`3/8,3/8,1/8,1/8`$. The rank-two truncation keeps only $`e=1`$. The first permission reveals $l$ at all those cuts, so the accepted class has zero denominator and no right hit. At cut $j$ the state separates into two product terms indexed by $q$. The truncation is exact and the right sum always zero. Thus $`J=j`$.

At $i$ the positive-leverage rows are the two prefixes with $`e=1`$, each of weight one. Using the actual suffix of a retained word in the matching chart gives its label. The other chart instead acts on $t$ shifted by $v$ or $`u+v`$, with the same first coordinate and a nonzero vertical change. This is always a nonzero vector. Transversality rules out a match, including at label zero.

At a cut $`i+s`$ with $`0\lt s\lt k`$, the two representative rows further set exactly the first $s$ gap flags to one when completed by the actual zero remainder. The additional output is the sum of the first $s$ columns of $`D_c`$, nonzero with a nonzero first coordinate in its plane. It breaks the matching chart. In the other chart with $`o=0`$, that sum cannot equal the shifted $t$ there. Indeed equality with the true label would first force $`t=0`$ by transversality, leaving a purely vertical shift. With $`o=1`$ the sum belongs to the true chart, leaving an uncancelled nonzero component in the other chart. Thus $`I=i`$ always.

**Information comparison.** The later action reveals both first-block permissions, hence $`z,q`$ and $t$. The two charts meet only at zero. Consequently

```math
 I(Y\,;\,C_J\mid I,J)=H(Y)=r+1-2^{-r}.
```

The actual label span has dimension $`4r`$. A single global affine-slice bound or the parent fixed-pair estimate with its permission information costs $`2r+O(1)`$ bits. In the aligned placement $`o=0`$ each represented row has just one coset even over **every possible** suffix. The new fixed-pair inequality costs $`r+O(1)`$. Indeed $A$ is the chart, the image is fixed given $A$, and $`d_A=2r`$. This also gives $`r+O(1)`$ from the weighted support count alone. Changing only the second blocks' columns to $`o=1`$ instead gives $`2^r`$ cosets on each row's compatible tapes, one per $t$. Including the opposite chart adds the disjoint vertical shift of the subfield graph, doubling that number. The entire suffix cube gives $`2^{2r}`$ cosets. The latter comparison precludes deleting the image term in this calculation by assuming alignment. It does not prove a matching lower bound on every other accounting strategy.

This is a comparison at the **same selected cuts**, also after conditioning on them in the true filtered law. Substituting the general tail upper bound for the known gap wastes slack on this example. Direct inspection of the prepared distribution also gives the label entropy. Neither preparation nor factoring an unknown input into these two charts follows from the inequality.

## Checks and scope

Run `python3 -B experiments/counting_translated_gap_images_instead_of_crossing_records.py`. [The checker](../experiments/counting_translated_gap_images_instead_of_crossing_records.py) first repeats the one-row pilot. On the low-coordinate subgraphs with 4 and 16 labels, every later record identifies the point and the translated images on those records number one versus 4 and 16. This initial comparison only used the retained records. Separately, 350 arbitrary small suffix systems give 18,116 gap completions and 56 strict hull overcounts.

The two-chart tests use $`r=5,6,7,8`$, with the first size replaying every gap substitution at every retained record for both positive rows on each placement. At $`r=8`$ the cuts are 65 and 81, with 512 names and 511 labels spanning 32 output coordinates. The aligned count is one. The turned counts are 256, 512 and 65,536 at the three scopes. The checker works on the exact supports of the rank truncations, verifies the orthogonal splits before the selected right cut and uses the product decomposition there. No floating point thresholds are needed.

The signed archive at `b939688d5` also passed `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TranslatedGapRows.lean` with Lean 4.19 and `propext`, `Classical.choice` and `Quot.sound`. The transfer needs one common earlier projector and a classical guard substitution. The [conditional positive semidefinite comparison](approximate-psd-ranks-of-the-two-cubic-totals.md) allows unrelated models at different records. It need not supply these common weights. The result changes a tool for information bounds. No verified SAT selector or complexity class implication follows.
