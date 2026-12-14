# Seven or fifteen copies for arbitrary charge rows

**The sharp worst-case maximum multiplicity in one decisive count is seven when omissions are permitted and fifteen when every site must occur.** This holds for the numbered two-prime construction below. Each upper bound has a deterministic polynomial acquisition procedure. A second procedure decides the same marker using two small counts and a test of their difference. Thus the lower bounds price the single-count method only.

## Scope of the result

Grant the [numbered inverse and degree-four projections](one-bounded-integer-from-the-numbered-cubic-syndrome.md), [real token bounds](one-signed-count-among-crossed-modular-relations.md#both-marker-trials), [projection realization](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md#the-precise-projection-in-each-field) and [two earlier repetition thresholds](three-copies-of-a-demand-site-in-one-bounded-integer.md). Use the same disjoint clusters of 120 sites, one cluster $T$ of 133 sites, and sixty tokens of either sign per cluster. In their hidden orientations let $`W_i`$ count ones, $`w_i=W_i+[i=T](\beta+\kappa)`$ for marker trial $`\beta`$ and fixed bit $`\kappa`$. Replace the old generators by arbitrary matrices $`A_3,A_5`$ over the indicated prime fields, imposing

```math
                   A_3 w=0,\qquad A_5 w=0.
```

Each cluster has a nonzero column in at least one matrix. The column for $T$ is nonzero in both. A growing extension with extra half-count equations is given below.

Use the same meaning of a single count as in [92638443](three-copies-of-a-demand-site-in-one-bounded-integer.md#acquiring-the-count). On the designated tuple of all demand representatives, let $c$ be an integer coefficient per site. One sign is used at a site, with $`|c_i|`$ literal copies, zero meaning omission. Require a row in both projected coefficient spaces. Check all integers within its term count having the two verified, sign-corrected residues by the actual real Gram screen with that one total. A count is **decisive** if none passes for the wrong marker. The lower bound allows choosing the best such vector even with advice. It says nothing about using auxiliary sites, multiple counts, or additional constraints beyond that screen.

The upper bound starts from the printed checks, syndrome, marked coordinate and budget $N/8$. It gets the intended tuple by the existing untyped high-multiplicity rule or a stride-two interval in the original order, as detailed below. The receiver is given no $`A_q`$, partition or signs. A verdict uses a layout with exactly one surviving trial. The clock is polynomial even on malformed data, with no conclusion on unhandled inputs.

## Realization on protected inputs

[Expand each row](../experiments/mixed_charge_rows_with_both_projection_obstructions.py) as in the earlier reduction. Represent its coefficients by centered residues and use repeated positive or complemented lists. Each whole occurrence list has length 120 or 135, so the complement implements negation. Discard zero rows. Split into parts of forty, using $q$ positive and opposite private signals across the boundary, and one fresh side-ten torus per part. Long rows and repeated signals still use at most fifty shifted positions per torus. Add one padded free clause per private link signal. Use the usual proper clauses for the two banks, fixed bits, and marker. This construction has polynomial size in the displayed generators and the number of clusters.

All genuine words have ordinary counts 60 and $`W_T`$ between 60 and 73. Therefore only $`w_T`$ can be nonzero modulo either prime. The two nonzero columns there require $`W_T+\beta+\kappa`$ divisible by fifteen. This forces $`\beta=\kappa`$. Choosing $`W_T=60+13\kappa`$ realizes it, including all links and spanning-tree completions. The [same regular encoding](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay) gives reachability and protects this mark. A linear lift of the other sign still exists by fixed controls, balanced token placements and moving defects.

On the genuine layout the two systems on the designated sites are **exactly** the indicated projections after replicating each column over its cluster with the actual literal signs and affine constants. Forward inclusion is the numbered conservation calculation, followed by elimination of private links. For the reverse take any field solution of the stated cluster equations, choosing counts from 58 through 62 for its residues after subtracting the marker offset. Solve this prime's graphs, leaving moving defects on the other prime. The [signed ten-token construction](one-signed-count-among-crossed-modular-relations.md#exact-projected-ranks-including-the-extra-binary-tests) has at least 55 sites per bank and at least 21 after freezing six, also for every binary probe through three labels. Free and repeated controls are fixed before these laws. Private padded records are then deterministic. This gives the required moments even through singleton propagation. Swaps of a zero and one force constant coefficients per cluster and the arbitrary cluster solutions force the precise row space, as in the parent proof. Arbitrary row dependencies do not change either step.

## Finding one count

The [reader](../experiments/centered_integer_from_arbitrary_projected_charge_rows.py) has one preliminary restriction for the split inputs below. On the unsplit class it has no effect. For each nonzero order-three signed column class of size exactly 120, require the order-five row coefficients to obey the same relative signs within the class. Here such a class is one whole rigid cluster. To intersect the row space with a condition, use one violating row to clear that condition from every other row, then drop the violating row. Carry constants through each operation.

In the resulting spaces group columns by simultaneous equality up to a common sign. Every cluster is wholly contained in a class, including clusters with one vanishing column. In any one class comparison with its first member gives the true relative polarity within each contained cluster, since at least one column is nonzero. Exactly one class has odd size. It contains $T$ and may contain other clusters.

Choose the first member of this odd class. At each prime take **any** row nonzero there and scale that coordinate to one. The normalized rows have the same unit coefficient $t$ on the true $T$ after restoring orientations, since both used the same pivot. Write $a,b$ for the respective centered coefficient vectors in the received orientation. Take ordinary centered Chinese remainders

```math
                 c_j=((10a_j+6b_j+7)\bmod15)-7.
```

Because centering is odd, this choice respects relative signs in every cluster. For full support replace every zero by fifteen times the member's computed sign relative to its class representative. This also respects every cluster's signs. Verify both rows in the original spaces and add $`\sum_j\max(0,-c_j)`$ to **each** affine right side. If any acquisition or verification step fails, leave that tuple inconclusive.

Let $g$ be the sum of absolute coefficients on clusters, one coefficient per cluster. The count has at most $15n$ terms on $n$ sites. The old real bound with repeated directions gives slack at most $`62\cdot15n/(2(L+1)^2)<1`$ since $`n\ge133`$ and $`L\ge2n`$ in the true layout. Every passing integer satisfies

```math
    60g\le V\le60g+13,\qquad
    V\equiv -t(\beta+\kappa)+13[t=-1]\pmod{15}.
```

Thus the other trial misses the interval by one in either orientation. An honest word supplies its own passing count. Beyond the earlier projection work the procedure uses polynomial row elimination and at most $15n+1$ real calls per tuple. In particular it never enumerates lists of field vectors.

## Sharpness at seven

Take two clusters $T,U$. In the two fields give $T$ coefficient one and $U$ coefficients one and two respectively, in a single equation at each prime. Other columns may be added and these two columns may be extended with zeros. For any row at bound six, all site coefficients within either cluster agree in the hidden orientation since their differences are multiples of fifteen of magnitude at most twelve. For these coefficients $t,u$,

```math
             u\equiv t\pmod3,\qquad u\equiv2t\pmod5 .
```

Unit $t$ requires magnitude at least seven on $U$.

Could a different $t$ help? Fix an honest placement at the true sign. On the wrong trial, keep all other site bits and vary $`W_T`$ from 60 to 73. Both endpoints have real witnesses. Use ordinary injections and [positive semidefinite moments of the independent defect laws](thirteen-shared-demands-survive-every-single-record.md#the-real-matrix-after-a-pin), with controls fixed, sharing only the mean axis. Every used local pattern passes the binary probes. This works irrespective of how far an endpoint is from balancing an equation. Convex interpolation is allowed in the real Gram screen, including the equation for the expected weighted total.

Measured from the count at $`W_T=60`$, the required excess is $-t$ modulo fifteen. Indeed the 60 baseline is zero at both primes, the other placements meet their equations with the true $`w_T`$ zero modulo both, and the wrong trial has $`\beta+\kappa=1`$. Complemented terms contribute identical offsets to baseline and test. The segment from zero to $13t$ contains zero if $t=0$, and covers a complete set of residues if $`|t|\ge2`$. For example $t=2,u=-1$ permits excess thirteen halfway along. Thus no vector at bound six is decisive even with arbitrary omissions. This obstruction uses actual feasible real matrices, so allowing numerical slack cannot remove it.

## Sharpness at fifteen on the same input

Use two generator coordinates in each prime, with $T$ and $U$ in the first coordinate as above. Define

```math
    P_q=\{(0,1)\}\cup\{(1,i):0\le i\lt q\}.
```

Add 24 rigid clusters, one for every pair in $`P_3\times P_5`$, using the indicated two columns. **Every cluster is active in both fields.** For any two linear combinations of the rows, choose in each $`P_q`$ a point killed by the corresponding functional. If its second coefficient vanishes take $(0,1)$, otherwise solve for $i$. Their pair gives a whole cluster on which the proposed coefficients vanish at both primes. Full support needs a nonzero multiple of fifteen on each of its sites. This lower bound does not even require decisiveness. It persists after appending further rows vanishing on the grid, and together with the previous paragraph gives both sharp bounds on one family.

## A comparison with growing separate lists

Add $`r\ge1`$ rigid clusters. For each use a separate unit row at three. At five put the whole cluster in the first row with coefficient one and impose an additional unit equation on its first sixty sites. The [split argument](three-copies-of-a-demand-site-in-one-bounded-integer.md#when-the-earlier-list-product-misses) realizes the exact order-five projection by choosing the two half counts in 28 through 32. Keep the old order-three proof. The high-multiplicity rule still selects the same demand representatives under arbitrary common permutations. Indeed the extra link bits are free before balancing, each repeated shift still has only one control, and each torus can have its own defect. The [earlier high-event census](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#growing-controls) bounds every other two-sided multiplicity below sixteen with the link aliases of size two and inserted free aliases of size four. The token argument on a 120-site pool uses permutations. After two tokens have been fixed both polarities remain available among the others.

The preliminary restriction at five identifies each added cluster by its own size-120 class at three. Signed constancy across the two halves eliminates exactly its extra equation from the order-five row space. The remaining rows still test the whole cluster in the first equation. Thus both upper bounds hold. For the interpolation control keep 30 ones in each half on the added clusters. All appended rows vanish on $T,U$ and the grid. Both lower bounds persist.

Compare three other tests.

1. On the very same tuple the [three-copy rule](../experiments/one_weighted_integer_on_numbered_demand_clusters.py) cannot return a decisive count by the bound-six obstruction. Its proposed unit root in the odd ternary group would force a unit on $T$.
2. For the [simultaneous cluster list](../experiments/cluster_counts_before_a_common_signed_row.py), each added pool gives two distinct classes of size sixty. Each admits every total in the real screen by completing the other half to 60 and using defects. The unsplit simultaneous groups each have one total except for the odd one with fourteen. The product is $`14\cdot61^{2r}`$. This exceeds the cutoff $120(26+r)+14$. At $r=0$ the earlier list method succeeds.
3. The all-interval comparison is on the [specific ordering with inserted quartets](three-copies-of-a-demand-site-in-one-bounded-integer.md#checking-the-rest-of-that-reader). It carries over verbatim for the old list algorithm with this one change to its common local placement. At either prime give the unsplit $T$ exactly $`60+((-\beta-\kappa)\bmod q)`$ ones, all other unsplit clusters 60 and each split half 30. This zeros the selected field on **all** generators. A single observation of a site, two token destinations or a torus owner can still be made common to both field completions by the earlier argument. Intervals meeting two base labels exceed the cutoff by the same independent singleton groups. The free-pair and modulus checks use no generator information. Thus all its tuples on all admitted layouts leave both trials live. No failure of all alternative algorithms follows.

## A cheaper test when multiple totals are permitted

Take the same $a,b$ normalized independently at the common pivot. For each of $a,b,a-b$ enumerate its possible **signed** integers using the real screen. For signed values subtract the negative-copy offset after the literal test. Retain the verified first-field residue for $a$ and second-field residue for $b$. Test if some surviving difference equals the difference of two surviving values. This has polynomial cost and uses magnitudes at most one, two and three, respectively.

To see why this works, let $A,B$ be the two lower interval endpoints in signed coordinates. They are obtained by taking 60 times the sum of absolute cluster coefficients and subtracting the respective negative-copy offsets. Both intervals have width thirteen and the slack coefficients are the same $t$. Hence $a-b$ cancels the only variable cluster. The two real bounds force its signed integer to be exactly $A-B$, with the same subunit tolerance calculation. A passing pair $x,y$ must have $x-A=y-B$. That common excess lies in $`[0,13]`$ and satisfies the two residues of the one-count proof. This rules out the wrong trial. The same comparison works after the split restriction. The sharp seven and fifteen bounds therefore give no barrier to this multi-count reader.

## Evidence

* [Normalized reader and direct checks](../experiments/check_two_mixed_charge_columns_and_a_full_support_obstruction.py), f108d16c. The 225 pairs of functionals have respectively one, four, six, or 24 blocked positions in 192, 24, eight and one cases. Checked all fifteen centered values of $t$, 80 arbitrary mixed systems including one-prime zero columns and independent sign changes, 48 signed real totals and 24 complete miniature returns on 1,130,296 rows.
* [Printed comparison](../experiments/check_the_two_projection_obstructions_on_signed_shifts.py), 97246252. Both signs with the grid and one split pool have 3,253 sites, 277 parts, 1,345,579 variables and 18,661,916 base ternaries. Both honest words passed every base clause. The older product is 52,094 against 3,254. The chosen partial counts are 4,440 and 4,453, the full counts 5,340 and 5,353. The full vectors have 10,693 terms including 5,282 and 5,419 complemented copies. Both other trials give residues two and four with no passing integer. Without the grid, both 2,025,680-clause words passed. With eight split pools the restricted order-five rank falls from ten to two. These comparisons include renewed bases and permuted representatives. They use sparse elimination on literal torus templates, the actual affine substitutions and the proved bounds on real totals. Insertion counts and the unsplit and eight-pool sizes are indexed. The huge final check matrices were not constructed.
* Clean signed archives passed both Python suites and the preceding split control under `python3 -Bu` with NumPy. [MixedChargeWeights.lean](../lean/MixedChargeWeights.lean), eec8e174, compiled with Lean 4.19 using `lean --trust=0 -DwarningAsError=true MixedChargeWeights.lean`. The declarations `p3`, `p5`, `zero`, `centered`, `markerCost` and `difference` use at most `propext`, `Classical.choice` and `Quot.sound`. These check the arithmetic. The field realization, real witnesses and layout argument remain mathematical proofs.
