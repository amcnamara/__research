# Joining public token matchings across small residue intersections

**Two bounds play different roles.** From the shuffled source triples alone, a polynomial trial returns a checked assignment and a passing public pair with probability at least one half on every covered YES. One bound prices the contribution list of each matching component. The other prices the intersections of the prefix and suffix spans in an acquired order. Global rank can be linear in the number of components.

Even **zero** dimension at every cut cannot replace the first bound. A single complete matching component with two token signs and arbitrary quinary charges encodes proper 3SAT. Its local image can contain exponentially many vectors. Deciding membership of one prescribed vector is NP-hard. The large component obstruction and the positive chain use the same clause grammar.

## Actual component images

Use the previous input grammar, replacing its global rank cap by the two checks below. Start with the [signed destination grammar and incidence reduction](reading-a-public-pair-through-signed-destinations-and-unequal-charge-rows.md#what-survives-the-matching-equations) at `004e89fa`. Keep the group in its list of cyclic factors, without allocating a full character table. The [reader](../experiments/join_matching_images_across_public_charge_cuts.py) at `93026440` defers the global cap only for this step. It checks the caps below before the corresponding enumerations. We use $M$ for the number of source clauses.

After trimming to allowed edges, take the connected components of the bipartite graph on token and site names, keeping all parallel choices. Each component has equally many vertices on both sides, since an ordinary perfect matching exists or was already found impossible. Different components can choose their matchings independently subject only to the remaining charge target.

In each component $i$ write the edge labels as

```math
                  \ell_{uv}=a_u+a_v+d_{uv}.
```

Set a root potential to zero and solve for the other potentials so that all tree-edge differences vanish. Every matching in this component pays the constant $`c_i=\sum_u a_u`$ plus a sum of differences. Let $`L_i`$ be the product of the two prime-field spans of these differences and put $`H_i=|L_i|`$. This is exactly the span of the variation of the matching sum. For any linear functional in either prime, constancy on matchings implies that the evaluated labels are vertex potentials by the directed cycle argument in the incidence reduction. Subtract the computed potentials. The residual potentials vanish in sum on each tree edge, so alternate between two opposite constants and vanish in sum on all edges. Thus the functional kills every difference. The converse follows by summing the displayed decomposition. Taking both field spans is valid since the group orders are coprime. The attainable image may still be a strict subset of that product.

In each field select the echelon pivot positions of $`L_i`$. Restriction to them is injective on $`L_i`$, and all projected vectors can be enumerated in $`H_i`$ steps. For each actual image entry keep the full difference vector and the matching that gave it. Require $`H_i\le M`$. On at most five vertices per shore, enumerate all row choices with distinct columns. This is a constant bound because there are at most two choices per column. Otherwise apply [the small group determinant and cofactor search](reading-a-public-pair-through-signed-destinations-and-unequal-charge-rows.md#one-coefficient-and-its-witness) to the local projected labels. It is essential that each combination be realized by one matching. A possible sum in each coordinate separately does not suffice.

Use $`r=\lceil\log_2(2\sum_i H_i)\rceil`$ fresh tapes for each randomized component. At a component of side $`n_i`$ with $`E_i`$ allowed edges, let $`F_i`$ be the least positive power of sixteen at least $`2n_i`$. The tapes cost $`rE_i\log_2 F_i`$ fair bits. Reuse the tape across all local targets in a trial. For any attainable target each trial misses with probability at most $`n_i/F_i`$. Keep the union of returned witnesses. With probability at least one half **all** attainable lists are complete by a union bound. Each stored entry is real even on failure. An upper bound for a randomized component is $`O(rH_i^2 n_i^4)`$ field operations for cofactor searches, plus polynomial preprocessing of tags and field arithmetic. No determinant on the full joint label group is required.

## Pricing the join and finding the order

Use [Kashyap, Section 2.2](https://arxiv.org/pdf/0705.1384#page=4) for the rank connectivity convention, alongside the [syndrome trellis](summing-the-first-edge-on-an-affine-syndrome-trellis.md#computing-the-masses-and-drawing-the-actual-word) at `978cc471` and [whole-block interfaces](recovering-one-exterior-across-small-whole-star-linear-interfaces.md#exact-block-loss-minimization) at `2588422b`. They give the linear cut calculation. The additional data here are sparse sets of attainable vectors, each accompanied by a signed matching witness.

Join two components by an auxiliary edge whenever $`|L_i\cap L_j|>1`$. Start in a minimum degree component, breaking ties by recovered token indices. Use breadth first order, restarting in the same way on remaining components. This is a polynomial rule, with no guarantee of finding every good permutation. Check the actual order. At each cut let $U$ and $V$ be the sums of the preceding and remaining subspaces. In each prime $q$ compute

```math
             w_q=\dim U_q+\dim V_q-\dim(U_q+V_q).
```

Require $`W=\max 3^{w_3}5^{w_5}\le M`$. These two polynomial caps on $`H_i`$ and $W$ may each be increased to any fixed polynomial at the corresponding cost. Only an order returned by the algorithm is promised to pass. A sparse pairwise graph alone does not prove the width.

For each candidate marker let $T$ be its reduced target minus the component constants. Begin at residual $T$. Subtract each stored difference sum in the next component and keep the new residual only if it belongs to the remaining suffix span. Keep one predecessor and one local matching per new residual. The live states are contained in $`(T-U)\cap V`$. Subtracting one such state injects the live set into $`U\cap V`$. Hence each layer has at most $W$ states. The end test is zero. Equal residuals have identical future conditions because the remaining matching components are disjoint. Backtracking fixes one whole matching and the earlier field substitutions yield all original bits.

There are at most $`W\sum_i H_i`$ transitions per marker, each using polynomial arithmetic. All widths, local spans and memberships use elimination on explicit coordinates. Acquire the order before realizing any images. All caps and trial counts hold even on NO. Empty residual lists terminate and every returned assignment is checked on the input. Use the [canonical half-chain split and both verified calls](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows). Its costs in half-chain units are at most $`649B/2^{20}`$ on both sides, so both are below the incident threshold. The previous polynomial clock includes full expansion, repeated independently on either fixed public forcing sign.

## A chain with growing effective rank

In `chain` in the [checker](../experiments/check_disagreement_of_adjacent_public_matching_charges.py) use even $`m\ge4`$ components of side $`k\ge3`$, with $`k\equiv3\bmod 15`$. Each has the complete bipartite graph, with all exclusions at each site. In local numbering, token one requires a one wherever it goes. Token zero requires a one only at site zero, demanding zero elsewhere. The rest all require zero. Thus the site sum of component $i$ is $`S_i=1+z_i`$ where $`z_i`$ records the event token zero goes to site zero. Both options occur, with $`k!-(k-1)!`$ and $`(k-1)!`$ matchings respectively, before the torus lifts.

The original marker and offset are pinned to zero. Their complements can each supply a one to a torus. Between successive components $i,i+1$, starting at zero, use an independent torus for the indicated sum, required to vanish.

| Start | Prime | Sum |
| --- | --- | --- |
| Even | 5 | $`S_i+k-S_{i+1}+2`$ |
| Odd | 3 | $`S_i+k-S_{i+1}`$ |

Both impose equality. The two end tori use prime three. At the first end use $`S_0+1`$, forcing $`z_0=1`$. At the other use $`S_{m-1}+1`$ for YES and $`S_{m-1}+2`$ for NO. This reverses the offset sign at the last torus. The two separate systems have $`2^{m/2-1}`$ and $`2^{m/2}`$ compatible profiles respectively in **either** print. Jointly there is only the all-one profile on YES and none on NO.

In either prime each component changes exactly one coordinate, and the coordinates within that prime have disjoint supports. Their variation spans therefore survive the incidence reduction with ranks $m/2+1$ and $m/2$. The joint group order $`3^{m/2+1}5^{m/2}`$ grows exponentially. Every local span has order fifteen with only two attained vectors. The intersection graph is the path with edges alternating between five and three. Starting at either end gives $W=5$. This remains true after any invertible row mixing within each field. Direct propagation along the path also works once these two options are known. This control distinguishes the global table price without requiring that the join outperform propagation on a known chain.

## The local task alone

A single component has $W=1$. In `proper` take any 3CNF with $n$ variables and $c$ nonempty clauses of three distinct variables each, $`n,c>0`$. Choose the least multiple $k$ of three at least $n+2c$. Use one complete component of side $2k$, half of whose tokens demand ones at all their destinations and half zeros. Assign the first $k$ sites to the $n$ input bits, two private slack bits per clause and any fillers. These sites can take arbitrary values. Balance on the remaining $k$ sites to obtain $k$ ones overall and match each sign bijectively. The ternary torus on all sites accepts automatically.

For each clause let $s$ be its number of true literals. One quinary torus reads the three corresponding signed sites, its two slack bits $u,v$ and both complemented constants. Its equation is

```math
                    s+u+v+2=0\pmod 5 .
```

For $s=0$ the sum ranges from two to four. For $`1\le s\le3`$, take $u+v=3-s$. These are exactly the admissible clauses. All tori have independent private extensions. Varying a slack bit and compensating in the balance sites changes just its own quinary coordinate. The rank after incidence reduction is $c$, and the actual image before testing the target has at least $2^c$ elements.

Thus even given this component and its charge map, deciding whether its image contains the target is NP-complete. Membership uses the matching. The same reduction works on shuffled input via the checked printer in polynomial size, with the repeated variables using distinct private torus partners. The [two-call verifier implication](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run) would put SAT in RP for a classical polynomial-clock public pair producer of inverse-polynomial success on every YES here, or BQP for a quantum one. Under the external premise $P=BQP$ the latter would give $P=NP$. Neither producer is provided for this unrestricted local image.

## Checks

Run `python3 -B experiments/check_disagreement_of_adjacent_public_matching_charges.py` at `3a8fa1a4`, then separately with `hard` and `physical`. The checker shuffles original names, polarities, literal order and row order, using seed 1338. The receiver sees only those rows. Saved generator data check the answer afterwards. The following sizes hold on both outcomes.

| Components | Side | Original names | Clauses | Joint order | Random comparison bits |
| --- | --- | --- | --- | --- | --- |
| 4 | 3 | 7742 | 69659 | 675 | 1008 |
| 10 | 3 | 17978 | 166871 | 2278125 | 3240 |
| 4 | 18 | 10862 | 89219 | 675 | 72576 |

On side three the direct enumeration has zero random cost. Forcing the randomized branch gave the same lists on both outcomes. Independent row additions, $8m$ in each field, preserved the recovered order. On ten components the earlier global cap refused both inputs. The separate projections retained sixteen and thirty-two profiles. At side eighteen the receiver used the randomized branch directly. All positive words were verified twice, in public and original order. Each negative join emptied.

The `hard` test uses all eight sign combinations on a triple, then replaces the all-negative clause with a second $(1,-2,-3)$. This gives no solutions and just $111$ respectively. Each signed instance has 24166 variables, 269465 clauses and one component of side 42. The cap refuses both since $5^8=390625$. All 64 local comparisons per instance agree. Given the unique small solution separately the checker also constructs the matching and verifies the large positive word.

The `physical` test exercised [both public lead positions](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) on both signs of each positive. Here $`Q=2^{38}`$. Values of $P(2)$ in sign order were 133098553304 and 187552835420 on four small components, 228395990434 and 239942634388 on ten, 189831783904 and 48173068005 on four larger components. The nonconstant direction was checked as well. A [separate single-lead method](a-single-fixed-lead-on-canonical-public-pairs.md) already suffices for assignment recovery. The full-address guarantee uses the proof above. Literal two-call verification ran on the shortened hub control for both recovered raw marker values and both forcing signs. All eight calls verified on 3144952 rows with threshold 393119 and maximum weight 371202.

[JointMatchingResidues](../lean/JointMatchingResidues.lean) was checked with `lake env lean --trust=0 -DwarningAsError=true JointMatchingResidues.lean` in the Lean 4.19 Mathlib environment at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Under the stated additive subgroup and basepoint hypotheses, `live_subtype` proves the injection and reports only `propext`. The three input bits and two private bits are covered by `signed_charge` without axioms. These checks leave parsing, finite field arithmetic and the charge reduction to the arguments and executable tests above.
