# How many ternary rows certify zero-loss parity moments?

Let \(H\ge4\). Suppose every nonempty set \(F\) of at most \(H\) proper ternary rows has more than \(|F|/2\) sites of odd incidence. For arbitrary row signs, the short-representation moment matrix is positive semidefinite through index degree
\[
                 d=\left\lfloor(3H+8)/20\right\rfloor .
\]
The associated Boolean functional has degree \(2d\) and annihilates every forbidden ternary corner against every multiplier of degree at most \(2d-3\). The previous sufficient index degree was \(\lfloor H/8\rfloor\). The leading degree constant increases by a factor of \(6/5\). Both degree bounds, the sign of every represented entry, and the localized corner equations are checked in Lean 4.19.0. [End-to-end declarations `original_horizon` and `improved_horizon`](../lean/ShortParityMoments.lean) · [Original finite argument](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md#feasible-boolean-moments-on-both-native-printers)

## The matrix and its quadratic form

Write \(\partial F\) for the XOR of the row scopes in \(F\), and \(\sigma_F\) for the product of their required spin parities. Set \(M(S)=\sigma_F\) when \(\partial F=S\) with \(|F|\le4d\), and set \(M(S)=0\) when the representation is absent. In particular \(M(\varnothing)=1\). For the original cutoff it suffices that **weak** growth \(|F|\le2|\partial F|\) hold through \(8d\). Two short representations of the same site mask have difference of boundary zero, so they agree. Composing representatives at indices \(I,J,K\) of size at most \(d\) uses at most \(8d\) rows. The new boundary \(I\triangle K\) has size at most \(2d\), and growth reduces the new length to at most \(4d\). The two signs multiply even when the representatives overlap. [Finite masks and uniqueness](../lean/ShortParityBoundary.lean) · [Endpoint conditions](../lean/ShortParityCriterion.lean)

The nonzero entries of \(G_{IJ}=M(I\triangle J)\) define equivalence classes. Choose a reference in each class and let \(s_I\) be the sign from \(I\) to its reference. Within a class \(G_{IJ}=s_Is_J\), and different classes have entry zero. For any finite index list and coefficients \(a_I\),
\[
             \sum_{I,J}a_I G_{IJ}a_J
               = \sum_{\mathcal C}\left(\sum_{I\in\mathcal C}s_Ia_I\right)^2 .
\]
The formal identity permits repeated indices and works over any commutative ring with the usual integer embedding. The positivity declaration uses only nonnegativity of zero, sums and squares. There is also a concrete integer specialization. [Signed blocks, square identity and PSD](../lean/ShortParityGram.lean)

When both \(|S|\) and \(|S\triangle C|\) are at most \(2d\), toggling row \(C\) multiplies the moment by \(\sigma_C\). For \(d>0\) the intermediate length is at most \(4d+1\le8d\), so weak growth suffices in both directions, including for a missing representation. In the eight-term expansion of a forbidden corner, complementing the subset of the three row positions gives coefficient ratio \(-\sigma_C\). Each pair therefore cancels after multiplication by the character on \(T\) if \(|T|+3\le2d\). The last inequality also covers the small-degree cases with no admissible multiplier. Linearity gives the polynomial statement. [Localized Fourier numerator](../lean/ShortParityCorners.lean)

## Deleting a row at an odd site

Suppose a current row set has size \(q>0\) and boundary size at most \(B\), with \(B\ge2\). If the boundary is nonempty, pick one of its sites and remove a selected row touching it. At least one of the three toggled sites leaves the boundary, so its size increases by at most one. From boundary zero remove any selected row, obtaining size three. Repeating gives a \(K\)-row subset with boundary at most \(B+q-K\) whenever \(0\le K\le q\). [`trim_rows`](../lean/ShortParityTernaryRadius.lean)

Under strict growth through \(K\ge4d\), any represented boundary of size at most \(2d\) has a representative of at most \(4d-2\) rows for \(d\ge1\). Indeed the strict bound gives at most \(4d-1\). Equality would force an even boundary of size \(2d\) and an odd number of ternary rows. Counting incidences modulo two rules this out. Thus the difference of two admissible representatives has size \(q\le8d-4\). The same bound covers a one-row toggle. If \(q>K\) and the new boundary has size at most \(2d\), deletion gives a \(K\)-row subset whose boundary is at most \(2d+q-K\). Strict growth gives
\[
                      3K<4d+2q\le20d-8 .
\]
Hence \(4d\le K\) and \(20d\le3K+8\) suffice for uniqueness on the moment domain, composition and toggling. With \(K=H\), the stated \(d\) meets both tests. For weak growth the representatives may have \(4d\) rows. The same deletion argument then suffices whenever \(20d<3K\). A saturated \(4d\)-row representative under weak growth through \(8d\) has every one-row toggle outside the \(2d\) site budget. The toggled row count is odd and at least \(4d-1\), so its odd boundary must exceed \(2d\). [Formal strict and weak radii, boundary parity and saturated toggle](../lean/ShortParityTernaryRadius.lean)

On the signed regular SAT reduction take \(H=\lfloor\delta L\rfloor\) on the original separated-repair expansion event. The published degree-preserving substitution transfers the larger \(2d\) to both microscopic printers with their common anchor. On NO the joint probability of the verifier gap and zero relaxed loss remains at least \(13/16\) by the parent result. The formal declarations assume the finite boundary inequality. The signed-pool probability estimate and native substitution retain their respective paper proofs. The result strengthens the relaxation obstruction on those inputs. Constructing a passing ordinary word on every YES remains open. [Probabilistic premise](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md#boundary-expansion-for-the-actual-ternary-rows) · [Native substitution](local-degree-transfer-for-five-row-source-loss.md)

The direct signed-pool count on the actual repaired SAT input strengthens its premise to $9/10$ growth through the same $H$. A further Lean declaration raises the index degree on that input to $\lfloor171H/580\rfloor$. [Signed-pool proof and nine-tenths transfer](near-tree-boundaries-in-the-repaired-signed-socket-lift.md)

## A sharp endpoint and an independent finite Gram

At \(d=1\) the minimum sufficient radius is exactly **four for strict growth and seven for weak growth**, uniformly over proper ternary systems. For both lower bounds take two copies of \(K_4\) with one edge removed from each. Each vertex is a row on its three incident edge sites. Replace the missing edge by a distinct terminal site at each of its endpoints. Identify the right terminal of the first block with the left terminal of the second. The minimum boundary sizes at row counts zero through eight are
\[
                            0,3,4,3,2,3,4,3,2 .
\]
All charges can be positive. With the four-row cap, the Gram on the three singleton terminals has rows \((1,1,0),(1,1,1),(0,1,1)\). The vector \((1,-1,1)\) has quadratic value \(-1\). Thus strict growth through three rows and weak growth through six rows each fail. The two sufficient thresholds follow from the radius theorems above. On the disjoint blocks weak growth holds through all eight rows. One block genuinely needs four rows to represent its two terminals. The existing entry evaluator uses the strict estimate \(2|S|-1\) and returns zero there. Under weak growth the connected-set enumeration needs the inclusive budget \(\min(4d,2|S|)\). [Exact profiles and literal matrices](../experiments/check_short_boundary_gram_classes.py) · [Strict-growth entry evaluator](../experiments/local_parity_moments_on_spaced_regular_lifts.py)

For the \(1{,}036\)-index comparison, use the cubic graph joining the fifteen pairs of six letters to the fifteen perfect matchings containing them. Its thirty vertices are the rows and its 45 edges are the sites. Seven negative row charges make the entire 30-row set contradictory. For every choice of the fifteen point rows, sorting the changes from line rows gives the exact minimum cut at each cardinality. Strict growth holds through sixteen rows. For each requested site mask, integrate edge differences on a spanning tree, verify the other edges and select the unique side of size at most eight if it exists. This gives an independent literal value for every one of the \(1{,}073{,}296\) Gram entries. The class counts are 721 singletons, 90 pairs and 45 triples. All 5,520 localized corners vanish. The named entry evaluator matched 108 targets. The two small terminal fixtures also passed 175 signed overlap tests and 5,324 row-deletion choices. [Independent checker](../experiments/check_short_boundary_gram_classes.py) · [Published reference counts](../STATE.md#hourly-research-audit--november-29-2026-1300-utc)

## Reproduction

From the repository root, with the pinned Lean executable on `PATH`, run

```sh
build=$(mktemp -d)
export LEAN_PATH="$build"
(
  cd lean || exit 1
  for module in ShortParityBoundary ShortParityCriterion ShortParityGram ShortParityCorners ShortParityTernaryRadius ShortParityMoments
  do
    lean --trust=0 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" || exit 1
  done
)
python3 -B experiments/check_short_boundary_gram_classes.py
```

The only imported library outside these files is Lean's `Std`. The axiom reports for `original_horizon`, `improved_horizon`, `gram_squares` and `false_corner` are `[propext, Classical.choice, Quot.sound]`. The report for `rep_unique` is `[propext, Quot.sound]`. [Pinned toolchain](../lean/lean-toolchain)
