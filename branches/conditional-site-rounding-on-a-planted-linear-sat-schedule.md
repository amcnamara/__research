# A signed SAT schedule that defeats named-order conditional rounding

There is a connected growing family of satisfiable degree-54 linear SAT stars on which the independent fair-site conditional-expectation reader returns \(152q\) failures in each orientation, above the original strict cutoff \(151.875q\). This holds for every prime \(q\ge61\) in the displayed naming order. The result prices the deterministic public tie rule, including its conditional-mean choice at every site. Coupling individual edges gives a passing word at every size and two passing opposite exteriors for all sufficiently large sizes. Both words also passed on the smallest pair of literal files. [Individual-pair constructor](matching-received-row-pairs-on-linear-signed-sat-stars.md) · [All signed masks, original file emitters, and independent literal scores](../experiments/check_conditional_site_rounding_on_linear_sat_slope_schedules.py)

## Why the public decisions repeat on the growing instance

Use the sites \((j,y)\) for \(0\le j<60\) and \(y\in\mathbb F_q\), numbered first by \(j\) and then by \(y\). The \(54q\) stars are the lines \(y=aj+b\), \(0\le a<54\). Pair the slopes consecutively. Each slope pair has a specified permutation of the sixty columns, forming its thirty ordered row pairs, and a fixed 60-bit literal-negation mask. Its second slope reverses the entire mask on different actual sites. All data are provided in the checker. The permutations are reproduced by shuffling sixty columns separately for each pair with the specified seed. They are producer data. The matching and conditional-expectation receivers operate on recovered signed clauses.

Every site occurs on 54 physical stars. Any two lines meet at most once. At column \(j\), each individual site sees exactly one star of every slope. No star sees two sites from the same column. If all earlier columns were fixed to zero, fixing some earlier sites of the current column cannot change the conditional calculation at its next site. It therefore suffices to check one conditional comparison per column. For each row with previously specified bits, discard the row if any literal is already true. The remaining row contributes a critical Bernoulli variable of probability one, one half or one quarter. Compute the conditional optimized cost from the two bank-tail products for each of the two next choices. Sum over the 54 templates. The paired negation masks exchange the two exterior orientations even when the prefix is fixed. The signed certificate gives
\[
 E_j(0)\le E_j(1),\qquad [E_j(0)+E_j(1)]/2=E_{j-1}(0)
\]
at every step, starting at \(54h(15,15)\) and ending at exactly 152. All 60 comparisons are integer calculations with denominator \(4^{30}\). Taking zero on a tie makes the whole named word zero by induction. Both the summed-mean and squared-positive-deviation choice in the matching reader with no matched pairs select the same zero path, since the two orientation totals agree at every compared branch.

The fixed 60-bit witness in the checker makes every signed pair in one entire bank opposite, for both members of each slope pair and for every intercept. Its two complementary assignments have zero optimized loss. There is nevertheless no solution of the full odd-literal affine equations, and neither constant-pivot binary formula is satisfiable. Check these assertions first on the 60 columns with one pivot per slope. For any odd prime cover, summing the odd-literal equations over the intercepts would give a solution on the columns. In the binary case take the columnwise majority of a purported satisfying assignment. Two strictly false majority literals would be false together at some intercept of their row. This would contradict satisfaction. The unsigned pair graph is connected at every prime. In its column graph an oriented edge \(j\to k\) at slope \(a\) changes the fiber index by \(a(k-j)\). A spanning-tree potential reaches all 60 columns. The gcd of its integer residuals around the remaining edges is one, so the closed walks generate the entire fiber. The column graph is nonbipartite, and an odd closed walk can be repeated \(q\) times to close in the cover.

For all sufficiently large primes the previous signed-fork reader also reaches its constant section. The opposite signs on the first two lines at their common site exclude every longer numbered divisor. The pair graph contains a single large connected component, excluding the isolated-pair and triangle recognizers. All stars have the same pair-component profile, excluding two distinct omission shores. The missing-cooccurrence sets in the single connected scope have size at least \(60q-59\cdot54\), since a site meets at most 59 other sites per star. For \(60q>3(59\cdot54)/2\) three such disjoint sets cannot partition the scope as required by the signed-index inverse. Together with the inconsistent odd equations this leaves the constant exterior. At the smallest prime the complete numerical comparison is run separately. [Exact complete-domain and triangle branches](../experiments/separating_mixed_services_on_numbered_sat.py) · [Paired index-class test](../experiments/removing_copy_indices_from_complete_signed_stars.py)

## The original two-file comparison

At \(q=61\) there are 3,294 pivots and the strict cutoff is **9,264.375**. The 1,877,580 bare clauses and 2,470,500 decorated clauses give the following optimized prices. The signed files have SHA-256 prefixes 640222ca4363 and 81ed2d210f7e. Both readers independently recover their ordinary rows from the signed bytes.

| Exterior choice | First loss | Complement loss |
| --- | ---: | ---: |
| One-bank individual matching | 7,374 | 7,330 |
| Independent rounding in numerical order | 9,272 | 9,272 |
| Independent rounding in reverse order | 6,710 | 6,710 |
| Previous pair-conflict bank | 8,703 | 8,746 |
| Previous active-cycle reader | 9,272 | 9,272 |
| Previous affordable blocks with their chosen pivots fixed | 12,524 | 12,524 |
| Same block exterior with optimal physical pivots | 9,249 | 9,249 |

The reverse order, the previous bank, and the reoptimized block exterior already pass these files. The schedule separates the named-order independent method on a growing input and gives a reproducible comparison to three stronger alternatives on the same native clauses. The uniform arbitrary-sign matching guarantee is independent of this naming order. [Literal packed backtrace](../experiments/packed_numbered_words_on_physical_sat_conflicts.py)
