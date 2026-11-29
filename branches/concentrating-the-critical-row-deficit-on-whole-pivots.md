# Concentrating a critical-row deficit on whole pivots

In a compact signed formula with fifteen positive and fifteen negative rows per pivot, write \(s=30P\). The two exterior literals of row \(e\) are simultaneously false with probability \(q_e\). Draw one named word independently per exterior component. Each pivot touches thirty distinct components, so its two critical counts are independent sums of independent coins. After seeing the exterior, choose the cheaper pivot value. Let \(F\) be the resulting number of failed ordinary clauses. Both microscopic printers have the same attainable loss. [Input and readout](choosing-compatible-local-words-on-the-complete-balanced-printer.md) · [Previous maximum per-row bias](how-much-critical-row-bias-passes-the-compact-pivot-verifier.md)

## The sharp price of the total deficit

Let \(D=s^{-1}\sum_e(1/4-q_e)_+\), \(A=s^{-1}\sum_e|q_e-1/4|\), and \(H_0=27065987806868645/288230376151711744\). Then
\[
                \mathbb E F/s\ \ge\ H_0\max(0,1-8D).
\]
At exact mean \(1/4\) this bound is sharp for every \(0\le D\le1/8\), in the limit of connected inputs. It is attained exactly whenever the indicated star proportions have integer counts. The three critical budgets at which its mean reaches the strict verifier threshold are
\[
 f_* = 1-\frac{3}{32H_0}=0.00164006734069406\ldots,\qquad
 D_* = f_*/8,\qquad A_*=f_*/4=0.000410016835173516\ldots .
\]
Here \(f_*\) is the fraction of fully polarized pivots in the attaining construction. For the actual compact reduction the all-word total-demand error is \(\tau=18\eta\), or \(8\eta\) for fair individual sites, where \(\eta=2^{-25}\). Since \(2D=A+1/4-\bar q\), a fixed strict margin below \(A_*-\tau\) gives passing probability \(\exp[-\Omega_\eta(s/\sqrt{\log(s+3)})]\). The same conclusion holds directly at a fixed margin below \(D_*\). This uses the measured component sizes and bounded differences as in the earlier maximum-bias result. These thresholds price the mean. At equality a finite law can still have strict passing draws.

**Proof.** Start a star with thirty independent Bernoulli-\(1/4\) coins. Match as many positive hits to negative hits as possible, choosing a uniform maximum matching of the realized hits. Its expected size is \(30H_0\). Each slot has probability \(2H_0\) of being matched by symmetry. To clip a rate to \(\min(q_e,1/4)\), independently delete a hit in its slot with probability \(4(1/4-q_e)_+\). Every matching edge survives except those incident to a deletion. Counting lost matched endpoints therefore gives the displayed plane, even if a pair is charged twice. Increasing the remaining rates to their actual values can only increase the minimum.

For sharpness leave a fraction \(1-f\) of the stars at rate \(1/4\) throughout. In each remaining star set all rates of one bank to zero and of the other to \(1/2\). Thus \(D=f/8\), \(A=f/4\), and the expected loss per row is \((1-f)H_0\). Disjoint pairs of fair named bits realize every prescribed edge correlation. Successive stars may share one exterior endpoint in different rows at each join. An independent fair root per resulting tree and independent prescribed edge products still realize the required marginals and distinct contacts on a connected family.

To characterize equality, first take clipped rates in \(\{0,1/4\}\). If both banks delete a slot, the event that exactly those two slots hit charges a lost pair twice. If just one bank deletes some but not all of its slots, let one deleted and one surviving slot hit in that bank, and exactly one in the other bank. The initial matching can choose the deleted slot, while the surviving slot can still be matched. Both inequalities are strict. This leaves the intact star and a whole deleted bank with its opposite bank intact. For general clipped probabilities independently randomize each coordinate between the two endpoints, preserving the price by separate affinity. Two different tight vertices have Hamming distance at least fifteen, so an interior coordinate gives positive probability to a strict vertex. Finally any increased rate on an intact star strictly increases its expected minimum, by the positive probability that its slot is pivotal. On a zero-bank star the opposite bank may have any rates at least \(1/4\). With fair individual sites \(q_e\le1/2\). At exact total mean \(1/4\) compensation therefore forces every one of these opposite rates to equal \(1/2\).

For a quantitative bound, round rates independently between successive endpoints \(0,1/4,1/2\) for fair sites, or \(0,1/4,1\) in general. The mean price and supporting plane are both preserved. For a uniform pivot the probability of rounding outside the tight cases is at most
\[
 \frac{\mathbb E F/s-H_0(1-8D)}
 {2827113262629833/1441151880758558720}.
\]
The denominator is the smallest positive per-row gap in each of the two finite corner tables. Each bank is determined by its three counts summing to fifteen. Multiplying the fifteen coin polynomials and summing products of their tails checks all \(2\cdot136^2=36{,}992\) pairs exactly. This rounding certifies a scalar bound. The named-site realization requires an additional condition.

## Which polarized stars lift to named bits?

Choose a set \(M\) of pivots. In the exterior graph let \(U\) be the union of all row edges touching \(M\). A set of edges is a *graphic flat* if it contains every edge whose two endpoints are connected by its edges. With fair individual sites, a law with rate \(1/4\) on every unmarked row and full polarization on every marked star exists **if and only if** both of the following tests succeed.

1. The edge set \(U\) is a graphic flat, with row multiplicities retained.
2. All marked rows can have odd signed literal parity at once. The equations include one unknown bit per marked pivot and one per incident exterior name.

Indeed, rates zero and \(1/2\) on a fair pair force opposition and agreement, respectively, almost surely. Orient each marked pivot toward its zero bank. All these ternary equations hold in a common supported assignment. A path of forced edge products fixes the endpoint product along any unmarked chord, which rules out its required rate \(1/4\). Conversely, solve the binary linear system, then independently complement the solution on each connected class of \(U\), including isolated exterior sites. The marked products are unchanged. Every row across classes has independent fair endpoints. This construction works with independent whole-component draws. It also computes the orientations when they were unspecified.

If the signed equations solve but the flat condition fails, the same method assigns rate zero or \(1/2\) to every unmarked chord. Compute the actual bank price including all these chords. Fix the independent class flips one by one, choosing the smaller exact expected loss, and reoptimize the pivots. Each affected row has at most two unfixed roots, so all conditional rates are in quarters. The procedure is polynomial in the explicit input even for large exterior components. Its finite tests include closures that force extra edges. [Signed systems and readout](../experiments/polarizing_a_subset_of_the_named_pivots.py)

On a simple exterior graph a set of pivots with mutually disjoint exterior endpoints automatically passes both tests. Their edges are a matching and every assignment of their orientations is consistent. The greedy algorithm scans the labeled pivots and accepts every disjoint one. Once its fraction exceeds \(f_*\) the clauses alone give a verified strict word. On the unmodified dense family \(n_E\le40\eta s\), so such a disjoint set has fraction at most \(20\eta\). More generally a fully polarized set of fraction \(f\) has at least \(fs-n_E\) independent exterior cycles in its selected rows. At \(f_*\), more than \(99.92\%\) of the selected edges contribute to this cycle-space dimension. The flat test still applies at that density.

## Two selected pivots after both constant reference tests fail

Use 630 pivots indexed by the edges of \(K_{36}\). Each occurs once in a positive and once in a negative copy of that clique. In both copies use two equal exterior signs per edge. Make 315 edges positive by taking seventeen perfect matchings in a one-factorization and half of the eighteenth. The signed degrees are \(+1\) at eighteen sites and \(-1\) at eighteen. Group the pivots into 63 sets of ten, each with five edges of each sign. Within each group add fourteen positive and fourteen negative copies of \(K_5\), placing the five positive edges on a cycle. Each pivot now has its full 15+15 rows. Positive components can take all exterior bits one and negative components all zero. Choosing the pivot by its edge sign gives a perfect word.

Either constant pivot boundary has exact optimum \(63\cdot14\cdot2+144=1{,}908\). Each active \(K_5\) costs two. For the large clique, letting \(w=\sum X_i\), four times its loss is \(630+(w^2-36)/2-\sum_i d_i X_i\) with \(d_i\in\{-1,1\}\) equally represented. The lower bound 576 is attained at \(X_i=d_i\). The old cutoff is \(3\cdot18{,}900/32=1{,}771.875\). The simultaneous active-row correlation boxes from the preceding method also fail at **both** constant references. Each would require negative correlation of magnitude above \(0.03148\) on every edge of a \(K_{36}\). The squared magnetization bounds the attainable uniform margin by \(1/35\). At least \(63\cdot14\cdot4+306=3{,}834\) ternary parity errors are unavoidable on the full input, by taking one opposite pair of cliques at a time and bounding the cut of their pointwise product.

The greedy mark set on the named input has eighteen pivots. Its first one gives expected loss \(1{,}771.9686479\ldots\), and its first two give \(1{,}769.1515276\ldots\). Fixing class flips with the latter certificate yields nine actual failures. After independent gauges and permutations the two complete printers returned 79 failures on 359,100 clauses and 67 on 472,500. The marked pivots are selected after recovery of the received names. Different tie decisions preserve the same mean bound.

The strict improvement persists on growing connected inputs. Join such cells on an even square torus by identifying one exterior site for each horizontal or vertical neighbor, using different positive \(K_5\) components at different joins of a cell. Distinct contacts survive, as do the old lower bounds within each cell and the perfect word. Inside a cell each pivot conflicts with at most 68 others through a big clique and six through its small clique template. The four joins contribute at most sixteen additional neighboring pivots. A maximal disjoint family therefore contains at least a \(1/91\) fraction. This exceeds \(f_*\) for every torus size.

## Random marks on the actual compact SAT reduction

There is a restriction even if the solver may select an arbitrary joint law on all named exterior words after seeing the mark set. For a uniform subset \(M\) of \(m=fP\) pivots with \(f\ge1/625\), except with probability at most \(\exp(-P/300000)\), every such law satisfies
\[
  \frac1{30m}\sum_{e:\,p(e)\in M}(q_e-1/3)^2
          -\frac1s\sum_e(q_e-1/3)^2 < 0.058 .
\]
Here the site marginals may also be biased. The proof uses only the original bound \(n_E\le40\eta s\) and the fact that each named word has total critical fraction within \(\tau=18\eta\) of \(1/4\). [All-word estimates](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

Take two independent samples \(x,x'\) of the proposed law. For row critical indicators \(I,I'\), the expectation of \((I-1/3)(I'-1/3)\) is \((q_e-1/3)^2\). If the contrast is at least \(d\), some fixed ordered pair of named words attains it. To price that pair subtract \(1/9\) from the row statistic and let \(u=1/2+e_0\) be the sum of its two total critical fractions. Write \(j\) for its simultaneous critical fraction. Its row scores \(0,-1/3,1/3\) have variance
\[
 (u-j)/9-(j-u/3)^2
     =13/324-(j-1/9)^2+2je_0/3-e_0^2/9.
\]
Since \(|e_0|\le2\tau\), \(v=13/324+3\tau\) bounds this variance. Averaging within a pivot only lowers the population variance. The centered score is bounded above by \(B=1/2+\tau\). Sampling without replacement has exponential moments at most those for independent draws from this finite population. The one-sided Bernstein bound and the union over at most \(2^{2n_E}\) ordered pairs give
\[
           2^{2n_E}\exp\!\left[-\frac{m d^2}{2(v+Bd/3)}\right].
\]
For \(d=29/500\), substitution of \(\log 2<7/10\) gives the claimed exponent. Hoeffding's finite-population comparison applies to the fixed numerical list after the two words have been specified. [Hoeffding, JASA 58 (1963), Theorem 4](https://doi.org/10.1080/01621459.1963.10500830)

For example let \(1/625\le f\le1/500\), an interval containing \(f_*\). Suppose every unmarked rate is \(1/4\) and each marked pivot has a zero bank. The marked mean is \(1/4+a\) with \(a\ge-\tau/f\). The other banks have combined mean \(1/2+2a\). Jensen's inequality gives marked-minus-unmarked square mean at least \(1/16+a/3+2a^2\). Multiplying by \(1-f\) yields the contrast in the theorem. Even allowing the solver to swap out nine of every thousand marked pivots costs at most \((4/9)(9/1000)\) in that contrast. The remainder still exceeds \(0.058\). Thus a uniformly chosen set of near-critical size has exponentially small probability of admitting this profile, including all subsequent changes at the stated budget. The conclusion about sparse profiles survives arbitrary dependence in the proposed exterior law. The matching price for \(F\) uses the distinct-contact independent-bank hypothesis.

The exact controls cover both signed row equations and the original literal verifier. Selecting the marks has a separate hardness result even under a small constant allowance above the sharp deficit. The general choice of a passing law on all unchanged compact YES inputs remains open. [Complete checker](../experiments/check_sparse_polarization_of_named_pivots.py) · [Packing and stability](packing-polarized-pivots-at-the-ordinary-verifier-cutoff.md)
