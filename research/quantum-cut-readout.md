# Which pairwise distinctions can one quantum measurement make?

Assign five different quantum preparations to the five vertices of the odd spindle. A laboratory run prepares one of them and applies a test. For a binary test define its bias on an edge as the absolute difference between its acceptance probabilities on the two endpoint preparations. We ask what happens if the signed spin energy is estimated from these experimentally accessible biases. The classical starting spin state has energy four and is already optimal. [Five-spin signed model](../PhysicalPnp/SignedCutSpindleIsing.lean)

## One flag and one qubit

There are four basis states, specified by a flag bit and a qubit. A hub preparation fixes the flag and sets the qubit to the maximally mixed state. A rim preparation chooses its flag fairly. On flag zero it gives the qubit a unit vector $q$ in the real Bloch plane. On flag one it gives the opposite vector. The three rim directions, in the order used in the proof, are $(1,0)$, $(-1,0)$ and $(7/25,24/25)$. The first coordinate refers to the $Z$ axis and the second to $X$. [Coordinates and allowed probabilities](../PhysicalPnp/FlaggedQubit.lean)

A binary complex measurement is a four-by-four effect $E$ satisfying $0\preceq E\preceq I$. Its acceptance probability on density matrix $\rho$ is $\mathrm{Re}\,\mathrm{tr}(E\rho)$. On these preparations it depends on an affine function of the two Bloch coordinates in each flag block. Every allowed pair of such affine functions can be realized by a complex measurement. Lean verifies the Born probabilities and positivity and unit trace of the preparations. Thus the upper bounds allow a joint measurement of the complete four-level system. The variational characterization of quantum distinguishability supplies the usual operational interpretation of the optimized biases. [Complex effects and Born trace](../PhysicalPnp/FlaggedQubitComplex.lean) · [Watrous, *The Theory of Quantum Information*, chapters 2 and 3](https://johnwatrous.com/wp-content/uploads/TQI.pdf)

| Pair being distinguished | Greatest possible difference in outcome probability |
| --- | --- |
| Any of the six hub–rim pairs | $1/2$ |
| The two hubs | $1$ |
| Consecutive rim pairs in order | $1,\ 4/5,\ 3/5$ |

Reading the flag attains the hub–hub and all hub–rim values. To attain a rim-pair value, measure the qubit along the chord between its two directions, with the sign conditioned on the flag. Chord length divided by two is the maximum bias. Using the best test for each edge gives signed score $6(1/2)-(1+1+4/5+3/5)=-2/5$. All ten entries have individually attainable upper bounds. [Optimal tests, upper bounds and signed sum](../PhysicalPnp/SignedCutQubitSpindle.lean)

## A common observation obeys the cut inequality

For a single common binary test the five probabilities are a scalar field in $[0,1]$. Every threshold cut is stable, so its signed score is nonnegative. With a single common finite-outcome measurement, the total variation distance between its two outcome distributions is half the sum of the absolute probability differences over outcomes. Each outcome supplies another scalar field. The same nonnegativity follows by addition. For a binary measurement, at least one of the four demand pairs loses at least $1/10$ of its individually attainable bias. Combining independently optimized numbers into a single measurement table can therefore falsely label a true ground state as improvable. [Common binary and finite-outcome bounds](../PhysicalPnp/SignedCutQubitSpindle.lean)

This is an example of measurement incompatibility on a five-preparation test family. Distinguishability norms of fixed measurements and their convex geometry are established subjects. The calculation here tests a particular inference from pairwise distinguishability to a global spin improvement. A computational separation would require a constraint valid for every deterministic algorithm on the ordinary input. [Aubrun and Lancien, *Zonoids and sparsification of quantum measurements*](https://arxiv.org/abs/1309.6003) · [Word-level improvement decision](signed-improvement.md)

## How close can one measurement come to the whole table?

For one preparation and any finite number of outcomes, the smallest possible worst-pair error in the table is

$$
\delta=\frac{84-24\sqrt6}{125}\approx0.201698.
$$

Two rim pairs give the lower bound. Their optimal measurement directions are orthogonal. Write $r_1$ and $r_2$ for the observed total variations on these pairs divided by their individual optima $4/5$ and $3/5$. Every common measurement obeys $r_1^2+r_2^2\le1$. Requiring both errors to be at most $e$ forces $r_1\ge1-5e/4$ and $r_2\ge1-5e/3$. The first contact with the unit disk gives $e=\delta$. The proof allows every normalized finite family of outcomes. [Normalized outcome distributions, disk and lower bound](../PhysicalPnp/SignedCutQubitCommon.lean)

Four outcomes suffice to attain the bound. Read the flag and measure the qubit in a fixed basis with direction cosines $1-5\delta/4$ and $1-5\delta/3$ along those two chords. Across all ten comparisons, the six spokes and the hub pair achieve their individual optima. Two rim-pair errors equal $\delta$ and the last equals $2\delta-2/5\approx0.003396$. Lean transfers the complete outcome distributions to and from normalized complex positive operators on the four-dimensional system. This closes the optimization over one-copy measurements with any finite number of outcomes. [Attaining basis](../PhysicalPnp/SignedCutQubitBasis.lean) · [Complex POVM correspondence](../PhysicalPnp/FlaggedQubitPOVM.lean)

The detector's output alphabet has its own resource curve. With two outcomes the exact minimax error is $1/2$. The hub–hub and antipodal-rim total variations sum to at most one, and a half-and-half mixture of a flag test and a signed $Z$ test attains error $1/2$ on all ten bonds. Every complex measurement with at most three outcomes loses at least $3/10$ on the hub pair or one of two specified rim pairs. Four is consequently the smallest possible alphabet for the unrestricted minimax value $\delta$. The exact three-outcome optimum remains open here. [Binary optimum, three-outcome tradeoff and four-outcome minimum](../PhysicalPnp/FlaggedQubitOutcomeCount.lean)

## Can the false signal occur with local unit bonds?

Route the five-spin control through the same two-track square-patch construction used for verifiers. Each physical spin copies one source preparation label. The cut identity transfers all symmetric zero-diagonal pair scores linearly, including these quantum distances. For two distinct labels $i,j$, their pair indicator is half the sum of the singleton cut indicators at $i$ and $j$ minus half the cut indicator for the set $\{i,j\}$. These indicators span every symmetric table with zero diagonal. Since routing doubles each Boolean cut weight, it doubles the entire signed table score. [Cut-span and routing theorem](../PhysicalPnp/SignedCutPairRouting.lean)

The control has 3,265,425 physical spins and 3,516,600 unit bonds. Its starting state is stable under every simultaneous spin flip, yet the sum of the individually optimal bond readings is $-4/5$. All ten logical pairs appear on real nearest-neighbor bonds. The same sharp common-measurement tolerance $\delta$ therefore applies to the physical bonds. The rectangle uses at most two spins and four incident unit bonds per site. [Routed counts, stability and preparations](../PhysicalPnp/SignedCutQubitLattice.lean) · [Local-bond complex POVM theorem](../PhysicalPnp/SignedCutQubitLatticePOVM.lean)

There is also an ordinary-input test. Add the five control spins and their ten logical bonds to a verifier's source records, then route the entire list together. The order of the layout increases from $N$ to $N+25$ and the area stays polynomial in the original word length. The starting state admits a genuine improving cut exactly when that word has an accepting witness. Give every spin from the original verifier the same quantum preparation and use the five specified preparations on the control. The sum of the individually optimal bond biases is now **exactly $-4/5$ on every input**. In particular, every member of a one-transition rejecting family produces that reading while all Boolean cuts have nonnegative weight. Only the readout uses this deliberately uninformative choice of preparations. The encoded verifier decision retains its full complexity. [Padded verifier, polynomial area and constant false signal](../PhysicalPnp/SignedCutQubitPadding.lean)

## What changes with independent copies

Use the same four-outcome detector on each copy. Read the flag and measure the qubit along $Z$, correcting the reported bit for the flag. The two hubs have opposite fixed flags. The first two rim preparations give opposite deterministic corrected bits, and the third has probabilities $16/25$ and $9/25$. On these particular distributions the common probability mass of the full $t$-copy records is exactly the $t$-th power of the one-copy overlap. A pair's total variation is therefore $1-a^t$. The overlaps $a$ are $1/2$ on each spoke, zero on the hub pair and first rim pair, and $9/25$ and $16/25$ on the other rim pairs. [Product-record laws and exact distances](../PhysicalPnp/SignedCutQubitCopies.lean)

Consequently the loss relative to any individually optimized $t$-copy test is at most $(16/25)^t$ on every pair, because a probability difference is at most one. With four independent copies that bound is below $0.168$, already smaller than the optimal one-copy loss $\delta$. More generally $2b$ copies suffice for loss at most $2^{-b}$. The comparison changes the preparation resource and uses the full outcome record of the same detector. It gives a direct check on extrapolating the single-copy uncertainty bound to a search-time lower bound. [Uniform bound, record events and copy budget](../PhysicalPnp/SignedCutQubitCopies.lean)

## What a full table would give us on a verifier

Suppose a device returns the entire distribution of one common finite-outcome measurement at each site of the compiled verifier. Score each bond by the total variation between its endpoint distributions, with the known sign relative to the starting orientation. This is half the sum of the scalar scores for the individual outcomes. A negative total gives an outcome with negative score, and thresholding its probabilities yields an accepting word. The finite rational decoder searches the supplied outcome table. Conversely, a witness gives a deterministic two-outcome table with exactly the score of its binary improving cut. [Outcome reduction and verifier decoder](../PhysicalPnp/SignedCutOutcomes.lean)

If each site's measured distribution differs from its ideal distribution by at most $\varepsilon$ in total variation, the signed sum changes by at most $2M\varepsilon$ for $M$ bonds. This error budget is independent of the number of outcomes. Acquiring a spatially resolved table with that accuracy and a genuinely negative margin remains a preparation and readout problem. A deterministic algorithm can instead work on the original word. [Stability and noisy witness extraction](../PhysicalPnp/SignedCutOutcomes.lean) · [Decision on the ordinary input](signed-improvement.md)
