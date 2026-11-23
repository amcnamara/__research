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
