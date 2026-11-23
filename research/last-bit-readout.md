# A 101-step decision and a $10^{23}$-update measurement

Take two 100-bit words. Both start with 99 zeros. The last bit is zero in one word and one in the other. A two-state tape machine reports the last bit in **101 transitions**, and the verifier uses the empty certificate. Compile each word using that deadline and the original two-track construction. Start the resulting spin system in its public reference configuration. At defect weight $z=1/2$, independently choose a uniformly random spin at every update and resample its sign from the conditional heat-bath distribution. Report one bit at time zero and after every update, indicating whether the current energy is below the reference. A common reader that sees this whole bit sequence needs **at least $10^{23}$ updates** to decide which word was encoded with error at most one third on each. The reader can use its own randomness and unlimited computation. This is a lower bound proved in Lean. [100-bit theorem and observable](../PhysicalPnp/LastSymbolReadout.lean) · [Tape machine](../PhysicalPnp/LastSymbolMachine.lean)

## Why the apparatus grows

The machine moves right and remembers the most recent bit. The delimiter tells it when to return that bit. In the native tape model a correct last-bit decider needs at least $L+1$ transitions on *each* word of length $L$. If it halted earlier, extending that word by a bit that reverses its answer would produce the same observed computation up to that halt. The compiler here uses zero witness bits, this exact deadline, and the ordinary verifier layout. Opposite inputs of equal length have the same layout order $N$. For this verifier, $N\ge80(2L+4)(4L+7)\ge640L^2$. The yes formula has a single satisfying assignment. The no formula has none. [Optimal input access time](../PhysicalPnp/LastSymbolMachine.lean) · [Generated formulas and matching geometry](../PhysicalPnp/LastSymbolControl.lean)

## Before and after the selectors can move

Let $S$ be the number of physical spins. In the first $5\lfloor S/160\rfloor$ updates, an improvement requires changing at least $2N+1$ boundary votes on a selector patch. Very few randomly chosen sites belong to either selector boundary. Weighting a state by two to the power of its number of changed selector votes bounds the probability of an early first hit by $2^{-N}$. [Boundary selection probabilities](../PhysicalPnp/BoundaryScan.lean)

At later times, look back across five windows, each containing $\lfloor S/160\rfloor$ independent site choices. Each specified spin has probability at least $1/321$ of a visit in its window. Given its neighbors, either sign has probability at least $1/17$ when updated. For each five-site cross, use its last updates to allow the center-opposite-neighbors defect that rules out an improvement. The probabilities that distinct crosses have been visited require careful accounting because a single draw selects just one site. Lean proves the necessary negative-dependence inequality for disjoint sets of sites and then sums over the possible observation times. This reasoning begins from the public reference and requires no equilibration time. Negative dependence for independent site draws has a classical balls-and-bins precedent. [Schedule averaging](../PhysicalPnp/RandomScanLaws.lean) · [Coverage proof](../PhysicalPnp/ScanOccupancy.lean) · [Local defects](../PhysicalPnp/GibbsRandomDefects.lean) · [Constants](../PhysicalPnp/UniformCouponScale.lean) · [Dubhashi and Ranjan](https://www.brics.dk/RS/96/25/BRICS-RS-96-25.pdf)

For any formula, the probability $h_T$ of at least one improving configuration by update $T$ satisfies

$$
h_T\le 2^{-N}+T\left(1-\frac{1}{5457^5}\right)^{N^3}.
$$

Every polynomial in the raw last-bit word length gives a first-hit probability tending to zero along the yes family. [All times and polynomial limits](../PhysicalPnp/UniformVerifierSearch.lean) · [Last-bit specialization](../PhysicalPnp/LastSymbolReadout.lean)

## Does the whole running record help?

On the no input the reader always sees zeros. On the yes input it sees that same record with probability $1-h_T$. A reader that announces yes with probability $a$ on all zeros can achieve yes probability at most $a+(1-a)h_T$. It attains this by announcing yes whenever it sees a one. Optimizing $a$ gives the exact minimum achievable worst-case error $(1-h_T)/(2-h_T)$, including correlations and the timing of all reports. Error at most one third therefore requires $h_T\ge1/2$. Combining this with the spin dynamics gives

$$
T \ge \frac{7}{16}\exp\!\left(\frac{(640 L^2)^3}{5457^5}\right).
$$

The proof checks the numerical lower bound for $L=100$ directly. The ordinary algorithm has access to the input. The experiment's reader has access to the shared one-bit output over time. The bound identifies what this distinction costs on a decision problem already in P. [Optimal test on correlated traces](../PhysicalPnp/ImprovementTrace.lean) · [Finite numerical bound and failure under every polynomial budget](../PhysicalPnp/LastSymbolReadout.lean)

## Reading a probability instead of waiting for a hit

Keep the same two 100-bit inputs and the same equilibrium physics at $z=1/2$. This time suppose an instrument returns the normalized probability $p$ of a strict energy improvement. The no input has $p=0$. The yes probability is positive and obeys $p\le\exp(-N^3/2^{21})$. Consider two ways to report this scalar.

| Meter specification | Verified resource on the 100-bit pair |
| --- | --- |
| Signed integer ticks of size $2^{-b}$. Any reading with absolute error at most one tick is admissible. The reader must decide correctly with probability at least $2/3$ on every admitted tick for either input. | At least $10^{14}$ fractional binary places are necessary. |
| An exact zero code, or one dyadic value $v$ satisfying $v\le p\le2v$, encoded from the exact probability. | One 338-bit word suffices. A shared decoder recovers the approximate magnitude and distinguishes zero on both inputs. |

For the fixed-point instrument let $\delta=2^{-b}$. The exact condition for robust discrimination is $2\delta<p$. If $p\le2\delta$, the *same integer tick*, one, is allowed on both inputs. If $p>2\delta$, comparing the reported value with $\delta$ decides the pair. Combining this with the upper bound on $p$ gives $N^3/2^{21}<(b-1)\log 2$. The lower bound follows by substituting the proven size of the 100-bit apparatus. [Exact criterion and numerical bit bound](../PhysicalPnp/LastSymbolPrecision.lean)

For the relative instrument, a yes probability is at least $2^{-S}$, where $S$ is the number of spins, since a ground state belongs to the event. A code for zero and the $S+1$ powers $1,1/2,\ldots,2^{-S}$ cover the possible probabilities within a factor of two. The compiler's resource bound gives $S+2\le2^{338}$ for either word, and the Lean implementation packs the reported scale into a 338-bit vector. The encoder consumes the exact rational probability. Generating a valid code from an unknown raw input still requires telling zero from every positive value. That requirement is where the P versus NP question enters this particular meter. [Relative code and its raw decision consequence](../PhysicalPnp/RelativeProbabilityCode.lean) · [Shared 338-bit decoder and both numerical comparisons](../PhysicalPnp/LastSymbolPrecision.lean)

For a meter that must cover *every rational probability* in the promised interval as well as zero, Lean also proves the optimal alphabet size is $S+1$ when $S>0$. The levels from $2^{-1}$ through $2^{-S}$ cover the entire positive interval, since the $1/2$ level also approximates one. Conversely, $S$ appropriately separated positive targets and zero need different reports. This optimality concerns the full interval promise. The two specified input words form a smaller set. [Interval coverage and matching lower bound](../PhysicalPnp/RelativeProbabilityCode.lean)
