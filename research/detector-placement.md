# Can one sensor be spared?

Consider a source with two settings. In the reference setting every light stays dark. In the excited setting a fair binary address selects a listed pattern of lights. The detector designer knows the whole list and chooses which sites to instrument. For the sources below, deciding whether one sensor can be spared is equivalent to deciding SAT on the original binary input. Every pulse can be prepared directly from that input. [Source and fair addressing](../PhysicalPnp/DetectorPlacementSource.lean) · [Physical decision and native equivalence](../PhysicalPnp/DetectorPlacementPhysical.lean)

For a file of $L$ bits the implemented source reads at most $\lfloor\log_2(2L+1)\rfloor+1$ fair bits and uses at most $180(L+1)^3$ indexed operations per emitted pulse. It parses the original file, follows the binary address and lists the illuminated sites. Repeated spellings or literals within a clause give one lit site. Repeated clauses occupy distinct address slots and retain their probability. [Metered preparation from raw bits](../PhysicalPnp/DetectorPlacementPreparationRaw.lean)

## What a fixed detector can know

Suppose $S$ is the installed set and there are $M$ equally likely pulses. Let $u$ count the pulses that light none of $S$, counting repeated entries separately. The best possible increase in acceptance probability between excitation and reference is exactly $1-u/M$. A detector attains it by accepting whenever any installed site lights. On a missed pulse the local state is the all-dark reference state. The proof takes the partial trace of the full source density over the uninstalled sites and optimizes over all joint two-outcome quantum measurements on the remaining sites. [Reduced density matrix](../PhysicalPnp/DetectorPlacementMeasurementState.lean) · [Optimal measurement](../PhysicalPnp/DetectorPlacementMeasurement.lean)

Allowing a classical reader to pick its next site after seeing the previous bit gives the same optimum at a fixed worst-case read budget. Follow the reader’s path when all replies are zero and collect the distinct sites it visits. Every pulse that misses those sites follows that entire path and gives the same answer. Reading the collected sites in a fixed order and taking their OR catches every pulse that could have caused a different reply. [Adaptive tree and fixed schedule](../PhysicalPnp/DetectorPlacementAdaptive.lean)

## How a formula controls the installation

There are two signed sites per variable and two more sites called the anchor and the beacon. For a formula on $n$ variables the source emits the following pulses.

| Pulse | Sites that light | What perfect detection requires |
|---|---|---|
| Anchor | The anchor alone | Install the anchor. |
| Variable | Both signed sites of that variable | Install at least one of the two sites. |
| Clause | Its signed literal sites and the beacon | Detect a true literal, or install the beacon. |
| Padding | The anchor and beacon | Gives a power-of-two slot count for fair binary addressing. |

With $n+1$ sensors, detecting the anchor and all variable pulses uses the entire budget. The designer must choose exactly one sign per variable. This gives an assignment, and a clause pulse is detected precisely when that assignment satisfies the clause. The number of perfect layouts within the budget equals the number of satisfying assignments. Lean also reconstructs a witness accepted under the original file’s numeric spelling. With $n+2$ sensors, an arbitrary choice of one sign per variable together with the anchor and beacon always works. Every emitted pattern lights a site, including the pulse for an empty clause. [Construction and minimum sensor count](../PhysicalPnp/DetectorPlacement.lean) · [Witness reconstruction](../PhysicalPnp/DetectorPlacementPhysical.lean) · [Counting all perfect layouts](../PhysicalPnp/DetectorPlacementAccuracy.lean)

## How accurate the optimum must be

| Original formula | Minimum sensors for certainty | Best one-copy acceptance gap with $n+1$ sensors |
|---|---:|---:|
| Satisfiable | $n+1$ | $1$ |
| Unsatisfiable | $n+2$ | $1-1/M$ |

The lower entry is exact on every negative file. Install the beacon and one signed site per variable, leaving the anchor uninstrumented. This loses just the singleton anchor pulse. An unsatisfiable formula forces every other layout within the budget to miss at least one pulse as well. For a binary file of length $L$ the source has at most $2L+2$ sites and $M\leq4L+2$ slots. An error strictly below $1/(2M)$ therefore distinguishes the two optimized responses. A deterministic polynomial-time machine that can correctly threshold a uniformly accurate estimate on these source files exists if and only if P equals NP. The theorem charges the threshold bit, and the accuracy hypothesis refers to the optimum over installations. [Sharp gap](../PhysicalPnp/DetectorPlacementAccuracy.lean) · [Native accuracy theorem](../PhysicalPnp/DetectorPlacementThreshold.lean)

For example, the two files encoding “$x$ and $x$” and “$x$ and not $x$” each occupy eleven bits. Both sources use eight slots. Two sensors suffice for the first file. For the second, the best two-sensor measurement catches seven pulses out of eight and a third sensor gives certainty. An exhaustive check compared 16,412 site subsets across 260 formulas with independent truth tables, including repeated clauses, empty clauses and formulas with no variables. [Executable experiment](../scripts/CheckDetectorPlacement.lean)

## Can a physical relaxation find the layout?

A fractional design assigns half a sensor to each signed site and one sensor to the anchor. The four clauses that forbid the four settings of two variables give a direct test. Their fractional coverage inequalities all pass at a budget of three sensors. A real three-site detector achieves at most $7/8$. Randomizing over budgeted layouts before the pulse arrives, even with a different quantum measurement for each layout, obeys the same bound. The fractional site weights are themselves attainable averages. What fails is inferring certainty on a pulse from its *mean number* of installed, lit sites. [Fractional allocation and measured optimum](../PhysicalPnp/DetectorPlacementFractional.lean)

There is also an entropy cost to searching by cooling. Give each legal installation an energy equal to the **fraction of pulses it misses**, and put a Gibbs distribution over all installations of at most $n+1$ sites. A layout that takes the beacon and one sign per variable misses only the anchor pulse. Every choice of signs gives a different layout, so at least $2^n$ states sit at energy $1/M$, even if just one state has energy zero. With inverse temperature $\beta$ and Boltzmann’s constant absorbed into the units, the probability of that unique perfect layout is at most $1/(1+2^n e^{-\beta/M})$.

Putting at least half the equilibrium probability on that unique layout consequently requires $\beta\geq M n\ln 2$. A bound that counts every installation shows $\beta\geq M(2n+2)\ln 2$ suffices. For any satisfiable $L$-bit file the explicit sufficient bound is $(4L+2)(2L+2)\ln 2$. These are equilibrium populations. The time required for physical dynamics to reach them remains an independent, unresolved part of this approach. The calculation applies in particular to the growing unique-witness files in the public-overlap experiment. [Temperature bounds and explicit source family](../PhysicalPnp/DetectorPlacementCooling.lean) · [Unique-witness experiment](clause-failure-forests.md) · [Kirkpatrick, Gelatt and Vecchi on annealing](https://research.ibm.com/publications/optimization-by-simulated-annealing)

This construction locates a computational obstacle in choosing the instrument when state preparation is explicit and the required precision is inverse polynomial. It leaves open whether a polynomial-time algorithm can find the optimum on every input. The combinatorial problem is a hitting set. Karp established the complexity of hitting set, and sensor placement has also been formulated as a covering problem in fault diagnosis. Helstrom studied optimal binary quantum detection. The Lean comparison here puts all three pieces on the same input and fixes the exact cost of saving one site. [Karp’s reductions](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) · [Sensor placement for fault isolation](https://www.iri.upc.edu/files/scidoc/1345-Sensor-placement-for-fault-detection-and-isolation-based-on-structural-models.pdf) · [Helstrom on quantum detection](https://www.sciencedirect.com/science/article/pii/S0019995867903026)
