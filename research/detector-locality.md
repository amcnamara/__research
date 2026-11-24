# How many sensors must a thermal update be able to change?

The explicit detector source encodes a SAT assignment in the choice of sensors. A formula with a unique satisfying assignment has a unique perfect installation within the budget. Our first kinetic calculation tested one particular rule for adding or removing a sensor. The following bound allows an arbitrary sequence of update rules on the installation itself. [Source and one-site experiment](detector-placement.md)

## The physical conditions

Start with the beacon installed, the anchor absent, and one uniformly chosen sign per variable. The resulting $2^n$ installations all miss just the anchor pulse. Use energy equal to the fraction of missed pulses, with $M$ equally probable pulses. Each update is a normalized Markov transition on sensor layouts. It may depend on the entire public formula and on the time step. Fix any finite inverse temperature $\beta\geq0$. Each update must preserve the same restricted Gibbs law, and it may change at most $r$ sensor sites per step. The sites can lie anywhere. The theorem also accepts the corresponding pointwise subinvariance inequality. [Initial law and its Gibbs weights](../PhysicalPnp/DetectorPlacementInitial.lean) · [Hypotheses and schedule theorem](../PhysicalPnp/DetectorPlacementLocality.lean)

Let $z$ be the unique perfect installation. With $t$ such updates, Lean proves

$$
 \Pr[\text{visit }z\text{ by step }t]\;\leq\;
 \frac{t}{2^n}\sum_{j=1}^{r}\binom{2n+2}{j}.
$$

The left side counts visits at **any** time up to $t$, including runs that later leave the target. For a fixed update radius the numerator grows only polynomially in $n$ and $t$. On a growing family of explicit raw files, the public overlap reader still produces the accepted witness in polynomial indexed work. [First-entry inequality](../PhysicalPnp/DetectorPlacementGateway.lean) · [Exact size of the neighborhood](../PhysicalPnp/DetectorPlacementNeighborhood.lean) · [Raw files, witnesses and polynomial horizons](../PhysicalPnp/DetectorPlacementGatewayRaw.lean)

## Why the temperature drops out

1. Write $q=e^{-\beta/M}$. Each starting layout has Gibbs weight $q$ and initial probability $2^{-n}$. Everywhere, the initial law is therefore bounded by the unnormalized Gibbs weights multiplied by $1/(2^n q)$. Any update preserving those weights preserves this domination. [Domination calculation](../PhysicalPnp/DetectorPlacementInitial.lean)
2. To enter $z$ for the first time, the previous state must differ from it on between one and $r$ sites. Every such admissible predecessor misses at least one pulse and has Gibbs weight at most $q$. An invalid layout has weight zero. The $q$ in this upper bound cancels the one in the initial domination factor. Summing over possible predecessors and steps gives the inequality. The proof also works with the actual incoming transition probabilities. [Boundary flow and changing kernels](../PhysicalPnp/DetectorPlacementGateway.lean)
3. A layout at distance $j$ is uniquely specified by which $j$ sites to toggle relative to $z$. This gives the binomial coefficients. For the actual one-site detector operating at a saturated target, only the $n+1$ layouts lacking one of the target’s installed sensors have a positive incoming transition from another state. [Distance counts and actual predecessors](../PhysicalPnp/DetectorPlacementNeighborhood.lean)

## Even a linear number of simultaneous changes can be too few

When $n=5k$, let a single update change up to $k$ of the $10k+2$ sites. The bound becomes at most $2t(9/10)^k$. To obtain it, weight all distances from $z$ by $(1/8)^j$. The sum over the full cube is $(1+1/8)^{10k+2}$. Each term at distance at most $k$ has weight at least $(1/8)^k$. This counts the entire set of possible incoming layouts even when the update rule has already identified the best sites to change. [Weighted count](../PhysicalPnp/DetectorPlacementNeighborhoodLinear.lean) · [Probability bound for update schedules](../PhysicalPnp/DetectorPlacementLocalityLinear.lean)

On the original file sequence with $5(j+1)$ variables, the permitted radius is $j+1$. For any polynomial clock in raw file length and any target success probability above zero, sufficiently long files fall below that probability. The same cutoff works for every common fixed inverse temperature, each admissible transition rule, and every allowed schedule up to the clock. The report for each of those inputs also contains the ordinary reader’s verifier-accepted witness. [Raw linear-radius theorem](../PhysicalPnp/DetectorPlacementGatewayLinearRaw.lean)

A control drops the radius limit and grants a complete independent draw from the exact equilibrium distribution in one update. This transition preserves the Gibbs law and reaches the perfect layout with exactly its equilibrium probability, already at least half at the calibrated temperature. Every finite temperature permits this kernel to change all $2n+2$ sites in a single step. The construction explicitly grants the draw as an operation. [Full refresh, stationary success and exact radius](../PhysicalPnp/DetectorPlacementRefresh.lean)

The protected quantity here is the population that common Gibbs-preserving updates can deliver to a small set of predecessors from a specified initial distribution. A controller with additional memory has a joint state that must also be counted. A separate calculation prices the effect of that memory, including preparation and a conditional physical area bound. A driven process that changes the equilibrium law and an algorithm that computes an assignment from the clauses have different dynamics. Related work on rapidly mixing Markov chains uses flow between sets to analyze sampling time. [Hidden workspace and area](detector-workspace.md) · [Public clause algorithm](clause-failure-forests.md) · [Sinclair and Jerrum on rapid mixing](https://www.sciencedirect.com/science/article/pii/0890540189900679)
