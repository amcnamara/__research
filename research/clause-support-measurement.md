# Can a two-state instrument amplify the existence of a witness?

Imagine a visible switch with settings zero and one and a collection of hidden bits. Setting one always permits a legal hidden configuration. Setting zero permits one exactly when the original SAT input has a witness. This is an ordinary guarded CNF with an explicit known legal setting for every input. A verified single-head tape writer produces the guarded file in polynomial time. [Guarded construction](clause-frontier-semantic.md)

## The ideal reading

Put a one on the diagonal for each possible switch value, and zero for each impossible value. This $2\times2$ matrix is a symmetric idempotent projector. Its normalized trace is $1/2$ on an unsatisfiable source and $1$ on a satisfiable source. A single hidden witness gets the same reading as a million witnesses. Any absolute error strictly below $1/4$ preserves the threshold decision. Exactly at $1/4$, both answers admit the reading $3/4$. [Projector, gap and boundary case](../PhysicalPnp/ClauseFrontierSupportReadout.lean)

Lean proves the following equivalence on the actual guarded binary files. There exists an estimate with that accuracy whose threshold bit a deterministic polynomial-time Turing machine can compute **if and only if P equals NP**. The forward direction composes the threshold reader with the verified writer. The reverse direction uses a SAT decider to test for a completion. Two visible states and a constant signal gap therefore suffice to *specify* the answer. The unresolved operation is computing which visible settings have a hidden completion. The formal theorem charges the threshold decision and makes no assumption that a physical instrument can already prepare the projector. [Native equivalence](../PhysicalPnp/ClauseFrontierSupportReadout.lean)

## The density operator obtained by discarding the hidden bits

Now give every legal visible–hidden pair equal weight, and take the ordinary partial trace over the hidden bits. The resulting visible state counts the multiplicities of the hidden completions. We computed it on one pair of raw families for which the source has either one solution or none. Write $h$ for the number of source data bits.

| Source | Hidden completions at switch zero | Hidden completions at switch one | Probability of observing zero | Ideal normalized support trace |
|---|---:|---:|---:|---:|
| Unsatisfiable | 0 | $2^h$ | 0 | $1/2$ |
| Unique solution | 1 | $2^h$ | $1/(2^h+1)$ | $1$ |

The matrix calculation uses a basis state for each legal pair and shows that the reduced density has trace one. Both calibrated families have polynomial raw length in $h$. The unique-witness pair is an explicitly soluble control. The equivalence for preparing an ideal threshold reader above applies to arbitrary sources. [Exact counts and raw size](../PhysicalPnp/ClauseFrontierSupportOccupancy.lean) · [Partial trace on the joint density](../PhysicalPnp/ClauseFrontierSupportMarginal.lean)

The partial trace has a diagonal entry greater than zero exactly when the ideal projector has a one there. As the unique-witness population tends to zero, the ideal reading stays at one and then drops to one half at zero. No single continuous function of the measured population can achieve strict quarter-gap accuracy on all these files. With a fixed additive error $\varepsilon<1/4$, any size-dependent reader stable with gain $K$ on a pair needs $K\geq(1/2-2\varepsilon)(2^h+1)$. This makes the sensitivity cost explicit before any particular measurement is chosen. [Support, continuity and gain](../PhysicalPnp/ClauseFrontierSupportStability.lean)

## How many visible copies does a measurement need?

Suppose the probability of seeing zero is $p$ on YES and zero on NO. Give the detector $r$ independent copies of the visible state. The maximum possible gap between its two acceptance probabilities is exactly $1-(1-p)^r$. The event “at least one zero” attains it. On the all-ones transcript the detector receives identical basis data in both cases. The proof allows an arbitrary joint quantum measurement on the copies, including effects with off-diagonal entries. [Optimal bias and a measurement attaining it](../PhysicalPnp/ClauseFrontierSupportCopies.lean)

Allowing error $1/3$ on each source gives the exact feasibility condition $(1-p)^r\leq1/2$. For the pair in the table, $2r\geq2^h+1$ is necessary and $2^h$ copies suffice. This eventually exceeds every polynomial in the guarded files' lengths. The bound is for a detector supplied independent visible states. A reader of the clauses can use additional information, as the explicit source control illustrates. Quantum spectrum testing also measures how required copies depend on distance from a property; exact support can change when a single eigenvalue grows from zero to a very small positive number. [Application to the calculated density matrices](../PhysicalPnp/ClauseFrontierSupportExperiment.lean) · [O’Donnell and Wright, *Quantum Spectrum Testing*](https://arxiv.org/abs/1501.05028)

## What if the apparatus can accumulate a phase?

Give the apparatus coherent access to the visible density itself as its Hamiltonian, with unit coupling and $\hbar=1$. It may apply arbitrary common isometries between pulses, use additional workspace, and choose positive or negative durations. For visible zero probabilities $p$ and $q$, the gap in final acceptance probabilities is at most $|p-q|$ times the sum of the absolute pulse durations. The pair above therefore requires total exposure of at least $(2^h+1)/3$ for the same two error thresholds. There is an explicit balanced probe and Ramsey measurement whose YES probability is $\sin^2((p-q)t)$. For the calibrated pair a single pulse lasting $\pi(2^h+1)/2$ gives perfect separation. This model grants the Hamiltonian to the apparatus and charges time at the stated coupling. It isolates a time-resolution cost of a specified interaction. [Arbitrary control schedules and raw time lower bound](../PhysicalPnp/ClauseFrontierSupportPulse.lean) · [Balanced probe and exact phase readout](../PhysicalPnp/ClauseFrontierSupportPulseRamsey.lean)

The distinction matters for the proposed connection to physics. The rank of a two-state reduced density operator has enough capacity to carry the answer. Ordinary marginalization supplies a state whose smallest positive eigenvalue can be exponentially small. An argument for a polynomial SAT algorithm through this construction would need a uniform way to compute or prepare its support from the public description. [Executable comparison](../scripts/CheckProjectionReadouts.lean)
