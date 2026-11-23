# How much energy must a local preparation cross?

## A barrier on the routed verifier

The verifier has a known starting configuration and a bond whose two endpoint bits distinguish the inactive and accepting sectors. Attach $2k$ fresh copies to **each** of these two bits. Within each resulting block of $2k+1$ bits, list a unit ferromagnetic bond for every ordered pair. Self-pairs cost zero. The source gains $4k$ vertices and $2(2k+1)^2$ listed edges. The existing routing compiler gives a square lattice with two tracks and local unit interactions. Every original configuration lifts with all its copies aligned. The new routing baseline and the factor of two in the physical energies are explicit. A physical improvement exists exactly when the original verifier accepts its raw input. [Network and decision equivalence](../PhysicalPnp/VerifierCliquePadding.lean)

Start in the supplied inactive configuration and consider any path to any strictly lower energy. At its end at least one selector bit has changed. Zero slack in the logical energy forces every bit of the corresponding clique to agree with that bit. One physical spin flip can change at most one decoded source bit, including when all the auxiliary spins are allowed to move. Somewhere along the path, exactly $k$ of the $2k+1$ bits in that clique have reversed. Its contribution at that instant is $2k(k+1)$ logical units. The physical construction charges two units per logical unit, and the starting state was two physical units above the universal floor. Every path therefore visits an energy at least

$$
E_{\rm start}+4k(k+1)-2 \qquad (k\ge 1).
$$

For instance, two five-spin cliques force an excess of at least 22 units. This holds for arbitrarily large padding even when the original machine accepts on its first transition. The existence of a barrier is a statement about *all* local paths from this specified start, stronger than a lower bound on the number of spins that differ at the endpoint. [Hamming projection](../PhysicalPnp/IsingLocalProjection.lean) · [Clique counting](../PhysicalPnp/FerromagneticClique.lean) · [Crossing and one-step control](../PhysicalPnp/VerifierActivationBarrier.lean)

If up to $b$ physical spins change in one update, fix $0\le m\le k$ with $b+2m\le2k+2$. Some visited configuration has between $m$ and $2k+1-m$ reversed clique bits. Its routed energy is at least the physical floor plus $4m(2k+1-m)$. One or two spins per update give the same lower bound by taking $m=k$. Allowing large simultaneous changes weakens the obstruction. [Batched update theorem](../PhysicalPnp/VerifierActivationBarrier.lean)

## Equilibrium and a symbolic way around the padding

On the **logical graph before routing**, fix every original verifier bit. Describe each fresh spin by whether it agrees with its own anchor. Its energy contribution then depends only on these relative copy bits. The conditional partition multiplier is exactly

$$
\left[\sum_{j=0}^{2k} {2k\choose j}\,z^{2j(2k+1-j)}\right]^2 .
$$

It is the same for every original state. Thus at every real positive temperature, *every* real equilibrium expectation of the original logical spins is unchanged. A five-spin block contributes just $1+5z^8+10z^{12}$. At zero temperature, fixing an arbitrary original assignment and minimizing over the physical fiber also gives exactly its logical energy times two plus the known routing baseline. Both simplifications work directly from the public description. The two statements cover different observables and identify where each simplification applies. [Change of variables, expectations and physical fibers](../PhysicalPnp/CliquePaddingEquilibrium.lean) · [Binomial evaluation](../PhysicalPnp/CliquePaddingSum.lean)

## Finite preparation time

For a finite-state Markov process, write $z=e^{-\beta}$ for its fugacity, with $0<z\le1$. Assume every allowed move is local and that transporting weights $z^{E(s)}$ for one step gives incoming weight at most $z^{E(s)}$ at each state. Start from a specified state of energy $E_0$. If every path to a target visits energies at least $E_0+H$, its probability of reaching that target by step $T$ satisfies

$$
\Pr(\text{target visited by }T) \ \le\ (T+1)\,|\{s:E(s)\ge E_0+H\}|\,z^H .
$$

This counts first arrival, so a later exit from the target still counts as success. An explicit random-scan heat bath preserves the Gibbs weights and moves at most one spin. On the routed verifier its conditional probability for a proposed spin flip can be computed from at most four incident unit bonds. Low-temperature metastability and single-spin dynamics have established precedents. [Finite-time probability proof](../PhysicalPnp/GibbsBarrier.lean) · [Single-spin heat bath](../PhysicalPnp/GibbsSingleSpin.lean) · [Routed verifier and local update](../PhysicalPnp/VerifierGibbsBarrier.lean) · [Levin, Luczak and Peres on complete-graph Ising dynamics](https://arxiv.org/abs/0712.0790)

The state count matters when turning height into time. For the routed lattice let $S$ be its number of physical bit configurations and use $z=1/(2S)$. The hit probability is at most $(T+1)/2^{4k(k+1)-2}$ for $k\ge1$. With $k=2$ and $T=1023$, it is at most $1/4096$ on a true input decidable in one machine transition. The cold scale changes with the physical system size. For the logical graph, each added bit has a growing degree, and there are only $4k$ new bits. Once $k\ge4$ covers the original logical vertex count, the fixed fugacity $z=1/2$ suffices for the bound $(T+1)/2^{k^2}$. The separate count of disjoint interior defects gives fixed-temperature bounds for exact energy readings on the bounded-degree verifier, including a specified dynamics starting at its public reference. [Local defects and transient bounds](thermal-defects.md) An unrestricted algorithm can remove this padding from the public description. A class separation would need an obstruction surviving that freedom. [Physical heat-bath control](../PhysicalPnp/VerifierGibbsBarrier.lean) · [Fixed-temperature logical bound](../PhysicalPnp/LogicalCliqueTemperature.lean)
