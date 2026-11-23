# What does a warm lattice remember about a witness?

A configuration that lowers the public reference energy supplies a verifiable witness. At a fixed positive temperature such a reading is exponentially rare on the two-track lattice, even when a tape machine can decide the input in one step. A second readout, using the majority of the spins on each patch boundary, tolerates an explicitly counted family of the same physical defects. These two observations give separate tests of a physical approach to P versus NP. [Verifier and decoder](../PhysicalPnp/IsingImprovement.lean) · [Equilibrium bound](../PhysicalPnp/VerifierThermalDefects.lean) · [Matched readout experiment](../PhysicalPnp/CenterDefectFamily.lean)

## One reversed spin

Write $N$ for the order of the routed signed-bond graph and $G$ for the compiled energy floor. In each of $N$ storage patches, place centers at row $4r+1$ and column $4c+2$ for $0\le r,c<N$. Each center and its four neighbors form a cross. All $M=N^3$ crosses are disjoint and avoid the column read by the boundary majority. A true center surrounded by four false neighbors breaks four positive unit bonds. Changing the center to false repairs all four, whatever the cable signs and exterior spins. Repairing all $D$ such centers lowers the energy by exactly $4D$. Hence every configuration has energy at least $G+4D$. The starting reference has energy $G+2$. [Geometry and exact repair](../PhysicalPnp/IsingPatchDefects.lean) · [Simultaneous repairs and size in formula or lattice units](../PhysicalPnp/IsingPatchDefectCosts.lean)

## One equilibrium reading

Give each spin configuration $x$ weight $z^{E(x)}$, with $0<z\le1$. Large $z$ makes each unit of extra energy less costly. Fix everything outside one cross. An overwrite of the five bits can touch at most sixteen distinct bonds because every incident bond touches one of its four arms. It has at most 32 preimages. Thus, even conditional on the exterior, the prescribed defect has probability at least $c=z^{16}/32$. Conditioning successively on the earlier crosses being clear gives the following bounds. No independence or assumption about mixing enters this argument. [Finite-energy comparison](../PhysicalPnp/GibbsPatterns.lean) · [Energy thresholds and conditioning](../PhysicalPnp/VerifierThermalDefects.lean)

| Reading | Upper bound |
| --- | --- |
| Energy below the reference | $(1-c)^M$ |
| Energy below $G+4(h+1)$, for any integer $h\ge0$ | $2^h(1-c/2)^M$ |
| Any improvement by time $T$ from equilibrium, for a transition law preserving Gibbs weight | $(T+1)(1-c)^M$ |

For the tolerance row, count pairs consisting of a configuration and a subset of its clear crosses. A configuration with $D$ defects contributes $2^{M-D}$ such subsets. The sum of the bounds for individual subsets is $(2-c)^M$. This yields the displayed inequality even when the locations of defects are strongly correlated. The first bound also holds conditional on *any* positive-probability property of all the boundary bits. For the last row, bound the probability of a first visit by the expected number of visits. Consecutive measurements can be dependent. [Counting pairs and visits](../PhysicalPnp/GibbsDefectCounts.lean) · [Physical specialization](../PhysicalPnp/VerifierThermalDefects.lean)

For an input whose answer is its first bit, let $L$ be the positive input length and set the certificate bound to $L$. On every yes input in the control family, a spin configuration below the reference exists. At $z=1/2$, a chance of at least $2/3$ to encounter one starting from equilibrium requires $T+1\ge(2/3)\exp(L^3/32768)$. The original tape verifier takes one transition. This example makes the choice of energy as the observer's output an essential hypothesis of any claimed complexity lower bound. [One-step bound](../PhysicalPnp/VerifierThermalDefects.lean) · [Ordinary verifier](../PhysicalPnp/FirstSymbolControl.lean)

## Starting from a prepared reference

A fixed local experiment first resamples the five sites of each cross, once each. Throughout these $5M$ updates the two selector boundaries retain their initial votes and no improvement is possible. It then follows *any* fixed list of $T$ single-spin heat-bath updates. At $z=1/2$, either sign has conditional probability at least $1/17$ at each update, even after revealing the preceding outcomes. Looking at the last updates of the five sites gives an upper bound of $(T+1)(1-17^{-5})^M$ for hitting an improvement at any time in the whole run. The theorem permits repeated sites and interleaving in the later list. It includes the very first visit and begins at the public reference. [Transient first-hit result](../PhysicalPnp/VerifierScheduledDefects.lean) · [Last-update argument](../PhysicalPnp/GibbsLastUpdate.lean) · [Physical heat-bath coin](../PhysicalPnp/GibbsHeatCoins.lean)

## Reading the same preparations two ways

Choose a satisfying model and lift it to its canonical physical configuration. Keep all spins fixed except the $M$ centers. Flipping any subset $A$ of centers adds exactly $4|A|$ to its energy and preserves every logical majority. These are $2^M$ distinct configurations. Their summed relative Gibbs weight is $(1+z^4)^M$. At $z=1/2$ the probability of beating the reference on this restricted ensemble is exactly $(16/17)^M$. The probability of recovering the chosen full model by reading the boundaries is exactly one. A witness was used to prepare this experiment. Preparing the right boundary data from an arbitrary public input is the computational question that survives. [Partition, exact probabilities and decoder](../PhysicalPnp/CenterDefectFamily.lean)

Local pattern occurrence and information flow in stochastic spin systems have established literatures. Abadi and coauthors obtained asymptotic occurrence laws in sufficiently mixing Gibbs fields. Lubetzky and Sly analyzed update histories to study mixing in Ising dynamics. The theorems here give finite error bounds for an explicitly compiled verifier and an explicit choice of what the observer reads. [Abadi, Chazottes, Redig and Verbitskiy](https://arxiv.org/abs/math/0310355) · [Lubetzky and Sly](https://arxiv.org/abs/1401.6065)
