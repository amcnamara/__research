# Can a single Gibbs spin reveal a distant ground state?

Take a line of binary spins with one observed spin at the left end and $n$ internal spins. Each neighboring disagreement costs one. The right boundary is hidden. In the first case it is free. In the second, the last internal spin has an ordinary mismatch bond to a fixed zero. The free case has a final term of constant zero, so both descriptions have the same $2^{n+1}$ configurations and the same public energy bound $C=n+1$. For $n\ge1$ the observed spin touches exactly one bond in both cases. [Hamiltonian, common size and local coupling](../PhysicalPnp/ReferenceChain.lean)

With the observed spin fixed off, each case has one ground configuration, all zeros. With it fixed on, the free case has one ground configuration, all ones. The pinned case has none. The repository’s exact Gibbs-odds decoder therefore returns one for the free boundary and zero for the pinned boundary at $z=(q-1)/q$ for every integer $q\ge3$. The modulus is $q-1$, so $q=2$ gives the same residue for both counts. [Sector counts and decoding](../PhysicalPnp/ReferenceChain.lean) · [General odds decoder](../PhysicalPnp/ReferenceReadout.lean)

## The local probability

With a free boundary, each fixed value of the observed spin has partition sum $(1+z)^n$, giving occupation probability $1/2$. Pinning the far end produces the symmetric and antisymmetric transfer factors $1+z$ and $1-z$. If $p$ denotes the probability that the observed spin is on with a free boundary and $r$ its probability with the pin, then

$$
p=\frac12,\qquad
r=\frac12-\frac12\left(\frac{1-z}{1+z}\right)^{n+1}.
$$

At $z=(q-1)/q$, put $K=(2q-1)^{n+1}$. The population separation is exactly $1/(2K)$. For $q\ge2$ and $n\ge1$, both probabilities lie between $4/9$ and $1/2$. The difficulty is resolving a small difference between common outcomes. [Transfer calculation and probability band](../PhysicalPnp/ReferenceChain.lean) · [Ising’s original chain](https://doi.org/10.1007/BF02980577)

## Samples and distance

A test observing only the left spin on independent equilibrium preparations requires at least $K(K+1)/9$ samples for error at most one third on each boundary condition. A midpoint test counting the number of ones succeeds with $12K(K+1)$ samples. For four internal spins and $q=3$, the population gap is $1/6250$, and any such test needs at least **1,085,417 samples**. The same lower bound permits a joint projective measurement when the source supplies independent clean qubits carrying the square roots of the two population probabilities as amplitudes. [Sample bounds](../PhysicalPnp/ReferenceChain.lean) · [Classical and coherent readout assumptions](thermal-shot-noise.md)

The location of the probe has a measurable consequence. Cut the chain at an arbitrary observed spin. Summing the $k$ spins between the probe and the free end gives the same factor $(1+z)^k$ in both sectors, so it cancels from the probability. Only the $d$ internal sites between the probe and the hidden boundary affect the separation. At the site adjacent to the hidden boundary the gap is $1/[2(2q-1)]$, independent of the total chain length. The theorem measures the cost of the specified remote observation. Access to the input describing the boundary, a movable probe, or observations of several sites supplies different information. [Interior probe and near-boundary control](../PhysicalPnp/ReferenceChain.lean)
