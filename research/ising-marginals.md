# When all proper spin measurements agree

Five spins give a concrete energy test. Charge four units for every unordered pair pointing the same way. The cheapest split puts two spins on one side and three on the other. It has four agreeing pairs and costs 16. There are normalized probability tables for *every* one-, two-, three-, and four-spin subset which agree on every overlap, give a positive semidefinite covariance matrix on all five spins, and predict cost 15. Consequently those tables cannot come from any joint distribution on five binary spins. [General construction and impossibility theorem](../PhysicalPnp/IsingCovariance.lean)

## Constructing the tables

Label $N=2m+1$ sites, with $m\ge1$. For a measurement on at most $2m$ distinct labels, draw the requested signs without replacement from an urn with $m$ of each sign. A specified pattern with $a$ positive and $b$ negative entries has probability $(m)_a(m)_b/(2m)_{a+b}$, where the subscript denotes a falling factorial. Removing any observation gives precisely the table for the smaller set. This holds for every ordering of the labels and for all overlaps. [Normalization and arbitrary restrictions](../PhysicalPnp/IsingMarginals.lean)

Mix this urn with independent fair signs. Use the urn with probability $(2m-1)/(2m)$. Distinct spins now agree with probability $(2m-1)/(4m)$. In sign coordinates their covariance is $-1/(2m)$ and the diagonal is one. For any real coefficients $c_i$, the quadratic form of the covariance matrix $C$ satisfies

```text
4m · cᵀ C c = ∑ᵢ ∑ⱼ (cᵢ − cⱼ)².
```

Its right-hand side is nonnegative for all $c$. For $c_i=1$ it vanishes. Yet the sum of an odd number of actual signs is an odd integer, so a true assignment cannot have zero total magnetization. Counting the agreeing pairs gives the exact global minimum $4m^2$. The mixed table predicts the integer $4m^2-1$. For five spins the common pair agreement is $3/8$, hence $4\cdot10\cdot3/8=15$. [Covariance identity, `integer_gap` and `no_global_law`](../PhysicalPnp/IsingCovariance.lean)

## What this test decides

The assumptions grant the observer complete exact tables on all proper subsets and every linear variance inequality. Imposing an integer parity condition on the global sum detects the error immediately for this symmetric family. Counting the balanced split gives its actual optimum in closed form. The experiment rules out this particular sufficiency criterion for energy feasibility. It supplies no time lower bound for unrestricted algorithms. Stronger moment hierarchies for the cut polytope, including lower bounds on the complete graph, have been studied directly. The Lean test here certifies nonnegative proper marginals and a full second-moment matrix. [Laurent’s cut-polytope hierarchy bound](https://homepages.cwi.nl/~monique/files/laurent2.pdf)

## Keeping site capacity and bond strength fixed

The logical experiment asks every pair to interact. A physical version replaces each logical spin by a square patch of spins that prefer to agree. Each row has one terminal where a wire can leave. If the patch has a uniform column, every terminal disagreeing with that column needs a broken bond in its own row. If every column changes sign somewhere, there is already a broken bond in every column. Either way, the whole patch can be rounded to one sign while changing at most as many terminals as there were internal defects. This proves the exact energy floor after routing the wires. [Patch rounding](../PhysicalPnp/IsingConsensus.lean) · [Energy comparison](../PhysicalPnp/IsingPatchNetwork.lean)

The rectangle uses at most two spins per site. At most four bonds meet any site, each on a distinct unit lattice segment. The area is at most $45N^4$. These unit interactions preserve the true minimum $4m^2$ and the proposed energy $4m^2-1$. Every query on up to $2m$ physical spins has a consistent table, even if it crosses several patches. The full pair matrix stays positive semidefinite. In the horizon-inspired model, every finite region obeys the record cap once its face area is at least $4A_P\ln 2$. [Geometry and bond incidence](../PhysicalPnp/IsingPatchLayout.lean) · [Energy gap, record count and area bound](../PhysicalPnp/IsingSpatialWitness.lean)

## What an explicit table must store

At order $k$, require every listed probability to be nonnegative, agree under summing out a spin, give unbiased one-spin readings, and pass the full pair-matrix positivity test. For $k\le 2m$ the false energy is feasible. At full physical order the most detailed table itself is a joint law. Its energy is a weighted average of actual assignment energies, and the attained optimum is exactly $4m^2$. Consequently, any rejecting level needs $k\ge 2m+1$. An implementation reserving a distinct address for every assignment of a queried context then needs at least $2^{2m+1}$ addresses, eventually more than every fixed polynomial in the physical area. The exact first rejecting level on the routed lattice lies between $2m+1$ and its physical spin count. [`required_entries`, `exceeds_area_budget` and `exact_at_full`](../PhysicalPnp/IsingLocalHierarchy.lean)

A compact check using one representative of each patch rejects these tables. Every integer-weighted sum of binary signs with odd total coefficient has squared magnitude at least one. The all-ones coefficients give zero for the candidate. In fact, every rejecting integer vector on the logical labels must be constant and touch every label. Checking a supplied vector on the rational pair table costs $6N^2+10N+9$ logical word operations on the implemented counter. Some off-diagonal sign correlation must differ from that of any true law by at least $1/[N(N-1)]$. A different finite experiment tests how far the entire family of these parity checks can reach. [Proof, implementation and error floor](../PhysicalPnp/IsingParityWitness.lean) · [28-spin Fano experiment](ising-fano.md)
