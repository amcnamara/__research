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
