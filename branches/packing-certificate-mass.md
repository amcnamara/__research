# How much positive mass can one perfect packing carry?

The categorical SAT switch for third-marginal measures yields an exact separation for the mass of one atom and an inverse-polynomial stability estimate for near-linearly many atoms. The input includes a verifiable uniform mixture and two perfect packings with one shared triple. Use the graph and notation of OC-SWITCH, with the balanced ternary target $`Y_d`$ and $q=3^d$. [Construction and finite controls](orthogonal-packing-certificates.md)

## CM-JOIN. The two distributions separate on every instance

The orientation argument in OC-SWITCH classifies every positive-weight graph atom as either a proper coloring $g$ of $H$ with $`(g(s),g(t))\ne(0,0)`$, or a single independent transversal $I$ of all edge triangles of $D$. Let $`a_{v,i}`$ be the unnormalized coloring-atom mass on $g(v)=i$, and let $`b_y`$ be the transversal-atom mass with $`y\in I`$. The entire marginal system reads $`a_{v,i}+b_y=1/3`$ for every $v,i,y$. Consequently $`b_y`$ has one common value $`\theta/3`$, where $`\theta`$ is the total weight of transversal atoms, by summing over a triangle. Likewise $`a_{v,i}=(1-\theta)/3`$ everywhere. The feasible graph distributions therefore form the convex join of the two separate sets of uniform measures, one on each disjoint atom type. Either type of mass zero can be omitted. This also proves the exact negative transfer when the coloring component is infeasible. The physical compiler preserves the achievable weights on labeled atoms in the sense of OC-PHYSICAL. [Orientation and scalar regularization](orthogonal-packing-certificates.md#oc-switch-the-negative-sat-branch-inherits-every-denominator-of-a-target)

Every individual physical packing in an exact mixture has mass at most $1/3$, since it contains a triple whose marginal is $1/3$. On positive inputs the three-partition attains this bound. On negatives the seed law forces every atom to have mass at most $1/q$, and the supplied equiprobable mixture attains it. Thus deciding whether **one** packing can carry mass at least $1/4$ is NP-complete even on these promised feasible inputs. For membership, guess an atom and subtract $1/4$ of its incidence vector from the target. Membership of the rescaled residual in the packing hull has a certificate of at most $N+1$ packings with polynomial-bit rational weights, by Carathéodory and basic rational linear algebra. The minimum Shannon entropy and the minimum Rényi entropy of any positive order, including min-entropy, are $`\log 3`$ and $`\log q`$ on the respective branches. A distribution with maximum atom mass $1/b$ has all these entropies at least $`\log b`$, with equality attained by the uniform distribution on $b$ atoms.

## CM-STABLE. Marginal accuracy needed for sublinear support

Consider a negative input and a mixture of at most $`h\le q/2`$ **perfect** packings, with every physical marginal within $`\delta`$ of $1/3$. Project to independent sets of the compiled graph $J$. Include all original ternary register triangles along with the edge-completion triangles in the chosen triangle family of $D$. These triangles use existing edges and meet the edge-completion family at shared vertices. In every $`3\times3`$ product of a vertical triangle and a specified triangle of $D$, the selected size is at most three and has expectation at least $`3-9\delta`$. Every atom of weight greater than $`9\delta`$ saturates **every** such array. The remaining light atoms have total mass $`L\le9h\delta`$. The global row/column classification therefore applies exactly to all heavy atoms. Heavy coloring atoms avoid the sheet $(s,0)$ on negatives.

Let $`\beta`$ be the mass of heavy transversal atoms, and $`b_y`$ their mass containing $y$. At $((s,0),y)$ only light atoms and heavy transversal atoms can contribute, giving

```math
        1/3-\delta-L\le b_y\le 1/3+\delta,
        \qquad \beta\ge 1-3(\delta+L).
```

The second inequality follows by summing $`b_y`$ over one original ternary register. Its three values are saturated by each heavy transversal, by the added register triangles. Consequently every heavy transversal specifies legal values of all trits, including the selectors witnessing every addition, and thus a valid seed.

Set $`e=(1+9h)\delta`$. If $`e<1/6`$, then $`\beta>1/2`$. After normalizing the heavy transversal atoms, every nontrivial Fourier coefficient of their seed distribution has magnitude at most $`3e/\beta<6e`$. This follows by summing the three errors $`b_y-1/3`$ with cube-root phases on its corresponding projective register. The law has at most $h$ seeds. Cauchy–Schwarz and character Parseval bound its collision probability by

```math
           \frac1h\ \le\ \sum_z p_z^2\ \le\ \frac1q+(6e)^2.
```

Since $`h\le q/2`$, the physical error satisfies $`\delta\ge [6\sqrt{2h}(1+9h)]^{-1}`$. The case $`e\ge1/6`$ already satisfies this bound. Thus the three-versus-nearly-linear support separation survives polynomial precision for arbitrary real atom weights.

For a mixture permitting **incomplete** packings, every incomplete atom weighs at most $`3\delta`$ by any row it misses. If $`3h\delta\le1/2`$, remove these atoms and normalize. The resulting perfect mixture has marginal error at most $`2(1+3h)\delta`$. Substitution gives $`\delta\ge [12\sqrt{2h}(1+3h)(1+9h)]^{-1}`$, which also holds when $`3h\delta>1/2`$. This estimate concerns the accuracy required for a negative **small-support** mixture. The supplied large exact mixture continues to realize all marginals.
