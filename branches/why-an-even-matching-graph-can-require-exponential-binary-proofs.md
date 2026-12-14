# Why an even matching graph can require exponential binary proofs

**Result.** For every sufficiently large $h$ there is a connected simple balanced bipartite graph $G$ on $`N=4h-2`$ vertices, of minimum degree at least three and maximum degree at most five, with no perfect matching. For the perfect matching axioms of [Austrin and Risse, TheoretiCS, page 13](https://theoretics.episciences.org/9848/pdf#page=13), every ordinary polynomial calculus refutation over $`\mathbb F_2`$ has degree $`\Omega(N)`$ and size $`\exp(\Omega(N))`$. The same graphs work for all fields of characteristic two. This gives an affirmative answer to the existence question in [Section 6.3, page 38](https://theoretics.episciences.org/9848/pdf#page=38). I make no priority claim.

The construction duplicates an ordinary functional pigeonhole graph. Connect the two copies only at corresponding holes. A vertical edge represents the vacancy of a hole, so no requirement to occupy every hole is introduced on the source side. Even the complete list of vertex parities is consistent. One additional edge gives a perfect matching.

## Which proof and which formula

I checked perfect matching principles, functional and onto pigeonholes, subset cardinality, polynomial calculus over characteristic two, and the graph expansion literature. The closest source is [Mikša and Nordström, JACM 71, article 37, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38). I grant that theorem, the degree and size comparison in the same article, and the source conventions used in [the earlier signed pin](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md) and [local field communication](mixed-field-local-communication-on-functional-pigeonholes.md). The [later spectral expander theorem, version two, Theorem 1.1](https://arxiv.org/pdf/2506.07700v2#page=3) uses odd order and the polynomial calculus comparison excludes characteristic two. I found no matching transfer for this even-order question in those comparisons.

Use [Austrin and Risse, Section 2.1](https://theoretics.episciences.org/9848/pdf#page=10). A line is an input, a linear combination of earlier lines, or an earlier line multiplied by a variable. A refutation derives one. Degree is the maximum total degree. Size counts monomials on all lines with repetitions. Count separate bar variables and include their Boolean axioms and the complement equations. For edge bits $`z_1,\ldots,z_b`$ at a vertex, the characteristic-two axiom is the following violation polynomial, set to zero.

```math
Q_b(z)=1-\sum_{i=1}^b z_i\prod_{j\ne i}\bar z_j.
```

This is the exact indicator convention on page 13, following the example in equation (5) up to overall sign. Merely reducing their real equation (3) modulo two would accept a vertex of load three. The affine restrictions in [their Lemma 2.2](https://theoretics.episciences.org/9848/pdf#page=12) allow a constant or one literal as the image of a variable. Our vertical edges have several terms, so the proof below charges those multiplications directly.

## Source and graph

Take a simple bipartite graph $`B=(U,V,E)`$ with $h$ pigeons and $`h-1`$ holes. Assume both degrees are at most four. Let $`x_e`$ be a bit on each edge. At a pigeon use the empty-row polynomial and at either endpoint use the pair exclusions,

```math
P_u=\prod_{e\ni u}(1-x_e),\qquad
x_e x_f\quad(e\ne f,\ e\cap f\ne\varnothing).
```

Together with the Boolean equations these are precisely the graph functional pigeonhole axioms. A possible reversal in the clause translation is removed by complementing each variable. There is no equation requiring a hole to be occupied. For every set of $t$ pigeons with $`1\le t\le s`$ require at least $`t/2`$ unique neighbors, meaning holes with just one neighbor in the set. Theorem 5.8 gives source refutation degree strictly greater than $`s/16`$ over any field. We will have $`s=\Omega(h)`$.

Use two disjoint copies of $B$. For each hole add a single edge between its two copies. These are the only new edges. Reverse the bipartition in the second copy. Each shore now has $`2h-1`$ vertices. A perfect matching is impossible because the $h$ pigeons in just the first copy still have only $`h-1`$ neighbors. This is also an immediate ordinary decision test.

## The substitution pays for every axiom

Send both copies of edge $e$ to the **same** $`x_e`$. At a hole with ordinary incident bits $`x_1,\ldots,x_b`$ send its vertical edge to

```math
v=1-\sum_{i=1}^b x_i.
```

Send the bar of each target variable to one minus its image. Complement equations vanish identically. The two Boolean equations for an ordinary edge become its source Boolean equation. For a vertical or its bar use

```math
v^2-v=\sum_i (x_i^2-x_i)+2\sum_{i\lt j}x_i x_j .
```

At a pigeon, the image of $`Q_b`$ minus $`P_u`$ has no constant or single-variable terms. Indeed after setting all but any one variable to zero the two polynomials both become one minus that variable, even formally. Thus every remaining monomial contains two distinct incident variables and is a multiple of an available pair exclusion.

At a hole the image of $`Q_{b+1}(x_1,\ldots,x_b,v)`$ has zero constant. Set all but $`x_i=t`$ to zero. The residual is

```math
1-t^2-(1-t)^2=-2(t^2-t).
```

It vanishes formally in characteristic two. Over any other field subtract the sum of these displayed univariate residuals by the Boolean equations. Every remaining monomial again contains two distinct incident variables. Generate each such monomial from that pair exclusion by multiplying successively by its remaining factors, including repetitions. Add with the required coefficients. The cap is five since $`b\le4`$. This argument is a derivation on the local variables, independent of the global unsatisfiability of the source.

In particular the same construction works for the exact indicator convention over other fields. For the real convention $`\sum z_i-1`$ at a hole the substitution gives zero. At a pigeon add $`P_u`$ and only pair multiples remain. This also proves the degree transfer in that convention.

## Dynamic degree first, size on the target

Suppose a formal refutation of the matching system has degree $d$. Substitute on each line. Linear combinations commute with the substitution. For a variable multiplication with nonzero parent $p$, the parent has degree at most $`d-1`$ because the original product is formal. Multiply its already derived image separately by each variable of the affine image of the multiplier, then take the prescribed linear combination including the constant term. Each product costs at most degree $d$. This reasoning applies also to bar variables, to a line used many times, and after a cancellation that lowers the degree. Zero lines need no products. The source refutation therefore has degree at most $`\max(5,d)`$.

In the multilinear convention allowing a parent of degree $d$, take one extra degree to form each product and reduce powers using Boolean equations. The [Lean transfer](../lean/ExactOneOnTwinHoles.lean) proves the Boolean function version with cap $`\max(5,d+1)`$ for arbitrary enumerations of the two incident families without repetitions. It derives the vertex equations in that system using the functions for emptiness, exact occupancy and parity, then invokes [dynamic substitution](../lean/QuadraticGuardSubstitution.lean). The formal calculation above also charges bar names and repeated powers. The expansion and size theorems are external to the Lean declarations.

For large $h$ the degree bound gives $`d\gt s/16`$. A dense substitution could increase proof size substantially, so do the remaining calculation entirely on the matching side. There are $`2|E|+h-1\le9h-1`$ edges and at most $`18h-2`$ formal variables with bars. The input degree is at most five. By [Mikša and Nordström, Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8), the size lower bound in terms of minimum degree $`d_{\min}`$ is at least

```math
\exp\left(\Omega\left(\frac{(d_{\min}-5)^2}{18h-2}\right)\right)
=\exp(\Omega(N)).
```

One can regard all bar symbols here as separate variables with explicit equations and apply the theorem to that very system. Allowing additional complement variables in the size theorem does not invalidate the bound for ordinary proofs. Conversely, if bars are just notation, the direct unbarred substitution gives the same degree lower bound with fewer variables.

## Why four permutations suffice

Independently sample four uniform bijections between two $h$-element sets. Merge parallel edges and delete one fixed right vertex. For a fixed left set of size $t$ failing the boundary condition, count its $`4t`$ images **with** multiplicities before deletion. A hole hit exactly once would be a unique neighbor unless deleted. There are fewer than $`t/2+1`$ such single hits, so at most $t$, including at $t=1$. Every other hit location costs at least two images. There are at most $`r=\lfloor5t/2\rfloor`$ locations altogether. For $`t\le\alpha h`$ with fixed sufficiently small positive $`\alpha`$, the probability that some left set of size $t$ fails is bounded by

```math
\binom{h}{t}\binom{h}{r}
\left(\frac{\binom{r}{t}}{\binom{h}{t}}\right)^4
\le
\left[e^{1+r/t}(r/t)^{4-r/t}(t/h)^{3-r/t}\right]^t
\le \left[C\sqrt{t/h}\right]^t .
```

Here we used the falling-factor bound on the probability that one permutation stays in the proposed set of $r$ images. The ratio $`r/t`$ lies between two and five halves, so $C$ is absolute. Choose $`\alpha`$ with $`C\sqrt\alpha\lt1/2`$ and $`5\alpha\lt2`$. Up to $`\sqrt h`$ sum a geometric series with ratio $`Ch^{-1/4}`$, then use the tail with ratio one half. The failure probability tends to zero, giving $`s=\lfloor\alpha h\rfloor`$.

A pigeon with at most two remaining neighbors sends all four images into some pair together with the deleted hole. The probability for a fixed pigeon is at most $`\binom{h}{2}(3/h)^4`$. Apply the same bound to inverse permutations for a surviving hole. A union bound gives minimum degree at least three with probability tending to one.

If the surviving graph is disconnected, take a component with a nonempty proper left set $S$. Every surviving right vertex in the component has all four inverse images in $S$, and every other surviving right vertex has none. The images of $S$ under all four permutations agree off the deleted hole, so by equal size they agree there too. For a fixed $S$, after the first permutation the probability is $`\binom{h}{|S|}^{-3}`$. A union bound gives at most $`\sum_{t=1}^{h-1}\binom{h}{t}^{-2}=o(1)`$, since every denominator before squaring is at least $h$. This proves simultaneous existence with all the advertised properties. The doubled graph is connected through its vertical edges.

## Controls on the actual graph

Each copy of the first permutation after deletion is a matching missing just the same pigeon $u$. Together the matchings leave exactly two vertices uncovered. Joining those twins by one new edge gives a perfect matching, necessarily using that edge. Without the extra edge, choose any remaining neighbor of $u$. Select the two corresponding horizontal edges and the vertical joining those two holes, in addition to the two matchings. Every vertex now has odd load. Exactly the two chosen holes have load three. Thus even the full affine parity relaxation accepts this negative graph.

The [formal binary check](../experiments/check_even_matching_equations_on_twin_hole_graphs.py) expanded 58,010 vertex axioms across all 4,165 bipartite source incidences through four pigeons into three holes. It tested every local truth value through arity five and caught both a missing vertical constant and a wrong incident variable. The [integer check](../experiments/check_integer_corner_residuals_of_the_twin_load.py) also retained coefficients before reduction. At four ordinary inputs the right vertex needs 39 distinct pair multiples after subtracting the Boolean residuals over the integers, and 23 over the binary field.

| Pigeons | Seed | Vertices | Edges | Pair multiples in all binary vertex images |
|---:|---:|---:|---:|---:|
| 12 | 41 | 46 | 93 | 534 |
| 20 | 4 | 78 | 167 | 1,050 |
| 20 | 38 | 78 | 161 | 942 |
| 64 | 38 | 254 | 549 | 3,438 |
| 256 | 37 | 1,022 | 2,279 | 14,994 |

These five controls passed connectivity, balance, degree, the parity assignment with two overloaded holes and the one-edge repair. Finite expansion should be checked separately. With 20 pigeons at seed 4 the minimum unique-neighbor counts for sizes one through six were 3, 2, 2, 2, 1, 1. With 12 at seed 41 even size four can have zero unique neighbors. The asymptotic argument uses the probability estimate above.

The [independent cubic graph control](../experiments/cubic_regular_matching_from_the_twin_hole_loads.py) at `76b2dc7f3` uses different degree parameters and a replacement of high-degree vertices. The argument here needs only the two copies and the vertical edges.

This settles a question about ordinary refutation size. The [graphic proof writer](a-cubic-proof-for-odd-components-without-odd-labels.md) is allowed new counting gates on a signed menu encoding. Neither this lower bound nor that writer entails a complexity class separation.
