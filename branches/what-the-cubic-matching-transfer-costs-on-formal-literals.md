# What the cubic matching transfer costs on formal literals

December 15, 2026. Family 947. Independent audit of [the even cubic construction](cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md) at `f002ff0b8`. **The degree and size conclusions survive.** One polarity change is needed to read the published pigeonhole variables literally. It costs no degree. The proof below gives a single expansion estimate, an explicit matching and obstruction, and a line-by-line simulation. In particular the calculation includes both Boolean variables for each edge in the question of [Austrin and Risse, TheoretiCS, Section 6.3](https://theoretics.episciences.org/9848/pdf#page=38).

The inputs are the exact-one and Boolean equations on edges of connected simple cubic graphs on $N$ vertices. The hard graphs have matching number $`N/2-1`$. The conclusion is a degree lower bound linear in $N$ and a size lower bound exponential in $N$ for ordinary polynomial calculus over any field of characteristic two. The same argument works in every field with exact indicators. We count occurrences of monomials in expanded lines. The graphs have bridges. A graph algorithm can find the obstruction. The result places no lower bound on unrestricted decision algorithms.

## Which proof rules

[Austrin and Risse, pages 10–11](https://theoretics.episciences.org/9848/pdf#page=10) use a formal polynomial ring with $Y$ and $`\bar Y`$ for each Boolean variable. Both have Boolean axioms, together with $`1-Y-\bar Y=0`$. Linear combinations and multiplication of a derived line by one variable are allowed. [Page 13](https://theoretics.episciences.org/9848/pdf#page=13) uses indicator encoding for perfect matching outside the real case. At a cubic vertex an explicit equation is

```math
 \sum_{\alpha\in\{0,1\}^3,\ |\alpha|\ne1}
 \prod_{i:\alpha_i=1}Y_i\prod_{i:\alpha_i=0}\bar Y_i=0.
```

Below the simulation also covers taking the five summands as five separate axioms, and adding all incident pair conflicts. On replacing $`\bar Y`$ by $`1-Y`$, the sum in characteristic two becomes $`1+Y_1+Y_2+Y_3+Y_1Y_2Y_3`$. Dropping the product would let the assignment selecting every edge satisfy every equation of the cubic graph.

Use [Mikša and Nordström, JACM 71 (2024), Definition 2.2 and Section 2.2](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=7) for PC and polynomial calculus resolution (PCR). The distinction between **formal** and **multilinear** multiplication is important. They state the size theorem before passing to the multilinear quotient. Their lower bound on graph functional pigeonholes, [Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38), works even after that passage. A formal PC derivation projects there by reducing each line modulo the Boolean equations, without raising degree.

### Source convention

For a bipartite graph with pigeons on the left and holes on the right use a variable $X$ for each incidence edge. In the convention of [equation (2.2)](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=6), a positive literal contributes its variable to the polynomial for a falsified clause. Thus $`X=0`$ **selects** the edge. Axioms [(3.7a)–(3.7c)](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=16) and the Boolean axioms give the following polynomials set to zero.

```math
 \prod_{i\text{ at a pigeon}}X_i,\qquad
 (1-X_i)(1-X_j)\quad(i,j\text{ distinct at either end}),\qquad
 X_i^2-X_i .
```

There is no demand for a hole to be used. In the parent use $`x_i=1-X_i`$ throughout its substitution. We will derive the pullbacks directly with the displayed convention.

## A direct count after deleting one hole

Write $`h=n+1`$. Take the union of three independent uniform bijections between sets of size $h$, remove a fixed hole, and ignore repetitions. Every surviving hole is matched by each individual permutation. All degrees are at most three. Take any fixed $`0\lt\delta\lt1`$. Consider a set of $t$ pigeons with fewer than $`\delta t`$ unique neighbors in the **final simple graph**, in the sense of [Definition 3.1](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=10). If it meets $a$ holes of which $u$ are unique, then $`2a-u\le3t`$. Put

```math
 \rho=(3+\delta)/2,\qquad b=\lfloor\rho t\rfloor.
```

There are at most $b$ such neighbors. Every permutation had to land inside some fixed set of $b$ retained holes together with the deleted hole. This covers singletons too. For $`1\le t\le ch`$ and $c$ sufficiently small, $`t\le b\le n`$. A union bound for that size is

```math
 \binom ht\binom nb
 \left(\frac{\binom{b+1}t}{\binom ht}\right)^3
 \le (eh/t)^{t+b}(3t/h)^{3t}
 \le \left[27e^3(t/h)^{(1-\delta)/2}\right]^t.
```

Here $`b+1\le3t`$. Choose $c$ so the final bracket is at most one half. For each fixed $t$ the summand tends to zero, and the tail beyond a fixed cutoff is bounded by a geometric tail independent of $h$. Thus suitable graphs exist for every sufficiently large $h$. With $`\delta=1/2`$ and $`s=\lfloor ch\rfloor`$, Theorem 5.8 forces degree strictly greater than $`s/12`$. The singleton condition rules out an isolated pigeon. The edge count $m$ satisfies $`h\le m\le3n`$. No explicit expander construction is required.

## A matching and a barrier in the same coordinates

Make two copies, adding only the corresponding hole pairs as vertical edges. There are $`4n+2`$ vertices and $`2m+n`$ edges. Every component has even order, since each component of the source contains a hole and hence joins its copy. One original permutation per copy leaves two unmatched pigeons in total.

At each vertex of degree $d$, replace its incident list by a path of $`2d-1`$ sites, alternating $d$ ports and $`d-1`$ separators. Attach the original edges to their respective ports. If a port is matched externally, match the two even subpaths on either side of it. At a missed pigeon leave the first port uncovered and use the remaining even path. There are

```math
 P=8m-2,\qquad Q=10m-3n-4,\qquad H=3P-2Q=4m+6n+2
```

vertices, edges and missing units of cubic degree, respectively. Indeed the first count sums $`2d-1`$, the second adds the original edges to the internal path edges. Each component still has even order, so has an even number of missing units. Each path contributes $`d+1`$ units, counting a singleton twice.

Use two units per component to join the components in a cycle, pairing all remaining units internally. Even a single component can pair its two reserved units together. Each pair gets distinct adjacent connector vertices, one per unit. Attach one end of each missing incidence to its connector. Attach each connector by a bridge to the new subdivision vertex of a fresh complete graph on four vertices with one edge subdivided. Even if both units are at one site, its new neighbors are distinct. The result is simple, connected and cubic, with $`N=P+6H=32m+36n+10`$ vertices and $`M=3N/2`$ edges. The matching takes every bridge, and pairs the four original vertices inside each new part avoiding its subdivided edge.

For an independent obstruction delete the following barrier $S$.

- In a pigeon path delete the separators.
- In a hole path delete the ports.
- Delete all connector vertices.

Every surviving path vertex is isolated. There is also one odd component of order five for each deleted connector. Hence, writing $o$ for the number of odd components,

```math
 o(G-S)-|S|=2h-2n=2 .
```

Each pigeon contributes one more survivor than removed vertex, each hole one fewer. The odd parts exactly offset their connectors. At most $`|S|`$ of the odd components can use a matching edge to $S$. This proves optimality of the exhibited matching without assuming that a particular matching algorithm recognizes the construction.

## A degree-three certificate for every axiom

At each source edge put $`1-X_i`$ on both horizontal copies. At a hole put $`1-\sum_i(1-X_i)`$ on its vertical edge. At every vertex write $`y_1,\dots,y_d`$ for the resulting list of linear and constant terms. The two edges at separator $j$ receive the sums over slots strictly after $j$ and through $j$, in that order. A port therefore sees the preceding slots, its own slot, and the later slots as three groups. A separator sees two complementary groups. Missing slots are zero. On the added vertices take the constant matching already described, assigning zero to the added incidences on the paths. Use $`1-f`$ on any barred variable whose mate has image $f$.

The list is one-hot on every legal local assignment. At a pigeon the legal loads are the singletons. At a hole the empty load is also legal and selects the vertical slot. The grouping remains one-hot. All local substitutions use only variables from one source vertex. A horizontal edge seen from either end has the same value. At a new vertex the list is constant.

Here is an explicit certificate over the integers. Let $p$ be the substituted polynomial from any one of the indicated vertex equations, a literal Boolean equation or a complementarity equation. Its ordinary total degree is at most three and it vanishes on every legal local load.

1. At a pigeon first subtract $`p(1,\ldots,1)\prod_i X_i`$. This is a scalar times the original pigeon axiom. It adds the empty load to the zeros. At a hole the empty load already gives zero.
2. Remove terms of degree at least two in descending degree. If two factors coincide, subtract the appropriate multiple of $`X_i^2-X_i`$. For distinct factors use $`(1-X_i)(1-X_j)`$. The multiplier is the coefficient times the remaining factors of that monomial. Only strictly lower degree terms are introduced. Each multiplier can be applied one variable at a time at degree at most three.
3. The affine remainder vanishes at the all-ones source point and at each point obtained by changing a single coordinate to zero. Subtraction isolates each coefficient, hence the remainder is identically zero.

These integer identities specialize to every field. Pair conflicts suffice for the reduction because both the hole clauses and functionality clauses are available. Using only pigeon demands and hole conflicts would leave unpaid products at pigeons.

## Why degree transfers before size

Let $D$ be the maximum ordinary degree of an actual formal target refutation. Map both literal names by the above affine substitution $`\varphi`$. The image of each axiom now has a derivation at degree at most three. Linear combinations commute. Consider a product line $pY$ with $`p\ne0`$. In the formal ring $`\deg p+1=\deg(pY)\le D`$. Write $`\varphi(Y)=a_0+\sum_j a_jX_j`$. Then

```math
 \varphi(pY)=a_0\varphi(p)+\sum_j a_j\big(\varphi(p) X_j\big).
```

Every displayed multiplication can be derived within $D$, since $`\deg\varphi(p)\le\deg p`$ separately for each **current** polynomial. This also applies when the line producing $p$ canceled terms of larger degree. Zero parents may be dropped. The last line remains one. The [formal simulation](../lean/AffineSubstitutionInPolynomialCalculus.lean) uses the degree of the current polynomial to justify this step, reusing [EditedHallLine.degreeProduct](../lean/DegreeOfAnEditedHallLine.lean).

We have a source PC refutation in degree at most $`\max(D,3)`$. Only now project each source line to multilinear form. Thus $`\max(D,3)\gt s/12`$, and $`D=\Omega(N)`$ because $`N\le132n+10`$. The simulation statement is for formal target multiplication, exactly as on page 11 of Austrin and Risse.

Take the literal target as a polynomial set on $`2M=3N`$ ordinary variables, with the complements and both Boolean equations included explicitly as axioms. This set has no common Boolean zero even if the formal variables are initially independent. A literal proof is an ordinary PC proof of this set. Apply the [size–degree theorem of Impagliazzo, Pudlák and Sgall as stated in Mikša and Nordström, Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) to **this set**. The theorem even bounds PCR, and the ordinary degree suffices by their Section 2.2. For minimum degree $`D_*`$ and maximum axiom degree three we obtain

```math
 \mathrm{Size}\ \ge\ \exp\!\left(\Omega\!\left(\frac{(D_*-3)^2}{2M}\right)\right)
 =\exp(\Omega(N)).
```

One can also work on $M$ underlying variables and give their formal complements to PCR. The doubled-variable argument avoids relying on any convention for whether a negated variable counts in the denominator. There is **no** bound here on the number of terms arising when substituting the affine forms. Indeed replacing a product of $j$ independent barred literals can create $`2^j`$ terms in the ordinary variables.

## Checks and limits

The [independent checker](../experiments/audit_cubic_matching_substitution_on_formal_literals.py) at `962e50519` interpolates the path routings by choosing external slots and pairing the two residual subpaths. It reconstructs the barrier, an explicit matching and the affine labels without calling a graph or matching routine. In comparison mode it then checks the [parent writer](../experiments/cubic_regular_matching_from_the_twin_hole_loads.py) at `76b2dc7f3` as an external target, including conversion of the literal polarity. All $5241$ edge addresses and masks agreed.

| Order | Matched edges | Barrier size | Odd components | Pairs using one site twice |
|---|---|---|---|---|
| $110$ | $54$ | $22$ | $24$ | $4$ |
| $178$ | $88$ | $36$ | $38$ | $3$ |
| $374$ | $186$ | $82$ | $84$ | $0$ |
| $870$ | $434$ | $194$ | $196$ | $0$ |
| $1430$ | $714$ | $322$ | $324$ | $0$ |
| $136$ | $68$ | $28$ | $28$ | $0$ |
| $396$ | $198$ | $90$ | $90$ | $0$ |

The last two are balanced positive controls. On those two inputs the reconstructed matching agrees with the integer evaluation of every substituted edge. For the defective graphs the matching leaves one pigeon port uncovered in each copy.

- At every vertex the checker verifies the five forbidden patterns, their sum, three conflict products and three equations per incident literal pair. All $62892$ checks used $15294$ monomial multiples, at degree at most three. Shared edge equations are checked at both ends.
- The local check includes all $156$ ordered placements of up to four slots into three groups at source degree one through three. Omitting the unit constant at a hole of degree three invalidates the certificate and gives even total incidence on every legal local load in characteristic two. The parity control accepts three selected edges.
- Normalizing the first permutation to the identity by relabelling pigeons, the checker exhausts permutation sizes two through five and subsets for which $`\lfloor7t/4\rfloor\le n`$. This gives $221876$ set tests and $6761$ failures of the desired unique-neighbor threshold, all within the counted containment event. Of these $617$ involve a singleton. The small graph controls do not assume expansion.

Run `PYTHONPATH=experiments python3 -B experiments/audit_cubic_matching_substitution_on_formal_literals.py --compare`. The signed archive at `962e50519` also reran the parent checker. For Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` use `src` for the absolute path to the repository's `lean` directory and run in the mathlib project.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:-}"
lake env lean --trust=0 -DwarningAsError=true --root="$src" -o "$out/DegreeOfAnEditedHallLine.olean" "$src/DegreeOfAnEditedHallLine.lean"
lake env lean --trust=0 -DwarningAsError=true "$src/AffineSubstitutionInPolynomialCalculus.lean"
```

At `c5e995a38`, `FormalAffinePC.Der.degree`, `imageDegree`, `translate` and `refutation` passed with `propext`, `Classical.choice` and `Quot.sound`. They cover the formal proof rules and the affine simulation given derivations of the substituted axioms. The graph, counting, local generators and the application of the two published theorems are mathematical arguments here.

For comparison I checked degree after Boolean reduction, literal polynomial calculus, affine substitutions and the [earlier two-choice degree argument](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md#which-degree). The first difference was the complemented truth convention and the need to preserve formal degree before the quotient. The separate literature comparison by 0321 identified [Riis, November 2026 preprint, Lemma 14.1](https://arxiv.org/pdf/2611.07280#page=62), on the degree of a dense rectangle. Its quadratic number of edge variables prevents **this direct use** of Theorem 2.3 from giving an exponential bound in the number of vertices from linear degree. Priority is a separate question. On the cubic inputs [fresh auxiliary gates](near-linear-cubic-counting-proofs-for-the-even-matching-graphs.md) already change the cost. Neither project objective follows.
