# Solving a mixed ladder after all edge parities are gone

**A single linear form suffices on a family where listing the rank-two polars takes exponential time.** Find at most three candidates by binary linear algebra. One candidate splits the instance into two problems on a cycle with bags of two or three bits. The procedure decides feasibility and recovers a word deterministically in polynomial time under the following promise. It can decline other inputs.

## What survives the elimination

Start with the [cubic menus](which-graphic-menu-differences-allow-an-actual-choice.md) of family 947. Each vertex selects one incident edge. The parity of the two selections on each edge is prescribed. Use one bit per incidence, eliminate the sum-one equation at each vertex, and forbid the two remaining bits from both being one. This last equation excludes the unique invalid odd triple. Use any order of the three edges. Take two cycles of length $t$ with a rung between corresponding vertices. Allow either of two changes.

* Cross the two closing edges, keeping the rungs fixed.
* Keep the closing edges and interchange the lower endpoints of any disjoint pairs of cyclically adjacent rungs, including no pairs.

First eliminate **all** affine equations of the original span by an affine section, rejecting an inconsistent system. Keep every equation left on the section, including any that just became affine. The solver receives only these quadratic rows, in any affine chart and with any spanning list. Either side of this operation permits dense invertible mixing. The sender needs the section to lift a returned point. The dimension of the remaining space is $`t+1`$ by the rank of connected incidence, or by the coordinates below.

The [earlier prism comparison](forced-triples-and-sparse-choice-paths-on-a-parity-quotient.md#a-genuine-obstruction-to-listing) found exponentially many simple polars on ordinary ladders. Before elimination, the graphic algorithm has the affine links between local simplices. After elimination, that input is missing. The [comparison with hidden quadratic maps](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs) distinguishes solving the zero equations from equivalence testing. Here neither a target chart nor an oracle for a minimum-rank element is required.

## The actions to compute

Let $P$ be the span of the polar parts of the rows in the exterior square of the linear forms. Write $uv$ for $`u\wedge v`$ within this space. Obtain by linear equations all endomorphisms $D$ of the linear forms whose action $`uv\mapsto (Du)v+u(Dv)`$ preserves $P$. Denote this space by $A$. Compute

```math
W=\sum_{D,E\in A}\mathrm{im}(DE+ED)
 +\sum_{D\in A}\mathrm{im}(D^2+D).
```

Basis elements suffice. Polarizing the second expression gives the first and the first is bilinear. Both are covariant under change of coordinates, and affine shifts disappear on taking polars. If $W$ is one-dimensional, try its generator. For larger $W$, take the kernel of reduction modulo $P$ on a basis of $`\bigwedge^2 W`$. Intersect the two-dimensional supports of its nonzero basis elements, requiring each to be simple. Try the nonzero forms in this intersection. An empty basis, nonsimple element or zero intersection yields no candidate. At most three forms are ever tried.

The graph comparison used twice below is the complement convention of [Dani and Mainkar, Proposition 4.1 and Theorem 4.2](https://people.se.cmich.edu/maink1m/trans.pdf#page=6), in the published real setting. We use the [direct binary result](finding-binary-clauses-in-a-mixed-public-quadratic-system.md) at `24506432`, also in [the neighborhood calculation](../lean/HiddenBinaryClauseNeighborhoods.lean). For an edge span, a matrix entry sending vertex $i$ to a distinct vertex $j$ is allowed exactly when each neighbor of $i$ other than $j$ neighbors $j$. Otherwise the missing edge coefficient isolates the forbidden entry. This application to a quotient leaves the lifting equations to be checked in the binary field.

## The ordinary and crossed seams

Only linear parts are needed for now. Write $`h_i`$ for the clockwise upper horizontal edges, indexed cyclically from zero, with edge $i$ leaving vertex $i$. An edge has the same linear part at both ends. Each vertex forces the three linear parts to sum to zero. For ordinary rungs the entering and leaving horizontal forms on the lower rail are therefore the corresponding upper forms shifted by a common $z$. With crossed closing edges use $`h_{t-1}`$ on the edge leaving the last upper vertex and $`h_{t-1}+z`$ entering the first upper vertex. The other horizontal pair differences remain $z$. These free choices parametrize every homogeneous solution, since each rung is then determined. The choice of affine target affects only constants.

Let $H$ be spanned by the $`h_i`$ and $`H_0`$ its even coefficient subspace. The polar of each slot is the wedge of its two horizontal forms, regardless of which incidence was eliminated. Adding the upper and lower wedges at each index gives $`z(h_{i-1}+h_i)`$. Consequently $P$ is spanned by $`zH_0`$ and

```math
h_{i-1}h_i+\kappa_i z h_i,
\qquad
\kappa_i=\begin{cases}1 & \text{at index zero of the crossed seam},\\[0pt]0 & \text{otherwise}.\end{cases}
```

With $`t\ge5`$, every $D$ preserves the line of $z$. Indeed, if $`Dz\bmod z`$ had a nonzero coefficient at $`h_j`$, take a nonneighbor $`h_k`$ of that vertex in the cycle and another $`h_l`$ distinct from both. Acting on $`z(h_k+h_l)`$ would produce the missing edge $`h_j h_k`$ modulo $z$. The induced action on $H$ preserves the cycle edge span, so it is diagonal by the graph rule. Preserving $`zH_0`$ makes the diagonal common. The full test becomes

```math
Dz=\alpha z,\qquad Dh_i=\beta h_i+u_i z,\qquad
u_{i-1}+u_i=\kappa_i(\alpha+\beta).
```

The last equality is exactly the even coefficient condition after the edge is removed. Thus all $`u_i`$ agree. On the ordinary ladder the action space has basis the identity, projection onto $z$, and $N$ taking every $`h_i`$ to $z$ and killing $z$. The bracket of the last two is $N$, and all tested images lie on this line. On the crossed ladder $`\alpha=\beta`$, leaving only the identity and $N$. Every bracket vanishes. Because $`N^2=0`$, the second expression still returns the line of $z$.

## Disjoint rung swaps

Let $I$ contain an index $i$ for each swapped pair of rungs at $`i,i+1`$, and let $J$ be the other indices. Assume $`I\ne\varnothing`$ and $`|J|\ge5`$. The rungs have upper labels $`h_{j-1}+h_j`$. Compared with the ordinary arrangement the two affected lower vertices both see a change of $`h_{i-1}+h_{i+1}`$ in the rung. Hence only the lower edge between these vertices changes by that amount. With $`a=h_{i-1}, b=h_i,c=h_{i+1}`$, the three consecutive lower horizontals are

```math
a+z,\quad a+b+c+z,\quad c+z .
```

Let $`E_J`$ be the even coefficient subspace on $J$. The top rows are all original cycle edges. Adding the top and bottom rows on the two sides of $b$ gives respectively $`ac+z(b+c)`$ and $`ac+z(a+b)`$. Their sum gives $`z(a+c)`$. Together with differences across the unswapped gaps these generate $`zE_J`$. Thus $P$ consists of the span of the top edges, $`zE_J`$ and one extra generator per swap,

```math
R_i=ac+z(a+b).
```

In particular there are at least $`2^{|J|-1}-1`$ nonzero simple polars even here. Modulo $z$ the graph is the cycle on $J$ in its induced order, with one triangle on each skipped gap. Each triangle adds a private vertex $b$ adjacent to its two endpoints. Each vertex has a nonneighbor in $J$, so the same missing-edge argument forces $`Dz=\alpha z`$. The graph rule fixes each cycle line modulo $z$. Indeed, even the two cycle neighbors of a given vertex prevent any shear of that vertex. A private vertex can shear only to its own two endpoints. As before, $`zE_J`$ imposes one diagonal $`\beta`$ on $J$.

On a triangle write

```math
Da=\beta a+uz,\qquad Db=\gamma b+pa+qc+vz,\qquad Dc=\beta c+wz .
```

Reduce the derivative of $`ab`$ by the top edge and $`qR_i`$. The private coefficient and the remaining parity give $`u=q=v`$. Likewise the derivative of $`bc`$ gives $`w=p=v`$. On an ordinary edge the two endpoint coefficients of $z$ also agree. Thus the coefficients are the same around the cycle. In the derivative of $`R_i`$ the remaining private coefficient is $`\alpha+\gamma`$ and the remaining endpoint coefficients are $`w+\alpha+\beta+p`$ and $`u+q`$. The private coefficient must vanish and the endpoint coefficients must agree. This forces $`\alpha=\beta=\gamma`$. Conversely these equations satisfy every test on the generators, including $`zE_J`$.

Again $A$ is spanned by the identity and a square-zero $N$. Now $N$ kills $z$, takes each cycle form to $z$, and takes each private form to $`z+a+c`$. Consequently, writing $U$ for the span of $`a+c`$ over the swapped gaps,

```math
W=\langle z\rangle\oplus U,\qquad
P\cap\bigwedge^2 W=zU.
```

For the second equality, a member of the intersection cannot use $`R_i`$ since its $`zb`$ term occurs nowhere else. A horizontal component can therefore use only ordinary edges on $J$. But a wedge sum on $U$ contracts to zero against the all-ones functional on $J$. This would make its selected ordinary edges have even degree everywhere. Those edges form a forest, since there is at least one swapped gap. No nonzero selection works. Conversely $`zU`$ belongs to both spaces. With at least two swaps, the distinct endpoint pairs give at least two independent differences, so the support intersection is exactly the line of $z$. With one swap the whole support plane supplies just three trials, one of which works.

## From a pin to a word

Try both values of each candidate. Taking both absorbs the unknown additive constant. After the correct pin the polar is the graphical edge span described above, with no private vertices in the ordinary or crossed cases. The common eigenlines of its infinitesimal preservers are exactly the cycle lines. All diagonal maps preserve the graph, so no mixed line can occur, and the shear from a private vertex to an endpoint rules out its line. Compute the eigenspaces by successive splitting on zero and one for a basis of operators as in `f97b048b9`. The nonzero spaces at every round form a direct sum, so there are at most as many as the dimension, even off the promise.

Test wedge membership to read the induced cycle on these lines. At consecutive endpoints $`a,c`$ solve the linear conditions that both $`ax`$ and $`cx`$ belong to the pinned polar span. The answer is spanned by the two endpoints and their common neighbors, hence adds either nothing or one private vector $b$ modulo the endpoints. The cycle has length at least five. Any choice of representative preserves the span of that bag. Check explicitly for a single cycle and a basis consisting of all cycle and private choices.

Intersect the **whole** pinned row space with the Boolean quadratics in each bag, including affine and constant terms. Require the union to span the pinned row space. This check succeeds since every original upper or lower slot equation uses only forms in one bag, with arbitrary additive constants. In particular, dropping newly affine rows could change the answer. Test the at most eight assignments of each bag. Traverse the cycle remembering the initial and latest endpoint bits and one partial word per state. Require the last bit to match the first. The private bit is local, so these states suffice. Invert the basis, lift through the pin and verify the input.

An empty report for both values of a candidate is conclusive whenever the checks succeed on both, independent of how the candidate was found. With fewer than five cycle vertices the input dimension is at most nine since swaps are disjoint. A final search of at most 512 words covers those cases. All other operations are linear algebra in polynomial dimension or scans of constant-size tables, with at most six pins. An inconclusive search returns `outside`. This gives a polynomial worst-case clock and exact answers on the promised class.

## Reproduction and uptake

The [reader](../experiments/recovering_an_affine_line_before_decoding_a_switched_ladder.py) is at `1daf86eeb`. The [signed controls](../experiments/check_signed_ladders_with_and_without_rung_swaps.py) at `b6c8f66ab` use the original cubic generator from `1bb50b89c`. The [Lean calculation](../lean/SwappedLadderPreservers.lean) at `4e288f34c` checks the polarization identity, the two square-zero cases and the local equivalence for the stated triangle residues. All three declarations passed Lean 4.19 at trust zero without axioms. Deriving the residues from wedges, finding the graph and the dynamic program are mathematical and executable checks outside that formalization.

```sh
(cd lean && lean --trust=0 -DwarningAsError=true SwappedLadderPreservers.lean)
OPENBLAS_NUM_THREADS=1 uv run --no-project --with networkx --with sympy --with numpy --with scipy python -B experiments/check_signed_ladders_with_and_without_rung_swaps.py
```

Each row of the table represents four signed inputs. Both signs have a lift on all-even demand, checked on every clause. All-odd demand fails on both signs. In the original menus it would require at least one selection per edge with fewer slots than edges. The numbers returned are coordinates after parsing and elimination.

| Connection | Rungs | Clauses per sign | Returned words | Empty tests |
| --- | ---: | ---: | --- | ---: |
| Ordinary | 4 | 5,507 | 3 and 2 | 2 |
| Ordinary | 6 | 15,255 | 32 and 32 | 2 |
| Ordinary | 8 | 35,472 | 245 and 245 | 2 |
| Crossed | 6 | 15,255 | 19 and 19 | 2 |
| Five swaps | 10 | 66,469 | 1260 and 1698 | 2 |

The four-rung case used the short search. Five swaps gave five image dimensions, four wedge intersections in a basis and a single line, encoded by 786. On the crossed positive the original layout was probed for both signs. The separate 3,144,952-check shortened control verified weights 270336 and 306240 or 306242, and declined the heavy partner. The fixed 2,048-assignment and odd parity checks passed. These are separate from enumerating the original large layout.

On the five-rung crossed input mixed with seed 37, the [binary reader](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py) on the compressed system declined. The bracket had zero image. Squaring supplied the line encoded by 3 and the cycle returned 12. On sixteen rungs with eight swaps, the tested image had dimension eight. The recovered line led to eight ternary bags and word 946 on all-even demand. The tests include 100 further instances with translated demands checked against exhaustive feasibility. Arbitrary rung permutations already give a limit. On ten and twelve rungs, the permutations in the control leave only scalar preservers. Selecting every rung works, but the reader declines.

The receiver of [the graphic comparison](which-graphic-menu-differences-allow-an-actual-choice.md) accepted this route for eliminated cubic ladders. It dispenses with both listing the simple selectors and restoring a labelled graph. It requires the specified structure of the underlying connections. It does not derive such structure for arbitrary compressed menus or give an unrestricted witness procedure.
