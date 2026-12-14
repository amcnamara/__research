# How many complete queried stars can contain the boundary of a retained component?

On the signed SAT lift, each retained mark uses two proper original rows at one pivot and four distinct exterior sites. Delete the selected marks at the queried centers from a representation of a dual check. A nonempty residual piece with $j$ marks whose odd sites all lie among disjoint complete queried stars must touch **at least $2j+2$ of those stars** if the joint incidence graph of the piece and its touched stars is a forest. Equality occurs for every $`j\ge1`$. This verifies the projection used for the native uniform heat-bath obstruction and gives its exact local threshold without a separation hypothesis whenever the joint region is already a forest. [Native probability theorem and numerical hypotheses](local-affine-prices-and-component-size-at-the-native-sat-verifier.md)

## A count on the literal incidence graph

Let $t$ count the touched queried stars and let $o$ count distinct exterior names of the piece outside their union. The piece has $6j$ incidence edges, since both original ternary rows remain in the graph. Each complete star adds 90 edges. Their row and pivot vertices are distinct after center deletion. There are at most $3j+91t+o$ vertices. Each complete star contributes one pivot, 30 row vertices and 60 exterior names. Orient a nonempty forest away from component roots. Each edge has a distinct child and at least one root is unused. Consequently

```math
 6j+90t+1\le 3j+91t+o .
```

Every one of the $o$ outside names occurs a positive even number of times among the four exterior occurrences per mark. Each touched star supplies at least one more occurrence, with distinct representatives because the queried stars have disjoint exterior sets. Hence $`2o+t\le4j`$. Combining gives $`t\ge2j+2`$. The proof also bounds a disconnected group when the stated forest and incidence counts apply. In particular any three disjoint queried stars admit no noncentral relation whose representing piece has an acyclic joint region with them.

The Lean certificate takes the literal endpoint pairs, a vertex rank, a minimum-rank root, distinct higher-ranked endpoints, and inclusion of both endpoints in the listed vertex roster. Every finite forest admits this evidence by ordering vertices by distance from a root of each component. The type distinguishes the pivot, row and exterior roles. All roster sizes and exterior multiplicity charges are derived in the kernel. The outside and representative lists, their membership and their distinctness are explicit hypotheses. [Forest budget, literal touch bound and distance declarations](../lean/DistantStarForestCount.lean)

## Removing centers and ignoring large components

For a fixed representation, first subtract exactly its chosen central marks. These have no exterior occurrence outside the query union. Partition the remaining marks by sharing an exterior. Every occurrence of a name in one piece is disjoint from all other pieces. Thus its exterior multiplicity there equals its multiplicity in the entire residual. Every piece separately has even multiplicity off the query union. An ignored component disjoint from the query union has even multiplicity everywhere and can be dropped, even if its own marks are dependent. This argument takes place after selecting a representation and deleting its central rows. A removed central row can have connected two pieces that are now disjoint.

For a small residual piece the parent's repaired expansion and cap give $`9j<5(60m)`$ when its odd boundary meets at most $m$ queried stars. Thus $`j<34m`$. Even adjoining all $`t\le m`$ touched stars gives fewer than $400m+110$ incidence edges. The registered girth makes this region a forest. Centers of marks sharing an exterior have incidence distance at most four. An insertion order for $j$ connected marks therefore gives diameter at most $4(j-1)$. Two complete stars touching this piece have center distance at most $4j+4$. The registered separation exceeds that value, so at most one queried star touches it. This contradicts $`t\ge2j+2`$. The remaining boundary comes exactly from the selected center marks. Conversely each retained queried mark and every sum of them belongs to the projected dual. The expansion, girth, connected-component decomposition and faithful rooted certificates remain geometric inputs to the formal implications. [Subtraction, disjoint components and the explicit shared-site control](../lean/DistantStarDeletion.lean)

## Sharp controls on named sites

Take a path of $j$ four-site marks. Consecutive marks share exactly one exterior name, with distinct names on consecutive links. All other names occur once. At each of the $2j+2$ leaves attach a new complete queried star at just that leaf. Use fresh names for its other 59 exterior sites. Each original mark can also be extended to a complete original star with 56 private exterior sites. The entire graph is a tree. In any dual check supported on the queried stars, the coefficient at a link site is zero, so the selections of its two neighboring marks must agree. The only extra relation is the sum of all $j$ marks, supported on every leaf. Omitting any one queried star eliminates this relation. A uniform affine fill therefore has full independent local marginals on every proper subset, while the full query obeys one prescribed parity.

Two four-site marks sharing three exterior sites give the complementary control. Their sum has only the two private sites. Each private site alone is fair, while their pair has a fixed parity for any compatible right sides. Even in a forest, measuring one shared named bit in two queried stars can produce identical fair reports. Independence on disjoint named coordinate blocks is the conclusion used in the heat-bath application.

The independent checker verified the child orientation on 9,990 literal edges, 19,454 boundary and center-deletion comparisons through nine marks, and all four signed laws of the two-edge overlap. The geometry modules were checked with Lean 4.19.0 at trust level zero. Their printed dependencies are standard Lean axioms $`\mathsf{propext}`$ and $`\mathsf{Quot.sound}`$, with $`\mathsf{Classical.choice}`$ also reported for the numeric scale lemma. [Literal finite controls](../experiments/check_distant_forest_mark_projections.py)

## From the surviving rows to every probability

For a feasible affine system with row list $R$ and base word $`x_0`$, write $Z$ for its number of solutions. If $a$ belongs to the row span, its unnormalized Fourier coefficient on the solution indicator is $`Z(-1)^{a\cdot x_0}`$. Otherwise there is a homogeneous solution $h$ with $`a\cdot h=1`$, and translation by $h$ cancels the entire signed sum. The formal proof obtains $h$ directly by induction over the rows. On adding a row $p$, both $a$ and $a+p$ must have been absent from the older span. Their two separating vectors give a vector that kills $p$ and flips $a$, using an XOR if neither vector works alone. This covers dependent lists, repeated rows and zero rows. [Parity separation and injectivity of the integer Walsh transform](../lean/FiniteAffineProjectionFourier.lean)

For any linear observation $L$, the coefficient at a visible mask $a$ is the coefficient at $`L^\mathsf{T}a`$ before observation, by exchanging the two finite sums. Thus two affine systems with the same **observed** base word have identical normalized observed laws exactly when

```math
    \{a:L_1^\mathsf{T}a\in\mathop{\mathrm{span}}\nolimits R_1\}
       =\{a:L_2^\mathsf{T}a\in\mathop{\mathrm{span}}\nolimits R_2\}.
```

The kernel statement compares cross-multiplied integer atom counts. Positivity of each normalizer follows from feasibility. Fourier injectivity gives the forward construction of equal counts from equal duals. Conversely a mask in only one dual gives a nonzero normalized coefficient on one side and zero on the other. A different observed base word can change the signs of the forced parities. [Equality of normalized affine marginals in both directions](../lean/DistantStarAffineMarginal.lean)

For a coordinate query this specializes to the intersection of the full row span with the masks supported inside the observed sites. The reference system consists of the retained central marks on these sites. Its indicator and normalizer each factor over disjoint blocks, so its law is the product of the uniform local affine laws. The same formulas cover an empty local row list, which gives the uniform full block. [Coordinate restriction and exact product counts](../lean/DistantStarProductLaw.lean)

The combined declaration **DistantStar.certified_projection** starts with literal lists of named retained occurrences, a common feasible word and a sublist of queried center marks. For each selected representation supported inside the observed names, its certificate lists the chosen central rows, a partition of the remaining exterior occurrences up to permutation, the disjointness of residual pieces and either avoidance or a finite forest witness for each piece. It proves every normalized projected atom equals the corresponding central-fiber atom. The independent enumerator checked 21,618 individual atom comparisons across 1,469 matching and 1,471 different laws, including linear observations with aliased or constant readouts. [Combined signed-fiber theorem](../lean/DistantStarCertifiedProjection.lean) · [Exact finite probabilities](../experiments/check_distant_forest_mark_projections.py)

Reproduce from a clean checkout with the repository's pinned Lean 4.19.0 toolchain. The final declarations print only $`\mathsf{propext}`$, $`\mathsf{Classical.choice}`$ and $`\mathsf{Quot.sound}`$.

~~~sh
cd lean
forest_build=$(mktemp -d)
export LEAN_PATH="$forest_build"
for module in RobustQuartet RobustModules RobustGate RobustHub RobustWire \
  DistantStarForestCount DistantStarDeletion ShortParityBoundary \
  FiniteAffineProjectionFourier DistantStarAffineMarginal DistantStarProductLaw \
  DistantStarCertifiedProjection
do
  lean --trust=0 -o "$forest_build/$module.olean" "$module.lean" || exit 1
done
~~~
