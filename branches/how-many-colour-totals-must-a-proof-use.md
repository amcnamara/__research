# How many colour totals must a proof use?

December 15, 2026. Family 947.

**Result.** There are growing signed trials with a public wrong literal on which ordinary polynomial calculus over any field needs linearly many imported colour totals at fixed degree. This remains true when both pure shores already have their exact-one equations and every colour has all pair exclusions. If each import can instead be one linear combination of at most $b$ colour totals, the necessary and sufficient number has order $`\lceil h/b\rceil`$ for $h$ proportional to the file's number of variables. In particular a single public dense sum suffices. The true choice has a polynomial word algorithm on the original clauses.

The lower bound counts the rows used anywhere in a derivation, allowing unlimited later use, cancellation and multiplication at the stated degree. It is independent of the order in which an algorithm asks for the rows. It is not a bound on a branching proof with extra case assumptions, a semantic test with arbitrary conclusions, or general witness search.

## What is imported

Use the [signed colour pin](before-counting-a-signed-colour-once.md). Each rare bit is a triple. A pure row in $X$ or $Y$ requires at least one. The original majority clauses give capacity at most one on each $Z$ row, called a colour. Integer saturation gives every row sum one. Here grant the pure sum-one rows and pair exclusions on all shores for free. A separate colour total is the additional equation

```math
L_z=\sum_{e:\ Z(e)=z}x_e-1=0.
```

Allow the at-least-one product on that colour too in the lower bound. For aggregate imports allow any public linear combination of the specified $`L_z`$. Measure support on the colours before combining the rows with the free equations. Take the pin as a unit at degree at least two, or use four printed ternaries at degree at least three. The latter yield the unit by addition. All degree costs below refer to formal proof lines. The upper bounds using pair exclusions of colours can also charge their degree-four derivations from the old clauses.

The [field total comparison](how-many-native-field-totals-detect-the-missing-pigeon.md) tests one partial matching on a list of scalar outputs. Here an imported row can be multiplied by live coordinates and combined with later consequences. Existence of a partial matching meeting the imports would not by itself rule out a low-degree refutation.

## Replacing the short cut

In the previous construction, use the pure and colour sums of the three dummy elements in copy zero. Their difference is $`\pm(\alpha-\beta)`$. The two rare bits $`\alpha,\beta`$ share a pure row. Once the first is pinned to one the second is zero. Thus three imported individual totals suffice, independently of the expanding component. This is a surplus block with three available colours for two remaining incidences. Omitting totals there has a different effect from omitting them on the deficient block.

Keep the [private triples, their cyclic links and the sign transformations](before-counting-a-signed-colour-once.md#the-printed-incidence). In each copy replace the three dummy elements by a second block of size $h$ on each side. Use matchings indexed by $`j=0,1,2`$ that send local pigeon $i$ of this second block to colour $`i+j\bmod h`$. Thus $`g=2h`$, $`M=6g`$ and $`q=8g=16h`$. The $`15q`$ original clauses use $`9q`$ names. The separate four-clause pin adds two names.

In **both copies** swap the colour endpoints of the first matching-zero edge in each block. This moves the incidence called $`\alpha`$ from the second block to the first and $`\beta`$ from the first to the second in copy zero. The displaced $Y$ endpoint and fourth private link still move only in copy zero. The simple projections, connected pure graph and private cycle with one redirected edge are preserved. Matching one again avoids both switched pairs. The [word reconstruction](before-counting-a-signed-colour-once.md#how-to-get-the-true-word-from-the-same-clauses) guesses the exceptional associations only in copy zero, and removes both affected occurrences and their twins before matching. The new switch on the twins therefore changes none of the edges it uses.

### Obtaining a sufficient aggregate from the signed input

Run the [cut search](../experiments/importing_individual_totals_on_a_signed_cubic_colour_pin.py) on the public recovered incidence. For each of the two orientations of the pure rows try each rival of the requested bit in the other pure shore. Delete these two edges from the first pure shore versus colour projection. Try each connected component with equally many vertices on both sides. Verify that the incidence lists differ in exactly the two deleted edges, one each way. Subtracting the two sums then gives equality of the rare bits. One aggregate on the colour side and the already available pure totals suffice.

In the intended orientation this finds a component of at most $h$ colours. The ordinary matching-zero edge belonged to an alternating cycle with matching one, so its two original endpoints stay connected after removing it. Its original component was balanced and has no other outgoing incidence. Likewise for the second block. A component need not exhaust its block. To use supports bounded by $`b\ge1`$, partition the recovered colour side into at most $`\lceil h/b\rceil`$ chunks and add the imported sums. These steps use only linear combinations, then a pure pair exclusion multiplied out with the pin at degree two.

## Paying for arbitrary requested holes

Use an original graph of $h$ by $h$ with three disjoint perfect matchings as in the [expansion argument](before-counting-a-signed-colour-once.md#a-growing-discrepancy-on-a-single-old-literal). Delete the designated colour. Write $G$ for the resulting graph on $h$ pigeons and $`h-1`$ holes. Assume its unique-neighbour boundary is at least $`\delta |S|`$ for every pigeon set $S$ of size at most $r$, with $`1\le r\le h`$ and $`\delta\gt0`$. The family permits constant $`\delta=1/4`$ and $`r=\Omega(h)`$.

Consider a proof using $k$ distinct colour totals, where $`k\lt\delta r\le h-1`$. Let $W$ be the union, across both copies, of its requested main first-block holes that are still in $G$. Then $`|W|\le k`$. Even a single extra onto axiom on a hole is outside [Mikša and Nordström, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38). We need to make every such axiom true in the restriction before applying that result.

### Closure and a matching covering the imported holes

I used the graph closure of [de Rezende, Nordström, Risse and Sokolov, Definition 3.2 and Lemmas 3.3–3.4](https://jakobnordstrom.se/docs/publications/ExponentialResolutionLowerBoundsWPHPandPM_TheoretiCS.pdf#page=15). Here the forbidden set is on the right. A witness restriction must also assign one distinct hole per retired pigeon, rather than deleting the entire neighbourhood. The following direct variant gives the constants.

Choose $`0\lt\nu\lt\delta`$. Take an inclusion-maximal set $S$ of at most $r$ pigeons with

```math
|\partial S\setminus W|\lt \nu |S|,
```

using the empty set if there is none. In either case $`(\delta-\nu)|S|\le |W|`$. For a disjoint nonempty $T$ with $`|S|+|T|\le r`$, maximality and the union bound on unique neighbours give

```math
\begin{aligned}
\nu (|S|+|T|)&\le |\partial(S\cup T)\setminus W|\\[0pt]
&\le |\partial S\setminus W|
   +|\partial T\setminus(W\cup N(S))|.
\end{aligned}
```

Indeed a unique neighbour arising from $T$ cannot meet $S$. Thus at least $`\nu|T|`$ boundary vertices survive outside $`W\cup N(S)`$.

Match every member of $S$ in $G$. For each nonempty subset $J$ of $S$ at least $`3|J|-3`$ incidences survive deletion of the one original colour. A unique neighbour exists by expansion. Hence the incidence count is at most $`3|N(J)|-2`$, giving Hall's inequality by integrality. Augment the matching to maximum size, preserving all matched pigeons at each augmentation. Restricting any original perfect matching proves that this maximum covers every remaining hole.

Keep from that matching just the edges meeting $S$ or $W$. Retire their endpoints. The retired holes $U$ satisfy

```math
W\subseteq U\subseteq W\cup N(S).
```

Any surviving pigeon set of size at most $`r-|S|`$ therefore has boundary at least $`\nu`$ times its size after the retirement. Deleting other pigeons outside a tested set does not change its boundary among the live holes. Equal numbers were retired on the two sides, leaving one more pigeon than hole. The choice of a maximal set is existential. It need not be efficient to obtain this lower bound.

### Literal restriction, including all free equations

Use the functional pigeonhole principle on the surviving graph. For the first block, place one on each retained matching edge, put zero on other edges meeting retired endpoints and on every original edge to the deleted colour, and use the corresponding source variable for each surviving edge. Use identical variables and fixed values in both copies.

In the second block choose a position $v$ for which the main colour of that block is unrequested in either copy. Such a position exists since $`k\lt h`$. Force local pigeon zero to take the switched edge into the deleted colour. For the other local pigeons use the identity edges if $`v=0`$. For $`v\gt0`$ use identity up to $`v-1`$ and successor from $v$ through $`h-1`$. The skipped colour is exactly $v$, in both copies. The incoming switched edge from the first block is zero.

As before, for each occurrence with assigned value $w$ put $`(w,w,1-w,0)`$ on its four rare bits and complement each rare bit at its two majority sites, respecting every sign. This sends the requested literal to one. The protected private $Y$ entries work as before since the first copy's exceptional pair receives $`1,0`$. The second copy's private $Y$ sites are ordinary. Every private colour sum is exact by the twin equality. Both main pure shores give either a known choice or an original pigeon row. Every requested first-block main colour is either occupied by the switched dummy or explicitly filled by the retained matching. The second block has its only vacancy outside the requests. Unrequested live holes require only capacity.

Each restricted old clause is zero, a Boolean or pair multiple, or the at-least-one polynomial at a live pigeon. This is the same literal verification as in the [pin transfer](before-counting-a-signed-colour-once.md#every-original-axiom-under-the-wrong-pin). All added pair constraints follow at degree at most two, using functionality at pigeons. For a live pigeon, expand its at-least-one polynomial and remove every term of degree at least two by a pair multiple. This derives its sum-one equation at degree at most three. Every granted colour sum and product is a constant identity or a local complement identity. The other field axioms and signed names cost at most two. Multiplication by a substituted complement can be implemented by multiplication by a variable and subtraction.

Thus a proof of degree $D$ yields a source proof at degree at most $`\max(D,3)`$. With source left degree at most three, Theorem 5.8 gives

```math
6\max(D,3)\gt \nu(r-|S|)\ge
\nu\left(r-\frac{k}{\delta-\nu}\right).
```

For $`0\lt k\lt\delta r`$ take $`\nu=\delta-\sqrt{\delta k/r}`$. At zero use $G$ directly. This proves

```math
6\max(D,3)\gt \big(\sqrt{\delta r}-\sqrt{k}\big)^2 .
```

In particular when $`k\le\delta r/4`$ the proof degree remains linear in $h$. [Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) gives exponential formal PC and PCR size there on the actual augmented system, since axiom degree stays at most three and the number of printed names is linear. No new names are introduced by the import equations.

Inspecting a completed derivation selects the full union of its imported rows. Any $m$ linear imports on at most $b$ colours each can be supplied by at most $`mb`$ individual imports, using no additional degree. Therefore at fixed degree the lower bound is $`\Omega(\lceil h/b\rceil)`$ where the unit cost is necessary even if $`b\gt h`$. The public cut gives the matching upper bound. This measures the support of the imported sums. A single dense equation may be easy to **write** in the original variables even though its derivation is expensive.

## Saving some imports when the degree is allowed to grow

One can improve the individual upper bound at higher degrees, although the constants in the lower bound leave a gap. Work on the deficient first block of $h$ rows. If the public cut has smaller size, the same argument applies there with its actual size. The requested bit fills one colour and the shared pure exclusion sets the displaced edge to zero. All competitors in that colour are zero by the pair equations. The remaining incidences form $h$ sum-one rows against $`h-1`$ columns of capacity one. Leave any $u$ columns without totals and import $`k=h-1-u`$ individual sums, for $`0\le u\le h-1`$.

Use the [coefficient comparison](how-deep-binary-counters-must-be-on-the-signed-choice-pins.md) without introducing any extension names. Consider the array of elementary symmetric polynomials in all remaining incidence variables through index $`u+1`$. On the left its coefficient at $j$ is $`\binom hj`$, because repeated rows vanish and each distinct row sum can be replaced by one. On the right put $`e_\ell`$ for the elementary symmetric polynomial in the $u$ remaining unpaid column sums and $`e_0=1`$. The same coefficient gives

```math
\binom hj=\sum_{\ell=0}^j\binom{k}{j-\ell} e_\ell .
```

Here $`e_{u+1}=0`$. Inductively the coefficient of $`e_j`$ is one, so Vandermonde's identity forces $`e_j=\binom{h-k}{j}`$. At $`j=u+1`$ this yields a contradiction over every field.

Every repeated-row monomial is removed by a pair multiple of degree at most $j$. For each choice of distinct rows expand their sums and replace paid factors one at a time. Each replacement is a sum-one equation times at most $`j-1`$ other variables after distributing. Hence the total cap is $`\max(2,u+1)`$ with free pair equations and a unit pin. Charge three for the padded pin and four if colour pairs must be derived from the majority clauses. For fixed $u$ this comparison has polynomial size, for instance $`h^{O(u+1)}`$ by direct expansion. For growing $u$ this is only a degree bound. A surplus block with too few incidences for its possible colours does not give this same saving.

## Checks of the restriction and coefficient steps

The [Python check](../experiments/importing_individual_totals_on_a_signed_cubic_colour_pin.py) uses 15 two-element subsets of six points against the 15 partitions into three pairs. Incidence means membership in the partition. After the designated deletion the minimum unique-neighbour counts on sets of sizes one through three are 2, 3 and 4. This gives $`r=3,\delta=4/3`$. We take $`\nu=1/4`$ for a finite restriction test. Such a small bound on $r$ does not prove a numerical degree separation.

For every $W$ of up to three of the fourteen surviving holes, exhaust the possible small sets, use a maximum matching maximizing coverage of $S$, and check the residual expansion inequality directly. With requests 1 and 2 the first permutation alone retires pigeons 11 and 13 and isolates pigeon zero. The matched closure instead retains assignments $`0\mapsto2`$ and $`10\mapsto1`$. The table includes the number of cases in which more pigeons must be assigned by this particular procedure than there are supplied holes.

| Requested holes | Sets | Nonempty closure | Additional assignments |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 |
| 1 | 14 | 0 | 0 |
| 2 | 91 | 3 | 0 |
| 3 | 364 | 60 | 8 |

For each of these 470 sets the check validates every pure and required colour equation at five possible skipped locations in the second block. The first four alone cover every request set of total size at most three. It then checks all 3,604 clauses at one skip per set on both signed shuffles, for 3,387,760 literal comparisons. The cut and actual word checks on both signs give the following sufficient counts before the coefficient saving.

| Block size | Previous cuts | Revised cuts | Revised pinned clauses | Two requests |
| ---: | --- | --- | ---: | --- |
| 5 | 3 and 5 | 5 and 5 | 1,204 | −715 and 594 |
| 15 | 3 and 15 | 15 and 15 | 3,604 | 261 and −18 |
| 30 | 3 and 30 | 30 and 30 | 7,204 | −405 and 1,329 |

The [integer coefficient replay](../experiments/comparing_the_unimported_coefficients_of_a_signed_colour_cut.py) recovers the deficient side directly. At size five it checks all choices of up to three unpaid columns. At size fifteen it checks one selection per sign with zero, one and two unpaid columns. For two unpaid columns the degree-three check uses 10,757 and 10,395 individual substitutions of a paid sum times a monomial. This counts those replacements alone.

[Lean](../lean/PayingForImportedHoleRows.lean) checks the boundary estimate for the actual retired holes. The declarations `PayingForImportedHoleRows.price`, `unionBound` and `preserved` use rational rates with a common denominator. The calculation counts holes and pigeons by lists. Apply it to lists without repetitions for sets. It assumes the small-set and maximality inequalities for each tested extension and the inclusion of used holes in the allowed neighbourhood. It does not formalize the matching algorithm or polynomial calculus transfer. All three report `propext` and `Quot.sound` with `lean --trust=0 -DwarningAsError=true PayingForImportedHoleRows.lean` at 4.19.0 in a clean `lean/` archive. Both Python files passed from signed archives.

The charged resource is the number and support of the permitted extra rows in one ordinary proof. The result leaves unrestricted proof systems and general witness search open.
