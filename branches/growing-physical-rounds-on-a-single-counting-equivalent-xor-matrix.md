# Growing physical rounds on one counting-equivalent XOR matrix

For arbitrarily large tripartite matrices $A$ with $m$ proper weight-three rows there are right-hand sides $d$ with the following simultaneous properties.

- The ordinary Atserias–Dawar eight-address, four-corner formulas of $Ax=0$ and $Ax=d$ have exactly the same unsigned clause scopes with multiplicity. They are indistinguishable in old counting logic with $`\Omega(m)`$ variables even at unrestricted quantifier depth. One is perfect and the other has minimum old loss at least $15/128$ of its clauses.
- On specified legal side-thirteen reprints of these same formulas, either original microscopic printer has identical joint $k$-tuple refinement histograms on the pair for $`\Omega(\log\log N)`$ rounds at every fixed $k$, where $N$ counts microscopic clauses. The unconditioned physical means are separated by more than $`2\cdot2^{-26}`$.
- At a sufficiently large absolute width the full old profiles are readable in $`O(\log N)`$ rounds. On the specified common-matrix routing a third-wire mark gives the scalar decision and estimates the energy in the sharp $`\Theta(\log\log N)`$ rounds with zero named reference seeds. A separate four-high-variable argument achieves the same depth on different base matrices. [Common-matrix upper bound](the-round-depth-of-the-common-matrix-physical-energy-gap.md) · [All-profile upper bound](round-bounds-for-the-anonymous-reference-inverter-test.md) · [Four-high-variable pair](logarithmically-growing-neighborhoods-on-opposite-four-corner-prints.md)

The construction uses an occurrence order chosen for each input and a proper half-row-invariant greedy edge order on the reference and the third-shore wire grids. Other wires can use the default coloring. The all-layout theorem about stable width covers these routings. [Legal numbered routing](numbered-decoder-loss-on-the-side-thirteen-lift.md) · [Stable-width theorem](fixed-counting-width-on-every-anonymous-robust-reprint.md)

## Arranging the matrix and its four address classes

Fix $`s=32,\ D=6s^2`$, and take arbitrary growing multiples $b$ of $s^2$. Set
```math
       m=18b^2,\qquad h=m/D=3(b/s)^2,\qquad q=72b .
```
Use $h$ old base sites on each shore $A,B,C$. The $m$ row slots are partitioned into $D$ consecutive layers of size $h$. Each layer gets independent uniform bijections with the $A$ and $B$ shores. Each layer is a union of base batches of $b$ consecutive slots. Third-shore sites are assigned in advance. For each consecutive block of $6s$ base batches take $b/s$ new $C$-sites. In each of those batches give each such site its own run of $s$ slots at the same position. This uses exactly $h$ third-shore sites, each of degree $6s^2=D$. In a base batch any low $A$- or $B$-site occurs at most once.

For row $e$ and $`u,v,r\in\{0,1\}`$, use the copy address
```math
        (r,\ r\oplus u\oplus d_e,\ v)
```
on the charged input and $`(r,r\oplus u,v)`$ on the homogeneous input. Each list exhausts the eight addresses once, and the lifted charge is $`u\oplus v`$ in both lists. Print the four wrong corners in the same order. For each fixed $u,v$ traverse the base batches in order. In one batch print its $b$ lifted equations first at $r=0$, then at $r=1$. A lifted equation takes 36 reference occurrences and six ordinary gate operand occurrences on each of its three selected site copies. This follows directly by counting the positive and negative appearances across its four corners.

A sheet of a batch therefore fills $36b=q/2$ reference positions, with $q$ such paired batches overall. Exchanging $r$ is a half-row translation of the complete reference grid. On a given low site there is only one row in a base batch, and $u,v$ are fixed within that batch. The ordered occurrence lists on the two copies agree by row, $u,v$, gate and module, independent of which $r$ supplies the occurrence. This permits exchanging or preserving the low wire copies at corresponding grid indices.

The $C$-copy at address $v$ sees **both** $`r`$'s in its one wire. Its number of occurrences is $24D=(12s)^2$. In each batch in which it occurs, each $r$ supplies $6s$ consecutive positions. Its nonempty batches fill the rows of the $12s$-square exactly, with $6s$ positions per half. Exchanging $r$ corresponds to an actual half-row translation on this grid as well. Both side lengths are even, so the greedy coloring of edge orbits gives a proper fifteen-port invariant routing. This prices the coordinate action on a single shared wire, including seam fibers fixed by translation. On the side-12 finite control the default third-wire coloring disagrees with the translated color on 334 simple edges. The stated routing hypothesis therefore matters for this proof. [Physical occurrence and color controls](../experiments/check_companion_width_on_one_four_corner_matrix.py)

## Keep a linear old boundary and protect short physical cycles

We first show that the random low matchings have a linear range of unique-neighbor expansion. For $t$ row slots and their $a,b',c$ distinct variable counts on the three shores, an upper bound on the probability that some set of $t$ rows uses at most these specified numbers is
```math
 \binom hc \binom{Dc}{t}\binom ha\binom h{b'}
          (a/h)^t(b'/h)^t .
```
Here one first chooses the third-shore sites and a subset of their $Dc$ slots. In a given low-shore layer, assigning several such slots without replacement makes their probability of all landing in a prescribed subset at most the corresponding power of its density. The two low shores and the layers are independent.

For $`a,b',c\le t`$, each binomial $`\binom hj\le(h/t)^j \exp((1+1/e)t)`$, using $`(t/j)^j\le \exp(t/e)`$, and $`\binom{Dc}{t}\le(eD)^t`$. Summing over all triples with $`a+b'+c\le7t/4`$ gives at most
```math
       [K_D(t/h)^{1/4}]^t
```
for an absolute $`K_D`$ at this fixed degree. Choose $`\alpha>0`$ with $`K_D\alpha^{1/4}<1/2`$. Summing over $`1\le t\le\alpha h`$ gives $o(1)$, by splitting at $`\sqrt h`$. Hence with probability $1-o(1)$, every nonempty set of $`t\le \alpha h`$ rows touches more than $7t/4$ different sites. The number touched exactly once is at least twice the number of sites minus the $3t$ incidences, hence exceeds $t/2$.

For the physical locality proof, form a fixed graph $`H_0`$ with one vertex per original row, one per half-row orbit in the reference, and one per original $C$-site. The four $u,v$ subpackets for a row constitute one row vertex, attached to their $`4\cdot36`$ reference orbits. Attach the row to its $C$-site. The latter represents both fixed-address grids with their available within-grid translations. Their size is constant here. Add the two low matching edges at each row to get $H$. It has maximum degree $`\Delta=\max(D,147)`$ and $O(m)$ vertices. All pure geometry in $`H_0`$ is independent of the random matchings and of $d$.

Let $`g=\lfloor\log_\Delta h/10\rfloor`$. As in the two-sheet proof, the expected number of simple cycles of length at most $g$ using a low edge is $`O(g\Delta^{g+1})`$. Root such a cycle at a low site, reserve its last return port, and expose a simple neighbor path. At most $g$ pairings in a layer have been revealed and the final pairing costs at most $1/(h-g)$. Taking all lengths, starts and neighbor choices gives the bound. By Markov, with probability $1-o(1)$ the total number of low edges on these cycles is $o(m)$, for example at most $`h^{1/3}`$ at sufficiently large size. Fix a matrix having both this property and the linear expansion above.

Set $`d_e=0`$ whenever the $B$-edge of row $e$ belongs to any such short cycle, and choose all the other charges independently and fairly. Every short cycle then has zero sum when $`d_e`$ is placed on the row's $B$-edge and all other edges carry zero. No permutation is changed after proving expansion. Conditional on at most $`h^{1/3}`$ protected rows, every fixed base word sees a fair binomial failure count on the remaining $m-o(m)$ rows. For large $m$ a drop below $15m/32$ requires a downward deviation at least $m/64$ from its free-row mean. Its probability is at most $`\exp(-m/2048)`$. There are $`2^{3h}`$ words, and $`3\log 2/D<1/2048`$ at $D=6144$. Thus a far choice of $d$ exists on this same matrix. On the doubled variables, choosing an independent fair address at every base variable and adding it to the chosen copy value converts the doubled average error to the expected base error. Proper three-site rows ensure the three addresses are independent within each equation. The four-corner ordinary NO therefore has minimum loss at least $15/128$ of its $32m$ clauses.

## Linear old counting width

Here is an explicit local satisfiability certificate for the actual matrix. Let $`s_0=\lfloor\alpha h\rfloor`$ and take $`k\le s_0/4`$. For at most $k$ marked variables $U$, keep all annotated linear consequences $`(\ell,c)`$ obtained by summing at most $`s_0`$ rows with resulting support contained in $U$. Every nonempty witness of $`j\le s_0`$ distinct rows has more than $j/2$ unique variable neighbors, all in its resulting parity support. Thus every witness for this collection uses fewer than $`2|U|`$ rows, apart from the empty witness, and the pair $(0,1)$ never occurs.

The collection is a vector space of annotated consequences. The symmetric difference of two witnessing sets has size at most $`4k\le s_0`$, stays supported in $U$, and hence returns to the same collection. The affine system on $U$ is consistent because its closed consequence space omits $(0,1)$. On enlarging $U$ to $U'$ of size at most $k$, the consequences on $U'$ with coefficient zero on $`U'\setminus U`$ are exactly the old collection on $U$, since both definitions use the same witness budget $`s_0`$. Gaussian elimination now shows that the projection of the allowed assignments on $U'$ is the entire allowed assignment set on $U$. Restrictions and single-site extensions give a strategy for the existential $k$-pebble game on variable pins. Every original equation whose sites are pinned is enforced. If equation vertices are also pin choices, keep their three sites internally, losing at most a factor three.

Atserias and Dawar's Lemma 2 converts this strategy into counting equivalence of the eight-address homogeneous and charged companions. Their four-clause interpretation in Theorem 9 has only a fixed variable cost. Using literal vertices for the two signs or retaining the fixed old port positions also costs a fixed number of coordinates; the local gauge preserves those positions. Since $h=m/D$ and $D$ is fixed, the two old signed formulas have the claimed linear stable counting width. [Atserias and Dawar, Lemma 2 and Theorem 9](https://www.cs.upc.edu/~atserias/papers/definable-inapproximability/definable-inapproximability.pdf)

## Transfer through boundedly many physical rounds

On any radius-$`s'`$ ball of $H$ with $`2s'+1\le g`$, a breadth-first tree supplies exchange bits $`\delta`$ whose differences equal all the edge bits. Every conflicting chord would yield a short closed walk of odd sum, hence a forbidden short nonzero cycle. Map the $r$ label at a row to $`r\oplus\delta_e`$. At an $A$-site the copy exchange is $`\delta_e`$. At a $B$-site it is $`\delta_e\oplus d_e`$. At a $C$-site apply the half-row translation by $`\delta_e`$ inside each of its two grids. Precisely these requirements are enforced by the three incidence edge bits. At a reference hub use the same local half-row action. The packet sign pattern $`u\oplus v`$, gate coordinate and all other ordered local roles are preserved. All occurrence indices and identifications were checked above. This gives the marked native rooted-ball isomorphisms by the literal module argument of the two-sheet proof. The high wire here is preserved by moving inside its grid, so identifying its two address values would give the wrong map.

Delete the two physical anchor representatives while retaining their signed adjacency marks, match rooted balls through radius $`\Omega(\log m)`$ with exact populations, then restore the anchor constants in the counting game. The nesting argument gives identical finite-round tuple histograms through $`\Omega(\log\log N)`$ rounds at fixed width. Both layouts have the same gate inventory and wire pad sizes. The same positive thermal comparison therefore gives separation of the two unconditioned means beyond twice $`2^{-26}`$. Arbitrary renamings and consistent complements transport these statements. The existence proof chooses a far right-hand side; it supplies a refinement lower bound on a restricted family and no general SAT estimator. [Physical game and thermal constants](logarithmically-growing-neighborhoods-on-opposite-four-corner-prints.md) · [Independent anchor calibration](counting-rounds-after-removing-the-two-physical-anchor-literals.md)

## Reproduction

~~~sh
python3.13 -B experiments/check_companion_width_on_one_four_corner_matrix.py
python3.13 -B experiments/check_robust_matching_repairs_on_four_row_lifts.py
~~~

The ordered-geometry checks compare 1,109,376 reference positions and 184,896 third-wire positions. A finite common-matrix instance has 576 ordinary clauses on each side with exactly the same unsigned scopes. One is perfect and the other costs exactly 72 on every word. The local parity tests protect 201 ports, retain 695 free charges and match 1,344 rooted balls. The three actual quotient backgrounds comprise 36,666 vertices, protect 74 charges and leave 178 free. Among their 771,978 row subsets of size at most three, 14 miss the required unique-neighbor inequality. The growing theorem proves this inequality probabilistically at the specified degree. A separate affine consequence test compares 8,192 row supports and 600 exact pin projections. On the complete sign-consistent physical fixture, both exchange choices compare 4,723,200 ordered signed groups, 1,324,224 fiber images and 332,288 sampled native signed clauses across the two original printers. [Matrix and printer adapter](../experiments/companion_width_on_one_four_corner_matrix.py) · [Executable controls](../experiments/check_companion_width_on_one_four_corner_matrix.py)
