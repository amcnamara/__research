# One affine line for three readings after permuting distant heads

[Construct the lines](../experiments/varying_one_affine_reading_after_permuting_distant_heads.py) · [Physical clauses and rank tests](../experiments/checking_dense_shifts_on_permuted_ternary_stretches.py) · [Lean identities](../lean/AffineLinesOnPermutedHeads.lean)

On the [cycle with short and long links](two-actual-ternary-values-inside-a-full-affine-hull.md) a single extra shift can exclude just one value of a signed request. The affine hull is full even in that example. The following stronger property holds after sufficiently separated changes to the heads.

**Claim.** In the simple single-tour class below, assume at least one changed head position, distance at least seven between consecutive changes, and no cut of size two. Give every wire an arbitrary additive shift over $`\mathbb F_3`$. If the total shift is zero, there is a polynomially constructible list of affine lines of legal assignments whose directions span the homogeneous conservation space. Hence any one linear observation takes **exactly** the values it takes under conservation alone. If nonconstant it takes all three on one line. The origins of the different lines may differ.

For the [two-reversal reader](three-prescribed-ternary-values-without-a-common-centre.md), a prescribed exterior link becomes an observation $`X_e+X_g+X_h`$ after rejoining the heads of the distinct reversed links $g$ and $h$. It is nonzero as a row even if $e$ repeats one of them. The underlying graph is connected and all cuts have even size. A nonzero row of support at most three cannot annihilate the circulation space, since that would make it a vertex potential difference with the boundary of a nonempty proper level set in its support. Consequently the line test supplies all three physical answers. This uses the acquired rejoining, including its additive change to the requested value.

The comparison grants the [homogeneous circuit construction](generating-the-ternary-circulation-space-after-permuting-distant-heads.md) and the consecutive-step result at `136c27401`. Searches for affine flows and signed group connectivity led to [Brewer Castano et al., Theorem 2](https://arxiv.org/pdf/2306.04151#page=2). Its sufficient condition concerns a 3-edge-connected, 2-unbalanced signed graph and group order at least six except seven. Here the order is three, and a local equality of one pair is required as well as a sum. The cycle failure makes testing actual lines necessary for this approach.

## Local coordinates

Each cell has two incoming and two outgoing wires. At the tail of wire $e$ use $`X_e`$, and at its head $`X_e+\delta_e`$. Require equal incoming and outgoing sums, and either two equal incoming readings or two equal outgoing readings. The sum condition alone is conservation. It immediately requires zero total shift.

Pair the two outgoing ends and the two incoming ends at every cell and follow the single tour. Label the outgoing visits in order, with $`p_i`$ the incoming vertex between visits $i$ and $`i+1`$. Write $`a_i,b_i`$ for the two wires going from $i$ to $`p_{i-1},p_i`$ respectively, and for their tail values. Try both tour directions. On the $n$ cells take the $k$ marked positions where $`p_i\ne i+2`$ in cyclic order. Using positive cyclic distances, write

```math
p_{s_j}=s_{Q(j)}+2,\qquad m_j=s_j-s_{j-1}\pmod n,\qquad F(j)=Q(j)+1\pmod k.
```

The map $Q$ is a permutation without fixed points. At distance at least seven the other tour direction has the ordinary step minus one at all but the marked positions, so cannot even pass spacing three. The program may also accept shorter stretches when it verifies the local condition directly. The stretch indexed by $j$ consists of cells $`s_{j-1}+2,\ldots,s_j+1`$. For a calculation on it write $`m=m_j`$ and $`i=s_{j-1}+1+r`$, with $`1\le r\le m`$. Set

```math
B_r=b_i,\quad B_0=u_{j-1},\quad B_m=u_j,\quad u_j=b_{s_j+1},
\qquad \alpha_r=\delta_{a_i},\quad \beta_r=\delta_{b_{i-1}}.
```

The paired wires $`a_i,b_{i-1}`$ enter the next cell if $`r\lt m`$, and the first cell of stretch $`F(j)`$ if $`r=m`$. Define

```math
C_1=0,\quad C_{r+1}=C_r+\alpha_r+\beta_r,\quad
A_r=C_r+\alpha_r-\beta_r,\quad D_{r-1}=C_r,\quad c_j=C_{m+1}.
```

Conservation is equivalent to the following linear parametrization. On the stretch, $`a_i+B_r+B_{r-1}=t_j+C_r`$ for a scalar $`t_j`$. Between stretches require

```math
u_{Q(j)}-u_j=t_{F(j)}-t_j-c_j.
```

Indeed the incoming sum at the next cell is $`t_j+C_{r+1}-B_r`$. Given $t$ and $u$ satisfying the displayed relations, all internal $B$ entries are free under conservation and determine the short wires.

The nonlinear tests at positions $`1\le r\lt m`$ are

```math
B_r-B_{r-1}=t_j+A_r
\quad\text{or}\quad
B_r-B_{r+1}=t_j+D_r.
```

These are respectively the incoming and outgoing equality at the next cell. At each join require the left-looking test at $m$ of stretch $j$ or the right-looking test at zero of stretch $`F(j)`$, each using its own flux. Call these endpoint tests. The local sum and incoming equation are checked by `seam` in Lean.

## Two places for the tests to agree

On a single path, the tests at positions $i$ and $`i+1`$ can point at each other and both hold exactly when

```math
t_j=D_i+A_{i+1},\qquad 0\le i\lt m .
```

Indeed the prescribed differences are opposite. This includes the endpoint tests. When $`m\ge7`$ the four indices $`0,2,4,6`$ give two equal right sides. Lean checks these steps in `common` and `separated`. More generally we only need agreeing indices $`h,\ell`$ with $`h+1\lt\ell`$.

Choose that common flux. **Both endpoint tests can now be met with arbitrary endpoint values.** On positions zero through $`h+1`$ use the right-looking tests through $h$ and then the left-looking test at $`h+1`$. Propagate from $`B_0`$. Independently, on positions $`h+2`$ through $m$, use right-looking tests through $`\ell`$ and left-looking tests thereafter. Propagate from $`B_m`$, changing direction at the agreeing pair. The two tests on a shared jump agree by construction. No test needs the jump between the two pieces.

When the flux is externally determined the following weaker options suffice.

* A path charged only its test at $m$ can use left-looking tests throughout positions one through $m$. This sets $`u_j-u_{j-1}=m t_j+\sum_{i=1}^m A_i`$. To meet only the endpoint test at zero use the right-looking tests from zero through $`m-1`$, setting $`u_j-u_{j-1}=-m t_j-\sum_{i=0}^{m-1}D_i`$.
* A path free of both endpoint obligations allows any split $r$. Fill positions one through $r$ from the left by left-looking tests and the remaining internal positions from the right by right-looking tests.

All fills use fixed choices for the local disjunctions. They vary affinely in the allowed parameters.

## Assigning the joins

Use the earlier [quotient circuits](generating-the-ternary-circulation-space-after-permuting-distant-heads.md#choosing-the-quotient-circuits). Form one vertex $`[j]`$ per orbit of $Q$ with directed edge $j$ from $`[j-1]`$ to $`[j]`$. The cyclic order traverses every edge, so the quotient is connected. The seam equations require

```math
\sum_{j:\,[j-1]=v}t_j-\sum_{j:\,[j]=v}t_j
=\sum_{j:\,[j]=v}c_j .
```

These conditions suffice by integrating around each orbit of $Q$, leaving one additive constant on $u$ per quotient vertex. Their right sides sum to zero. For any prescribed fluxes off a spanning tree, successively solve the balance at a leaf and delete it. This determines every tree flux uniquely.

The old circuit lemma gives a generating set of simple circuits for the homogeneous balances, none an entire orbit of $F$. It applies also to loops and parallel pairs, using the no-two-cut hypothesis in the original graph. Each edge occurs in a generator since the all-ones circulation is nonzero there.

Use either of two configurations.

1. Take a spanning tree, designating any one of its edges $f$ as free.
2. Take one simple generating circuit, designate one of its edges $f$ as free and extend the remaining circuit edges to a spanning tree. Include $f$ as the sole extra edge.

Every path outside the chosen configuration takes the flux from two agreeing jumps and meets both endpoint tests. In the second configuration give $f$ any flux. Solve tree balances as above. There is no full orbit of $F$ inside the configuration. Such an orbit traces a closed trail in the quotient. A tree has no such trail, and a tree plus one edge permits only its unique simple circuit, which was chosen to avoid this case.

Along each run inside the configuration in $F$ order, charge each join to its predecessor, except that from $f$ forward within its run charge the joins to their successors. This leaves $f$ free, and no path takes two charges. If a remaining tree edge has no charge it may still take its test at $m$. Now enforce the one-ended differences on these tree edges. In terms of the additive constants on $u$ these are difference constraints along a forest, so propagation always succeeds. This extra tree step allows arbitrary shifts even when $Q$ has many orbits and the individual fluxes cannot be set independently.

## Why the lines suffice

Every construction below uses a single trit parameter. The varying quantities are obtained by affine operations. Each cell keeps one equality throughout a line.

* Vary the flux on the free chord in configuration two. The direction of the flux vector is the simple circuit vector normalized at that chord, since the remaining off-tree entries are fixed. Take at least one such line per generator.
* In configuration one vary the difference of the two tree component constants across the free edge. These directions have zero flux. Repeating for every edge of one fixed spanning tree spans all differences of the orbit constants. Translating every wire of one word supplies the common constant too. If there is just one quotient vertex only this translation is needed.
* For each stretch choose configuration two with that stretch free. Hold the flux parameter at $`D_i+A_{i+1}`$ for any adjacent internal pair $`i,i+1`$. Set $`B_i=x`$ and $`B_{i+1}=x+t_j+A_{i+1}`$. The tests at the two positions agree, and all other internal positions can be filled from the endpoint on their side of the pair independently of $x$. In internal coordinates the direction has ones just on this pair.
* In the same configuration vary the free flux itself, comparing split positions zero, one and two while integrating every other variable identically. Between consecutive splits only one internal entry changes. For the direction vectors, the fills from the left and right have increments $1$ and $`-1`$ as the index increases, since the free flux has slope one. Thus their discrepancies at positions one and two differ by $2$. At least one is nonzero, as checked by `independent`. The span therefore contains one unit coordinate on this path.

Adjacent pairs together with one unit generate every internal coordinate, by successive subtraction. The three levels of directions now generate all homogeneous solutions. The subtraction is used to prove rank. To actually answer a request, scan the emitted lines. A nonzero slope gives an immediate hit by `reach`. If every slope vanishes, the target must equal the reading on any one word. This proves the exact yes and no decisions for a single linear observation.

The implementation extends a circuit to a tree again for an edge only when it still needs the internal generators for that edge. There are $`O(n)`$ such choices and lines. The simple implementations of circuit generation and repeated tree construction cost at most $`O(n^3)`$ field and indexing operations, with a further linear scan of the coefficient list per line if uncompressed. The program also tries reversing all arcs, negating the shifts and moving the tail readings to the former heads. This is bijective and adds the known shift sum weighted by the observation. It declines outside the checked charts. The complexity of acquiring the square drawing and rejoining the two reversed links belongs to the earlier reader.

## Signed comparison and limits

Use the [strict grid construction and cut check](generating-the-ternary-circulation-space-after-permuting-distant-heads.md#cuts-and-the-switching-minimum) with $`k=d^2`$, $`Q(j)=j+d-1`$ and every stretch of length eight, for $`d\ge3`$. The earlier positive cut argument applies verbatim. A path square still costs two internal edges only at an isolated end, and any subset of $`r\ge2`$ positions in one path still induces at most $`2r-3`$ edges. For the first fact, the cut size is the number of transitions in the membership string plus the number of transitions in the adjacent-change string. The inter-stretch links are unchanged. Thus only singleton cuts cost four, and contracting paths still gives a grid minor of order $d$. Interchanging heads at the same tail only permutes the two names there.

Name $`b_i=2i`$ and $`a_i=2i+1`$. Interchange the heads of wires 6 and 7 and reverse their signs. Request $`b_2`$ on the actual literals with indices 37, 40 and 43. One test puts a unit shift only on $`b_{3+r}`$ where $`1\le r\le3`$ and $`r\equiv 2n-1\pmod3`$. The other shifts every ordinary wire, even indices by two and odd ones by one. The reader receives only clauses and a literal. It checks each returned assignment against every original clause.

At order three, undoing the distant permutation in the sparse test gives the ordinary cycle. Its [exact flux check](two-actual-ternary-values-inside-a-full-affine-hull.md#decision-by-differences) rejects the first literal in each signed triple and verifies the other two. With the distant permutation all three choices pass in both shift patterns. At this size the width-ten reader declines all twelve requests, and the earlier [basis procedure](../experiments/looking_for_a_visible_kernel_in_one_ternary_basis.py) already finds separate words for all twelve in at most two changes.

| Grid order | Clauses | Seed 37 | Seed 38 |
| ---: | ---: | --- | --- |
| 3 | 6,480 | $`-2496,-826,3450`$ | $`1052,423,-3400`$ |
| 4 | 11,520 | $`740,-6508,-2467`$ | $`-2338,-6197,-3648`$ |
| 6 | 25,920 | $`-10554,-15269,5364`$ | $`4848,-1953,996`$ |
| 9 | 58,320 | $`27997,30222,-24675`$ | $`10989,-31043,32807`$ |

For each row, sign and shift pattern the same line works for all three requests. Tests also check the other two forced literals fail under the returned primary word. On all derangements of three through seven marks, one random length vector with entries seven through ten and one dense total-zero shift vector were sampled per permutation. All 675 accepted charts attained rank $`n+1`$ with every reported line checked. Another 1,499 charts were outside the graph tests. A conserved row and a nonzero total shift check the negative decisions. Reproduce at `1994db1b8`.

```sh
PYTHONPATH=experiments python3.14 -B experiments/checking_dense_shifts_on_permuted_ternary_stretches.py
(cd lean && lean -t 0 AffineLinesOnPermutedHeads.lean)
```

Seven is sufficient for the local argument. With six positions the preferred fluxes can be $`0,0,1,1,2,2`$ along each stretch. Set $`\alpha_i=-v_i,\beta_i=v_i`$ with these successive entries $`v_i`$. Both chart directions decline on the order-three test, yet all tail readings zero already work. The necessity of the length bound for the theorem is open. The single-observation result leaves joint requests, internal option indicators and unrestricted satisfiability unresolved.
