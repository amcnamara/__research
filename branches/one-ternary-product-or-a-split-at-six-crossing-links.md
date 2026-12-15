# One ternary product or a split at six crossing links

December 15, 2026. Family 947.

**Decision.** A false reading on the [720-clause control](separating-two-arcs-with-one-transitive-diamond.md#signed-tests) survives full cubic polynomial calculus on the boundary products. Split at any cell and both cubic children fail. Keeping the interior colour names already gives a cubic refutation at the root. Just **one** additional product also suffices on the boundary, at exactly two of the eight positions. All of these conclusions survive replacing each cell by an arbitrarily long series. A public scan finds a successful product and the one live reading on the same link. There is already a direct central word on this input.

[Signed trials and degree checks](../experiments/closing_the_ternary_series_with_the_original_square_names.py) · [The two tables](../experiments/separating_two_sets_of_forty_five_ternary_readings.py) · [One live reading](../experiments/reading_the_only_live_option_at_the_six_ternary_terminals.py) · [Formal products](../lean/VirtualSquareInATernarySeries.lean).

## The printed trial

Take the [eight-cell instance](../experiments/separating_two_arcs_by_a_centred_ternary_change.py) called `MISS`. In generation coordinates output $j$ arrives at the input whose list entry is $j$, with the following list indexed from zero.

```math
(3,10,15,5,14,8,12,0,11,2,6,13,9,4,1,7).
```

Ports $`2i,2i+1`$ belong to cell $i$. In centred coordinates all transfers are identity except the first arrival, a negation. Denote that link by $g$ and link 11 by $e$. The demand is for a nonzero value on $e$. Unexpanded, this is the signed literal `K[100]` on the original files. The cut after cells $`\{0,3,5,6\}`$ has links $`\{1,3,4,7,9,11\}`$. Both shores will grow. This numbering specifies examples and proof substitutions. The reader receives signed clauses and the literal.

Use [public square recovery](when-two-square-partitions-give-different-ternary-choices.md). The local chart over $`\mathbb F_3`$ subtracts $`(0,1,0,2)`$ from raw readings $`(x,y,z,t)`$ to give $`(X,Y,Z,T)`$. With the indicated sign convention put

```math
p=X-Y,\quad q=Z-T,\quad
(X,Y,Z,T)=(h-p,h+p,h-q,h+q).
```

The equations are conservation $`X+Y=Z+T`$, the product $pq=0$, the connecting affine equations and field equations $`u^3=u`$. Each permitted tuple lifts uniquely inside a cell. A split tries $p=0$ and $q=0$ separately.

Replace each cell by $`k\ge1`$ consecutive copies. Between copies add $`(1,-1)`$ to the two centred outputs to get the next inputs. Thus the mean stays $h$ and $`p_{i+1}=q_i-1`$ within a path. Write $p,q$ for the first input difference and last output difference. By the [formal chain lemma](choosing-ternary-lines-without-listing-the-square-covers.md#why-length-adds-no-degree), $pq=0$ follows at cap three. In fact $`p_iq_j=0`$ for every $`i\le j`$. Conversely if $p=0$ set every intermediate difference $`q_i=1`$ and if $q=0$ set each $`q_i=0`$. Either setting works in case of a tie. Hence the six-link images stay fixed, although the multiplicities need not.

## What each side can certify

First sum the conservation equations. Only the single reversal remains, giving $2g=0$. Fix $g=0$ and now treat the two sides of that wire identically. On incidence indicators the affine reading zero fixes the corresponding option by multiplying with the nonzero option indicators and using exclusions. The [positive gauge](../experiments/choosing_a_signed_arc_with_one_condition_on_six_terminals.py) recovers these coordinates from the signed chart. The table test scans four-cell shores with both distinguished links crossing.

The following counts use each **original** shore. With $g=0$ each has 63 solutions with 45 different boundary tuples. The 23 shared tuples all have $e=0$. With one nonzero value also fixed on $e$ the images are disjoint sets of size eleven, with sixteen completions per side. The signed calculation uses the actual option numbers and induced permutations even at a receiving half-edge. It checks the following quotient dimensions after full degree-three closure. Each pair lists the dimension through degree three, then the dimension retained by the subspace through two.

| Local equations | Only the reversal fixed | Both readings fixed |
|---|---:|---:|
| Native exact-one indicators | 63, 63 | 16, 16 |
| Affine slope and offset at each cubic vertex | 88, 46 | 16, 16 |

In each equal-dimension entry the program extracts that many points and checks the same rank of evaluations of quadratics. Therefore every polynomial through degree three vanishing on those points belongs to the local proof space. This argument uses the rank check in addition to the number of distinct boundary tuples. It grants [two-terminal elimination](how-far-a-cubic-pair-exclusion-travels-on-ternary-covers.md) but retains all six labels in this calculation.

Here is the exact price of one particular communication between the shores. Seek one boundary polynomial $B$ equal to zero on the first table and to $`e^2`$ on the second, after normalizing $g=0$. Interpolate on the union by solving for all monomial coefficients, testing the previous degree for infeasibility. The two columns concern the same data.

| Required minimum degree | Colour indicators | Scalar readings |
|---|---:|---:|
| Before requesting a nonzero value | 3 | 4 |
| After the request | 2 | 3 |

The constant and two indicators per free link span all three indicators by the total. In the first indicator calculation use the sum of the two noncentral options for $`e^2`$. Each shore can prove its identity at cap three by the preceding rank calculation. Subtract to force the central reading **before** a trial. In the pinned scalar calculation both shores prove their identities on the slope equations and subtraction gives one. These minima apply to the specified single polynomial. They do not price every possible sequence of messages.

## The interior square and its replacement

Let $w$ be the upper left internal reading at its sending end, on the edge translated by one. Define

```math
D=w-h-1+p+q.
```

The other internal sending readings are obtained by the local three-colour sums. In particular the two adjacent ones are $-z-w$ and $-x-w-1$. The last follows using $y$ or $t$. Requiring three distinct colours at each vertex is equivalent here to the four squares

```math
(D+1\pm p)^2=1,\qquad (D-1\pm q)^2=1.
```

Indeed the sum at each vertex is zero and the two selected incident readings must differ. Either order gives the same square. Subtract the two signs for each pair and compare their sums. At cap two this gives

```math
Dp=-p,\quad Dq=q,\quad D^2=p^2+q^2,\quad D=q^2-p^2.
```

Multiplying the first two by $q,p$ respectively gives $pq=0$ at three. Conversely, given $pq=0$, the field equations and the last equality, multiply that equality by $p,q$ and then by $D$ to recover the first three at cap three. For the last multiplication use the already lowered lines for $Dp,Dq$. The squares follow by addition. Thus keeping this one name is equivalent here to adding the single quadratic definition $`D=(q-p)(q+p)`$ to the boundary equations, at caps at least three.

On a path let $`D_i=q_i^2-p_i^2`$. The following expression is affine in the actual readings, since each $`D_i`$ is represented by the corresponding internal colour.

```math
D=\sum_{i=1}^k D_i+\sum_{i=1}^{k-1}(1+q_i).
```

The corrections are exactly $`(q_i-1)^2-q_i^2`$. Hence this affine form represents $`q^2-p^2`$. Together with the recovered endpoint product this gives all four squares at cap three. Recover $`w=h+1-p-q+D`$ and the other three interior readings as above. This supplies the old slope equations by affine substitution on every expanded path. Field equations for affine forms follow by Frobenius.

**All old option indicators can also be represented affinely.** On any actual incidence edge its reading and its square are linear combinations of the three option indicators. The latter agrees with the square of the former at degree two by the pair and Boolean rows. Thus $`h^2+q^2`$, $hp$ and $hq$ have affine representatives from sums and differences of exterior squares. The additional identity needed is

```math
w^2=h^2+q^2+1-h+hp+hq-hD-q.
```

Expand using the three lowered products, $`D=q^2-p^2`$ and $pq=0$. The [formal Lean calculation](../lean/VirtualSquareInATernarySeries.lean) proves the identity before characteristic-three simplification and the cap-three product steps. On each copy the formula now gives an affine representative for $`hD_i`$. Multiply the telescoping identity by $h$ and substitute those representatives. The seam corrections $`h(1+q_i)`$ are affine-representable from the same seam readings and squares. Thus $hD$ and then the virtual $`w^2`$ have affine representatives at cap three. Only the product of the **lowered affine forms** needs to be multiplied or substituted here.

A translation preserves this property. If $u,v$ are two of the three readings at one vertex, their sum with the third is zero and $`(u-v)^2=1`$. The third square is $`2-u^2-v^2`$. This recovers affine representatives for every remaining virtual square. For a reading $u$ and colour $i$ take the representative of $`1-(u-i)^2`$. These affine indicators have total one at each link. Multiplying their defining identities by $u-i$ and using the field equation gives the eigenvalue equations at cap three. Multiplying by another affine indicator now gives the pair exclusions, hence Booleanity by the total. For a fixed colour at a vertex the indicators also sum to one, since the three readings sum to zero and their squares sum to two. Multiply this total by each bit and use invertibility of two to recover all vertex pair exclusions. The definitions commute with ternary affine permutations, whose slopes square to one.

This proves a general one-way transfer for these shifted series. Any slope or native proof on the old cells, with retained link requests, transfers to the same presentation on the expanded cells at cap $`\max(3,d)`$ for old degree $d$. The affine simulation uses [formal polynomial calculus](../lean/AffineSubstitutionInPolynomialCalculus.lean), distributing multiplication across the affine support. The number of terms is polynomial at each fixed cap. [Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) uses bounded unit-coefficient substitutions and Boolean evaluations. The ternary identities and path-length supports above require the explicit calculation. In particular the pre-trial native proof from the two tables transfers without deriving the full expanded tables.

## The degree gap persists

Use formal polynomial calculus, including the field equations only at their actual degrees. After affine elimination the projected eight-cell core has seven free variables. Full cap-three closure leaves dimensions 37 and 26 through degrees three and two. Each of the sixteen single line trials refutes at three and the unsplit root refutes at four. These upper bounds transfer along the path products. Splitting at **any physical cell** suffices. Choosing $`p_i=0`$ forces the previous output difference to be one, hence the previous input difference zero and so on backwards. Choosing $`q_i=0`$ forces the next input difference to be minus one, hence the next output difference zero and so on forwards.

For the lower bound, strengthen the original projected equations by eight Boolean selectors, with one selector $s$ per original cell and rows

```math
s(s-1)=0,\qquad ps=0,\qquad (s-1)q=0.
```

Include the original product $pq=0$ too. The complete cubic space stops at rank 625 of 816. It misses one, with dimensions 191 and 90 through degrees three and two. Set **every** intermediate output difference on a path equal to its selector and use the original mean throughout. The first, last and intermediate products become precisely the displayed rows, or the original product at length one. All substitutions are affine and the other equations are linear identities or field consequences. This proves survival at cap three for every length.

Now allow one extra product $`D=(q-p)(q+p)`$ between the two ends of just one path. For original cells 2 and 3, one on each shore, cubic closure refutes even without selectors. For the other six positions it fails even in their presence. These are eight exact finite tests in each system. The same affine substitutions keep the extra definition, so the classification holds at every length. There is no claim about arbitrary choices of a different product or an unrestricted extension language.

For the native quadratic lower bound the full computation uses the following three small systems. The third also identifies the option names on the two successive bundles of interior bridges with the same transmitting colour.

| Length | Free variables | Quadratic rank | Columns |
|---|---:|---:|---:|
| 1 | 31 | 287 | 528 |
| 2 | 63 | 623 | 2,080 |
| 3 with bridge identifications | 71 | 1,634 | 2,628 |

All miss one. For any greater length send the first and last copies to those in the third system and every interior copy to the one middle copy. Map every bridge to the identified bundle. The two bridge permutations agree, so each local incidence row is an old row or follows by the affine identifications at the same cap. This gives a quadratic lower bound in the sense of survival at degree two. The same survival holds on slopes by the [slope-to-native simulation](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#both-directions-of-the-ternary-change-of-variables).

For the specified false request the exact degrees over $`\mathbb F_3`$ are therefore four on projected boundaries, three on slopes, three on native indicators, and four on the compact signed clauses. For the last step apply the [degree-four entrance and lower bound](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table). There are $`48k`$ edge totals and $`96k`$ vertex-colour totals on $`144k`$ options. Charge the derivation of **both** classes from the $`720k`$ clauses, with the requested bit given as a unit or by four forcing clauses. Each vertex meets each link in at most one option per colour. This is the same local incidence hypothesis even for two arcs between consecutive cells, since those arcs use different endpoint vertices.

## Selection and checks

The signed reader reconstructs the cells and uses the [checked path reduction](choosing-ternary-lines-without-listing-the-square-covers.md#compare-direct-contraction-and-whole-layer-reduction). Within a path the two parallel links have the same direction and distinct tails on the same shore of the expanded bipartite graph. They cannot complete a second four-cycle with one internal edge at each end. The original graph is simple. The path order is visible through the paired links, and the translations and independence are checked on the recovered factors. Equivalently one can follow the paired links directly, keeping the first input and last output factors. An unknown path with no such verified reduction gets no guarantee. The endpoint scan uses at most eight single-product tests per candidate on the false family. The size of a cap-three computation on $n$ variables is polynomial by repeated elimination on $`\binom{n+3}{3}`$ columns. If no product refutes, attempt a word by successive probes and verify all clauses. A missed word by itself is a refusal.

From one signed marker on the tested link the [three-option check](../experiments/reading_the_only_live_option_at_the_six_ternary_terminals.py) recovered the unique reading on both signs. The first successful product cost one to six attempts on the false options. The nonzero trials are equivalent by negating the centred core and swapping the sign of the requested reading. The central reading extends by zero on the core, with the elementary path lift above. The two signs use seeds 37 and 38.

| Clauses | First rejected literals | Unique live literals |
|---|---:|---:|
| 720 | $`-31,-204`$ | $`-373,-406`$ |
| 1,440 | $`-748,-414`$ | $`693,345`$ |
| 2,160 | $`-1292,-326`$ | $`1093,671`$ |
| 5,760 | $`-2290,-1049`$ | $`-1095,-2507`$ |

The [signed growth comparison](../experiments/closing_the_ternary_series_with_the_original_square_names.py) also tested `HIT` at `K[22]` on both 900, 1,800, 2,700 and 7,200 clause files. All yielded checked requested words. The solver did not receive a choice of lines or a six-link cut. Direct contraction to bounded cores remains a shortcut. The proof concerns families with visible series, without a lower bound for finding a witness by other means.

Clean archive runs included the earlier [two-end controls](../experiments/a_missing_pair_in_the_cubic_ternary_space.py). Lean 4.19 at trust zero checked `virtualProducts` and `virtualSquare` with the standard axioms `propext`, `Classical.choice` and `Quot.sound` against mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The ranks, matching of signed coordinates and first-product scan are computations in Python. The path substitutions and extrapolation to all lengths are mathematical arguments. These proof costs do not resolve the class question.
