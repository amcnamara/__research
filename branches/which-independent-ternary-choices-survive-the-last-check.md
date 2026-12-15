# Which independent ternary choices survive the last check

[Public search](../experiments/looking_for_a_visible_kernel_in_one_ternary_basis.py) · [The signed choices](../experiments/checking_both_bases_at_the_same_ternary_request.py) · [Direct checks](../experiments/test_the_two_ternary_bases_against_shifted_tables.py) · [Lean](../lean/MinimumChangesInATernaryBasis.lean)

**Result.** Every extendible nonforced external colour on a connected unbalanced ternary square chart has a completion by independent line choices at all but one cell and a successful last check. With a centre and a noncentral request some successful choice differs at a single cell from some full unpinned basis. Finding the right basis is a separate problem. On a 900-clause input each of ten deterministic trials omitting one cell fails, although 132 other bases are one step from a hit. A search through at most three connected changes constructs a checked word on that example and on the entire growing three-sheet family. A complete search on the complementary charts certifies the exclusion on both 720-clause signs.

## Why a basis can be enough

Use the [two planes per square](one-ternary-equation-per-square-in-a-signed-cover.md) over $`\mathbb F_3`$, on a graph with $n$ cells and $`2n`$ arcs, one variable per arc. The pin specifies the colour on an arc between cells. The conservation equations have rank $n$ by imbalance. The [connected rank theorem](choosing-ternary-square-readings-across-two-edge-cuts.md) and matroid intersection select one line equation per cell independently on the homogeneous conservation kernel. Write the residuals of these chosen equations as the vector $z$. This is a system of affine coordinates on the conservation space. The opposite residuals and the pin then have the form

```math
w=Az+b,\qquad z_iw_i=0\quad(1\le i\le n),\qquad cz+d=0 .
```

Thus an orientation specifies which residual is to vanish at each cell. A change at $i$ means requiring $`w_i=0`$ instead of $`z_i=0`$.

Suppose an orientation works. Among all such orientations choose one changing the fewest cells from this basis. Every solution has $`z_i\ne0`$ at every changed cell, or we could undo that change. If there were two solutions, their affine line would vary in at least one of the changed coordinates. It would attain zero there, a contradiction. Over the ternary field the third point is just the negative of their sum.

Consequently the chosen equations have full rank on the kernel *after* prescribing the reading. If the pin was unforced, that kernel has dimension $`n-1`$. Keep $`n-1`$ independent equations and check the remaining one on the unique solution. This is an existence theorem. The [proper-set lemma](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md) on a four-edge-connected drawing supplies independent choices for every particular omission, with no guarantee about the last check. Our existence argument only needed a basis before pinning.

## The two response matrices

The two alternative linear forms on increments at a cell are the input difference and the output difference, up to signs. Conservation makes the pair sums equal. The identity

```math
(u-v)^2=2(u^2+v^2)-(u+v)^2
```

shows that the total of squared input differences equals that of squared output differences, since both ends of every arc have equal squared increments. Put $`D_{ii}=1`$ for a chosen input form and $`D_{ii}=-1`$ for a chosen output form, with all other entries zero. By polarization on the homogeneous kernel,

```math
A^\top D A=D,\qquad A^{-1}=D A^\top D.
```

Thus the opposite choice is itself an unpinned basis. This extends the [uniform response computation](following-opposite-pairs-to-a-prescribed-ternary-witness.md#why-the-line-test-misses) to an arbitrary basis, including ones with choices on both sides.

First assume a centre exists, so $`b=0`$, and it misses the request, so $`d\ne0`$. For changes on $S$, set the other coordinates to zero and write $`M=A[S,S]`$. At a minimum-change hit,

```math
\dim\ker M=1,\qquad c_S\ \text{is nonzero on}\ \ker M .
```

Indeed the pin rescales the kernel to the unique solution above. Conversely these two conditions suffice by scaling. The kernel vector has full support at a minimum-change hit. The adjugate of $M$ has rank one, has that vector as its column direction, and therefore has some nonzero diagonal entry. This also holds for order one with empty minor one. Deleting that index leaves a nonsingular principal submatrix. Hence **some full unpinned basis has a successful single change**. It need not be the first basis returned by the exchange procedure.

Complementary principal blocks have equal nullity. The map $`z\mapsto Az`$ takes the vectors supported on $S$ with image supported on its complement bijectively to the analogous space for $`A^{-1}`$ on the complement. The signed transpose identity then gives the claim. The pin may distinguish the two directions.

## How many changes must be searched

Build the undirected graph on indices joining distinct $i,j$ when $`A_{ij}\ne0`$ or $`A_{ji}\ne0`$. Inverting the response preserves this graph. Retain the union of components touching the support of $c$, of size $m$. These components are the same in both bases, since each diagonal block of the response is invertible and the pin row in the other coordinates is $`cA^{-1}`$. Inactive components can always take all the reference equations.

On the retained set, the supports of $z$ and $w$ are disjoint. If there is a solution, one of them therefore uses at most $`\lfloor m/2\rfloor`$ coordinates. Make it the reference residual, set the inactive reference residuals to zero, and minimize the set of changes within this support. A connected component of the changed set has no interaction with any other changed component. Dropping it amounts to setting its reference coordinates to zero, leaving all other changed rows intact. Hence every component contributes a nonzero amount to the pin.

* For $`b=0`$, any one of these components suffices, after rescaling. Enumerate connected sets touching the pin row. Test principal corank one and the rank increase after appending the pin row.
* For affine shifts, first check the two basis origins. Relative to either origin let the required contribution be $`t=-d\ne0`$. A contribution of $t$ suffices alone. Otherwise all nonzero contributions are $`-t`$, and any two suffice. For a minimal change set, each component is uniquely determined even when given just its own contribution. A second local solution would give a second solution with the same changed rows and the same global pin. Search the same connected sets, testing the affine system for either contribution with full column rank and consistency. Store opposite contributions and accept a pair on disjoint sets with no edge between them. Their contributions add because unchanged coordinates are zero. A change set accepted by this test can have ties. Every hit is lifted by solving the indicated orientation with the pin and checking the actual clauses.

The reader adds adjacent vertices to enumerate the connected sets, deduplicating by their masks. At size cap $k$ it is deterministic polynomial time for fixed $k$, with at most $`2\sum_{j=1}^k\binom mj`$ candidates, pair comparisons and polynomial linear algebra. A graph of maximum degree $`\Delta`$ also gives a bound $`2m(1+\Delta)^{2k}`$ by recording walks around spanning trees of the sets. Thus bounded degree of this response graph permits logarithmic cap. It is the response graph that matters here, even though the original square graph always has degree four. The half-size cap is exact for decision and can be exponential. Below it, failure of the trials alone returns no answer. The supplied implementation starts from printed clauses and a requested rare literal. It recognizes the square chart, checks the conservation rank, obtains a basis and uses both directions. It can decline outside that interface.

## The obstruction to choosing by rank alone

The [direct comparison](../experiments/checking_both_bases_at_the_same_ternary_request.py) starts with the [two actual trials](separating-two-arcs-with-one-transitive-diamond.md) and their recovered coordinates. In the table, full means an unpinned basis. Useful means a full basis with at least one neighbouring orientation that meets the pin. Both means successful orientations whose coordinatewise opposite also works. These are counts of orientations in *each* signing.

| Clauses | Request | Full | Useful | Successful | Both |
|---:|---|---:|---:|---:|---:|
| 900 | $`-240,490`$ | 646 | 132 | 25 | 0 |
| 720 | $`-31,-204`$ | 150 | 0 | 0 | 0 |
| 990 | $`-366,-572`$ | 1,468 | 728 | 234 | 60 |
| 1,080 ring | $`-497,-363`$ | 1,026 | 546 | 181 | 54 |

At 900 clauses all 25 hits have principal corank one. Relative to the first basis the numbers at weights three through seven are $`3,6,7,6,3`$. Another 335 corank-one choices and all 18 corank-two choices fail. At 720 clauses the 98 corank-one and eight corank-two choices all fail. This is a direct exclusion on top of the prior checks by six-terminal pieces and [successive probes](choosing-ternary-lines-without-listing-the-square-covers.md). At 990 clauses every hit has corank one. On all six signs, omitting each possible position in turn, the deterministic independent representatives in the old exchange order attain full pinned rank but fail both choices at the omitted cell. The 1,080 ring also has 18 successful choices of corank two and one of corank three.

There is a separate obstruction to using a Pfaffian support directly. In [Geelen and coauthors, Section 2](https://www.math.uwaterloo.ca/~jfgeelen/Publications/deltamatroidparity.pdf#page=4), the nonsingular principal sets of a skew-symmetric matrix, even after a fixed symmetric difference, satisfy symmetric exchange. For feasible sets $X,Y$ and any $`i\in X\triangle Y`$, toggling $i$ and some $`j\in X\triangle Y`$ in $X$ must be feasible, with a single toggle when $`j=i`$. The 900-clause first sign contradicts this directly, using zero-based positions in the recovered chart.

* For full bases take $`X=\{0\},Y=\{0,5,6,7\},i=6`$.
* For successful choices take $`X=\{3,5,7\},Y=\{0,1,3,4,5,7\},i=1`$.

Neither set family admits that particular principal support representation. This test leaves more general reductions with auxiliary variables open. The [short rainbow cycle theorem](https://arxiv.org/pdf/1806.00825#page=2) concerns a graph and does not supply a ternary dependency with the specified pin.

There is a clean identity for a tempting determinant convolution. Put $`F=\det(I-XA)`$ for diagonal indeterminates $X$. Jacobi's complementary minor identity and the signed transpose formula give $`\det A[S^c,S^c]=\det(A)\det A[S,S]`$. Thus the coefficient of the product of all indeterminates in $`F^2`$ equals $`(-1)^n\det(A)`$ times the number of full orientations, computed modulo three. It also equals the permanent of $A$. Indeed modulo squares of individual indeterminates, $`F^3=1`$ in characteristic three, so $`F^2=1/F`$. This is the squarefree case of [MacMahon's master theorem, Lemma 4.1 and Theorem 4.2](https://pure.tue.nl/ws/files/4440488/699493.pdf#page=9). Directly, multiply $F$ by the generating function of principal permanents. Each nonempty permutation term cancels by assigning each cycle to either factor with opposite signs. The unmodified convolution has no dependence on the pin.

## Growing checks and what they cost

### Three changes suffice on all three-sheet examples

Use the [local response block](following-opposite-pairs-to-a-prescribed-ternary-witness.md#why-the-line-test-misses) at the target position, with the outgoing half-differences $h$ free and incoming half-differences $`q=Qh`$. In the six-entry order used there, take

```math
h=(0,0,1,0,2,2),\qquad q=(0,1,0,1,0,0)
```

at that position, and set $h$ zero elsewhere. The displayed response is the zero-displacement block times $h$. Other positions may have nonzero response, but every coordinate satisfies $`h_iq_i=0`$. At that position the other input to the first cell on the second side is zero, since it comes from the next position, outside the dependence range back from the target. The first input equals twice its half-difference, hence $`2\ne0`$. This input is precisely the requested output from the first side. Scale to hit either nonzero reading. The earlier proof excludes two changes from either uniform choice, so three is sharp.

The algorithm does not need the sheet names. The uniform choices are both bases, so the initial greedy scan in the public chart picks one in full. Interchanging the two shores of the connected bipartite graph reverses all cells together. The three-coordinate support is connected and sees the pin by minimality. The [original opposite-pair method](following-opposite-pairs-to-a-prescribed-ternary-witness.md) already solves these families by a trail. This is a different bounded-change certificate on the same inputs. The received words at 3,780, 15,120, 23,760 and 54,000 clauses each needed three changes, with 2,525 candidates on each largest signing.

### Random orientation need not reach a witness

In the [reflected ring](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md#forcing-all-three-costs-on-one-pin) write $k$ for the number of four-cell blocks. Use the difference $D$ across a block as defined there and let $Y$ be the increment from its left reverse reading to its right reverse reading. After subtracting the left reverse reading, the sixteen local orientations have the following table. This time count orientations rather than points.

| Number | Permitted $`(D,Y)`$ | Additional internal dimension |
|---:|---|---:|
| 8 | $`D=0`$ | 0 |
| 3 | $`Y=D`$ | 0 |
| 3 | $`Y=-D`$ | 0 |
| 1 | every pair | 0 |
| 1 | only $`(0,0)`$ | 1 |

The [finite check](../experiments/test_the_two_ternary_bases_against_shifted_tables.py) enumerates this table. Globally $D$ is common, the opening reverse reading is zero and the increments must sum to zero. For full rank, discard the last type. If any block forces $`D=0`$, exactly one may leave a free increment and the rest must be of the two slope types. If none forces $`D=0`$, all must be of slope type with nonzero slope sum. Hence the number of full bases is

```math
8k6^{k-1}+\frac{2}{3}\bigl(6^k-(-3)^k\bigr).
```

Here the counts of the three slope sums come from the walk of length $k$ on the three residues, with three choices of either nonzero step. The requested nonzero difference excludes all but seven local orientations per block, so at most $`7^k`$ of $`16^k`$ orientations can meet it. Even trying every correction of fixed Hamming radius around a uniform random orientation succeeds with exponentially small probability. This does **not** bound a sampler drawing only full bases or the [one-piece replacement](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md).

### Original signs and proof scope

At 900 clauses the two actual words were obtained in 129 and 121 candidates. The exact 720 exclusions used size four. With cap three they remained undecided. At 1,440 clauses the [earlier feasible requests](choosing-ternary-square-readings-across-two-edge-cuts.md) took one change on both signs. In the 1,260, 2,070 and 6,930 exclusion tests just five coordinates were active in each recovered chart, giving complete decisions at size two without extracting any graph cut.

Shifting the 20 link maps in the 900 example as listed in `shifts()` gives actual requests $`-372,-429`$. Both need two separate singleton changes at cap one. The program checks that no single change to either of its two bases suffices. The independent enumeration of all exterior port readings on 32 small shifted systems matched 888 positive and 72 negative pins. The clean archives also passed original probes, both shortened 3,144,952 calls, heavy refusal, parity and the 2,048-assignment host.

Lean 4.19 at trust zero checked uniqueness given the minimality and closure hypotheses, the two opposite contributions and the local ternary arithmetic on the three nonzero coordinates. Only standard axioms were used. The response derivation, search completeness, rank and complexity statements are mathematical arguments above. The minimum-change result does not bound the number of choices to inspect in an arbitrary chart.
