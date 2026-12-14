# Sparse projector seeds need a linear number of sites on a connected native source

On an infinite family of satisfiable signed ternary NAE sources with $b$ blocks, the word from any real combination of $k$ columns of the public four-face projector loses at least $2(b-k)$ of the $16b$ original clauses, for $`k\le b`$. The seed locations and coefficients may depend on every input clause. This applies to sign rounding with nonzero coordinates; a fixed site switching also defeats a common tie sign at zero. The signed comparison graph stays connected after deleting any one site. There are just two perfect words, and passing them through the shared sites is essential. An input-driven algorithm using the relative signs forced by small subinstances recovers a perfect word on the same family.

## An exact two-dimensional response

Use the following block on eight sites with left port 2 and right port 6:
```math
\begin{array}{rrrr}
(1,-3,6)&(3,-4,5)&(4,7,-8)&(-4,5,8)\\[0pt]
(1,2,-7)&(1,-5,7)&(1,-3,5)&(2,5,-7)\\[0pt]
(-2,4,7)&(2,5,-6)&(-3,5,7)&(2,-3,7)\\[0pt]
(-1,4,7)&(-1,3,4)&(-5,6,7)&(1,2,-4).
\end{array}
```
Let $`C_0`$ be its signed row matrix and $`M_0=I+C_0^\top C_0`$. Multiplication by $`M_0`$ verifies the two integer columns
```math
\begin{split}
 v&=(-23249,154575,20855,25083,-17060,35843,21187,29471),\\[0pt]
 w&=(-23016,35843,39926,15045,59278,269373,-7982,-12390)
\end{split}
```
give $`852169e_2,852169e_6`$, respectively. The signs of every nonzero vector in their span violate at least two rows, including either choice at any zero entry. This finite claim has an exact test: up to global reversal test $w$, and $v+t w$ at the eight rational breakpoints $`-v_i/w_i`$, the seven open intervals between them, and the two unbounded intervals. At a breakpoint test both signs at the vanishing site. The [exact checker](../experiments/sparse_projector_seeds_on_a_native_ring.py) also enumerates all 256 sign tuples. Only the two constant words satisfy the block. Both facts refer to the original printed rows.

## From local response to a seed lower bound

For $`b\ge3`$, identify the right port of each block with the left port of the next, cyclically. There are $7b$ old sites and $16b$ distinct rows with bounded occurrence. The two constant words pass. Conversely every block must be constant in a perfect word, and the shared ports synchronize the constants. The nonzero off-diagonal graph of $`C_0^\top C_0`$ is connected after deleting each individual site (eight small connectivity checks). Distinct blocks share at most one site, so no pair coefficients cancel across blocks. Removing a shared port leaves a path around the other side of the ring, and removing an interior site leaves its block connected. The full comparison graph therefore has no cut vertex.

For the signed incidence $C$ of the ring form $`B=[C\mid I]`$ and $`P_B=\mathop{\mathrm{proj}}\nolimits\ker B`$. For a seed $`(a_{\rm old},a_{\rm private})`$, the original coordinates $u$ of its projection solve
```math
               (I+C^\top C)u=a_{\rm old}-C^\top a_{\rm private}.
```
One seed coordinate contributes to the right-hand side on the *interior* of at most one block. A shared-port coordinate contributes to none. In any untouched block all six interior equations are exactly the corresponding rows of $`M_0 u_{\rm block}=0`$, with its two port values still included as variables. Thus $`M_0u_{\rm block}`$ is supported on the two ports and $`u_{\rm block}\in\mathop{\mathrm{span}}\nolimits(v,w)`$. Even if the coefficients depend on all clauses, each nonzero untouched block loses at least two rows on rounding.

For a stronger threshold test switch each block by $g=(-1,-1,+1,+1,-1,-1,+1,-1)$. Its two port switches agree. Allow each untouched block to choose an arbitrary real threshold, even with both port coefficients known. Undoing the switch, the rounded signs on it come from $`a v_i+b w_i+c g_i`$. The eight normals $`(v_i,w_i,g_i)`$ have every three-row determinant nonzero (minimum absolute value $11930366$). The open sign cones in three dimensions are pointed; each has an extreme ray cut out by two planes. Test the two orientations of each pairwise cross product and all four sign choices on its two vanishing coordinates. This enumerates all 58 chambers and also covers arbitrary ties at any nonzero coefficient triple. Only six chambers have loss two, and every other chamber loses more. If all three coefficients vanish, one common tie sign gives ten failures in the switched block. Thus the lower bound survives arbitrary blockwise scalar thresholds under this tie convention. Input-dependent completion of an entirely zero block can instead use its clauses.

Summing over the at least $b-k$ untouched blocks gives $`V\ge2(b-k)`$. In particular, loss fraction $`\lt g_0<1/8`$ requires $`k>(1-8g_0)b`$. The obstruction limits the final support of the seed and permits every private site to be optimized after old-site rounding.

The regular construction has projector $`P_U\otimes P_B`$ on a known scalar minority shift. Any $k$-sparse seed there induces, separately in each layer, a combination of at most $k$ base columns. Each layer's source failures cost at least as many failed internal faces under every private completion. Hence the obstruction survives regularization, with the row-count conversion in the regular proof. The four columns that suffice on the earlier six-site control give no uniform guarantee. [Regular transfer and four-column positive control](regular-native-minority-kernel.md)

## An operation that recovers the same word

On this family enumerate connected sets of eight old sites in the clause incidence structure (equivalently in the primal graph). For each, enumerate its 256 assignments on all source rows contained in those sites. When exactly one complementary pair of words passes, record its relative signs as binary equations. All systems of relative signs so obtained are necessary for a perfect global word. Each real block appears among the sets, and no external row is entirely in its eight sites. Its two passing patterns fix every relative sign in it. The union fixes the ring up to its global flip. Propagate once and verify the original clauses. At fixed maximum occurrence the number of connected eight-site sets per root is bounded by a constant. This algorithm also works under arbitrary renaming and switching. The relative-sign propagation is elementary; its significance here is the measured separation from any sublinear global projector seed on the same connected input. A general SAT constructor must still find compatible signs when such bounded rigid regions and small separators are absent.
