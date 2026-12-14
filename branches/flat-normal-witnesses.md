# Finding inputs for three-color flat maps

Let $`f_i:V_i\to\mathbb F_2^2`$ vanish outside an affine flat $`H_i`$ of codimension at least three. On $`H_i`$ its three nonzero color classes have a common point in their affine hulls. All coupled systems $`f^{\oplus t}(x)=d+Lx`$ then have solutions. We give a polynomial search equivalence with one fixed seven-input table, two algorithms for finding actual words under restrictions on the normal coordinates, and an NP-completeness result for a single input pin. The statements allow different explicitly tabulated maps at different sites, with their flats supplied. [Graph moment criterion and GM-FLAT](graph-moment-certificates.md)

## FN-NORMAL. A canonical complementary-support search problem

For an arbitrary binary matrix $B$ of size $`2t\times 3t`$ and an arbitrary $`b\in\mathbb F_2^{2t}`$, find block words $`y_i\in\mathbb F_2^2`$ and $`z_i\in\mathbb F_2^3`$ satisfying

```math
y=b+Bz,\qquad z_i\ne0\ \Longleftrightarrow\ y_i=0\quad(1\le i\le t).
```

This search problem and finding a witness for any positive flat-supported system as above reduce to each other in deterministic polynomial time.

**Selecting the color representatives.** Write $`L_i:V_i\to\mathbb F_2^{2t}`$ for the entire block column, including its own two output rows. At site $i$ choose one actual point $p,q,r$ of colors $01,10,11$, respectively. The affine map $`s_i(u)=a_i+S_i u`$ through those three points has $`a_i=p+q+r`$ and $`S_i=[q+r,\,p+r]`$, where $01$ indexes the first column. The point $`a_i`$ belongs to $`H_i`$ and both columns are tangent to it.

The triples can be chosen to make $`A=I+L\mathop{\mathrm{diag}}\nolimits(S_i)`$ nonsingular. Maintain a nonsingular leading principal submatrix on the first $i-1$ sites. Appending the next two rows and columns yields a Schur complement $`I_2+T S_i`$. Indeed the upper-right block is $`L_{\lt i,i}S_i`$, the lower-left block $`A_{i,\lt i}`$ is already determined, and

```math
T=L_{i,i}+A_{i,\lt i} A_{\lt i,\lt i}^{-1} L_{\lt i,i}.
```

For the empty leading block take $`T=L_{i,i}`$. Choose an odd subset of each color whose point sum is the common affine-hull point $v$. Sum $`\det(I_2+T S_i)`$ in $`\mathbb F_2`$ over their Cartesian product. The constant contributes one and both linear column sums vanish. The bilinear term $`\det(Tq+Tr,Tp+Tr)`$ expands into three cross-color terms and $`\det(Tr,Tr)=0`$. The sum of each cross-color term is $`\det(Tv,Tv)=0`$. Thus the determinant sum is one. In particular at least one actual triple makes the enlarged leading matrix invertible. Testing all triples in each local table and performing binary elimination costs polynomial time.

**Lifting a canonical solution.** Choose at each site a linear injection $`N_i:\mathbb F_2^3\to V_i`$ whose image meets the tangent space of $`H_i`$ only at zero. Write $`N=\mathop{\mathrm{diag}}\nolimits(N_i)`$, and stack the $`a_i`$ in $a$. Set

```math
b=A^{-1}(d+La),\qquad B=A^{-1}LN,\qquad x_i=s_i(y_i)+N_i z_i.
```

A nonzero $`y_i`$ forces $`z_i=0`$, so $`x_i`$ is the chosen point of color $`y_i`$. A zero $`y_i`$ forces $`z_i\ne0`$, placing $`x_i`$ outside $`H_i`$, with local value zero. Finally $Ay=d+La+LNz$ gives $y=d+Lx$. This is a witness reduction even when the chosen three transverse directions omit some original solutions.

**Realizing every canonical instance.** Fix one positive flat table of codimension three with all colors present. In coordinates $(u,z)$ the flat has equation $z=0$. Couple copies of this fixed table through $b+Bz$ using only normal coordinates. Every original witness projects to a canonical witness, since its output is zero exactly when $`z\ne0`$. Conversely, for each zero normal use a point of the required nonzero color and for each nonzero normal take any tangent coordinates. One explicit fixed table is obtained by taking four tangent bits and giving words $0$ through $15$ the colors $(3,3,2,1,2,3,2,2,3,1,1,3,3,2,1,1)$, then extending by zero. All three color hulls are the entire four-dimensional flat. No four input points representing the four distinct outputs can form an affine plane, since the sum of its three points in the flat would also belong to the flat.

**Unweighted oddness.** In the canonical system $y$ is fixed by $z$. Each local relation has binary indicator

```math
1+\prod_{j=1}^3(1+z_{ij})+y_{i1}+y_{i2}+y_{i1}y_{i2}.
```

After substituting $y=b+Bz$, the only cubic term is the product of that site's three normal bits. In the product of all indicators, the full $3t$-variable monomial occurs exactly once, by taking every private cubic. Summing over the binary cube extracts that coefficient. Thus the number of canonical solutions is odd for every $B,b$, including after externally fixing all incoming data of an isolated subsystem. This counts canonical normal words. A different extension count may arise when lifting them to original words.

## FN-RANK. Deterministic witnesses with bounded propagation of the normal coordinates

If each site has $`n_i\in\ker L_i`$ outside the tangent space to its flat, solve the single linear system $Ay=d+La$. Use the representative $`s_i(y_i)`$ at nonzero $`y_i`$ and $`a_i+n_i`$ at zero $`y_i`$. All changes of representatives are invisible to every coupling row. The vectors are found by kernel and subspace elimination. This includes local column maps of rank up to $`\dim(V_i)-1`$.

For arbitrary canonical instances, supply any block-diagonal $D$ with one $`2\times3`$ block $`D_i`$ per site, and write $E=B-D$, $`r=\mathop{\mathrm{rank}}\nolimits E`$. Enumerate $`w\in\mathop{\mathrm{im}}\nolimits E`$. For each site compute the at most eight choices of $`z_i`$ satisfying the local rule with $`y_i=b_i+w_i+D_i z_i`$. Use dynamic programming over $`\mathop{\mathrm{im}}\nolimits E`$ to test whether their contributions $`E_{*i}z_i`$ can sum to $w$. Initialize with zero. At each site add the allowed contributions to every reachable state and record one predecessor for every resulting state. A successful backtrack returns actual $z$ and hence $y,x$. Conversely any solution occurs at its own $w=Ez$. There are $2^r$ guesses and at most $2^r$ states per site, giving deterministic $`4^r\mathop{\mathrm{poly}}\nolimits(\text{input size})`$ time and $`2^r\mathop{\mathrm{poly}}\nolimits(\text{input size})`$ space. A feasible guess exists by oddness. Taking $D=0$ gives $`r=\mathop{\mathrm{rank}}\nolimits(LN)`$ regardless of the tangent couplings. Taking $D$ equal to the self blocks of $B$ can remove a large independent rank at the individual sites. Any supplied $D$ gives the bound without optimizing over choices.

One can first decompose the directed graph with $`j\to i`$ when $`i\ne j`$ and $`B_{ij}\ne0`$ into strongly connected components. Process the components in a topological order, adding all already determined terms to $`b_i`$. Each reduced component is an unrestricted canonical instance with its new constant and therefore has an odd number of normal solutions. Its particular returned witness never obstructs a subsequent component. The rank parameter can thus be taken as the maximum of the chosen residual ranks inside the components. It may be logarithmic even when the global rank is unbounded and the original tangential broadcast is dense.

## FN-PIN. One prescribed normal bit is NP-complete

Fix any positive flat-supported map of codimension exactly three with all colors present, using coordinates $(u,z)$ as above. In every instance all coupling rows may read just the normal coordinates of the sites. Deciding feasibility under the additional prescription that **one designated normal bit equals one** is NP-complete. The designated bit can always be the first normal coordinate of the first guard. Verification belongs to NP.

Reduce from proper 8-colorability, identifying colors with $`\mathbb F_2^3`$. This graph problem is NP-complete because adjoining a five-clique adjacent to every vertex reduces proper 3-colorability to it. [Garey, Johnson and Stockmeyer, *Some simplified NP-complete graph problems*](https://www.sciencedirect.com/science/article/pii/0304397576900591)

Give every edge $e$ a word block with constant requested output $00$. This forces $`z_e\ne0`$. Pick a spanning forest. For each nontree edge require that the sum of the three-bit edge labels on its fundamental cycle is zero. These scalar linear equations $`\ell_j(z)=0`$ are equivalent to the labels being differences of vertex colors. In one direction differences telescope. In the other, assign zero to a root and integrate the labels along tree paths. Each cycle equation then checks its nontree edge, and nonzero edge labels give a proper coloring.

Use one auxiliary guard block per scalar equation, with a single tautological row if the list is empty. Write $`s_j`$ for the first normal bit of guard $j$. Its requested two-bit output is $`(1+s_{j+1},\ell_j(z))`$ with cyclic subscripts. Pin $`s_1=1`$. Its guard lies outside the flat and has output zero. Thus $`s_2=1`$ and $`\ell_1=0`$. Induction around the ring gives all the cycle equations. Conversely any proper coloring supplies nonzero edge labels, and setting every guard normal to $(1,0,0)$ satisfies the pinned system. The reduction has polynomial size. Without the pin, choose any nonzero edge labels and set all guard normals to zero. The first requested coordinate at each guard is one, so the required nonzero color has a representative on the flat. This gives an explicit unconditional witness. The hardness concerns deciding whether a specified bit can take a specified value. Unrestricted deterministic witness search remains open.

The checker verifies all 256 local maps from the four tangent coordinates to two outputs, lifts original witnesses in 192 dense networks through twelve sites, solves 96 additional canonical networks with a supplied local part and residual rank at most three, independently enumerates full-cube parity in 60 systems, and tests the single-pin guard ring on all 343 nonzero edge assignments of a triangle. [Finite checker](../experiments/flat_normal_witnesses.py)
