# All-power witnesses for the three exceptional quadratic triples

Take any number of six-bit blocks. At each site choose any one of the following three maps to three output bits, permit arbitrary affine terms in that block, and permit arbitrary binary affine coupling between all sites. Then every right side has a **deterministically constructible polynomial-time witness**. The choice of orbit can differ from site to site. No number of copies produces an affine hole in any of the three cases.

| Type, named by number of rank-six character forms | Quadratic masks | Reference exceptional linear term, as six three-bit columns |
|---|---|---|
| 0 (cross product) | $513,1040,8320$ | $0,0,0,0,0,0$ |
| 4 | $16897,40,260$ | $1,1,0,0,0,0$ |
| 6 | $1284,3400,152$ | $3,1,0,2,5,0$ |

The quadratic masks index the fifteen pairs of coordinates in lexicographic order from $01$ to $45$, least significant bit first. The preceding census proves that these are all six-input, three-output, zero-wedge quadratic maps robust at one copy, up to invertible binary input and output changes and affine terms. Those equivalences transport all couplings and witness coordinates. The proof below has a general construction on arbitrarily long cycles and a finite certificate on the displayed local truth tables and pairs of local maps. For the cross product alone an elementary proof of all cycle lengths is also available. [Census and small-power results](quadratic-triple-holes.md) · [Cross-product cycle proof](cross-product-cycles.md)

## OC-CHART. Finite data for one six-bit block

Write $`V=\mathbb F_2^6`$, $`W=\mathbb F_2^3`$. A local chart chooses a three-dimensional common totally isotropic space $`U\subset V`$ of the three polars and a translate $z+U$. The local map $f+L$ is affine there. In a chosen basis of $U$, its derivative $D$ has columns $`f(z+u_j)+f(z)+L u_j`$. There are exactly three possible directions $U$ for each displayed type, with eight translates each. If some local chart has invertible $D$, use it to solve that site's three equations affinely in all external variables. Substitution changes only the linear terms and constants in the other blocks.

Otherwise the site's self-linear term is the indicated reference term plus a polar shift $`v\mapsto f(a+v)+f(a)+f(v)`$ for some $`a\in V`$. This assertion is checked on all $`2^{18}`$ linear maps for each type. Conversely each such shift is exceptional. Translating the site's input implements the shift, and only alters constants in its external uses. Hence from now on each exceptional site can use its fixed reference term. All its $D$ are singular.

On a rank-two chart let $`v\in U\subset V`$ be its unique nonzero physical kernel vector and $`h\in W^*`$ its unique nonzero left kernel covector. Their pair will be called a flag. For lower rank set both to zero. For $`a\in V^*`$ and $`b\in W`$ the chart gives the bit $a(v)h(b)$. The following local properties are used by the proof.

1. For all $`a,b\ne0`$, some flag has $a(v)h(b)=1$.
2. For fixed nonzero $b$, let $`K(b)\subset V^*`$ consist of those $a$ for which this bit is an affine function of the translate $`z\in V/U`$ on **every** one of the three directions $U$. It is a linear space of dimension at most two. For distinct nonzero $b,b'$, $`K(b)\cap K(b')=0`$. Equivalently, for fixed nonzero $a$ at most one nonzero $b$ makes all three translate tables affine.
3. For any given nonzero $h$, the physical kernel vectors paired with it span a two-dimensional binary space.

These are finite linear and truth-table tests. To reproduce them, enumerate the three-planes, accepting those on which the three polars vanish on basis pairs. Use an independent complement basis to index the eight cosets of each accepted plane. For each chart compute its derivative directly, and use Gaussian elimination or three-bit enumeration for the two kernels. A table on the three translate bits is affine exactly if its values at zero and the three units interpolate its remaining four values. This gives $K(b)$ immediately; linearity in $a$ gives its subspace property. For the self-term assertion tabulate which of the 512 additive offsets to each $D$ fail for all eight translates, then check the three table lookups for every linear $L$ against the explicit list of 64 polar shifts. No classification of matrix spaces is assumed for these tests. [Executable local and cycle certificate](../experiments/quadratic_orbit_cycles.cpp)

## OC-LONG. Chart pivots on directed cycles

Use a shortest directed dependency cycle, so among its sites each row $i$ reads only itself and the next site. Write $`E_i:V_{i+1}\to W_i`$ for the nonzero edge map, subscripts cyclic. On chosen local charts the cycle matrix has diagonal blocks $`D_i`$ and crossing blocks $`E_i|U_{i+1}`$. As in the cross-product proof the number $j$ of selected crossing entries per block in a determinant matching must have the same value everywhere. The $j=0$ contribution vanishes. For $j=1$ the contribution is
```math
                        \prod_i h_i(E_i v_{i+1}).
```
At rank two this follows from the rank-one adjugate of a three-by-three matrix; over the binary field its only nonzero scalar factor is one. At lower rank both sides of the affected contraction vanish. For $j=2$ precisely one diagonal entry at each site is used. Holding its plane direction and other sites fixed, the $j=2$ contribution is therefore affine in the translate at that site: entries of the derivative of a quadratic are affine. The $j=3$ contribution is independent of all translates. Moreover any physical rank-one edge kills the last two contributions, since they use minors of order at least two on that edge.

For a rank-one edge $`E_k=u\eta^T`$, require $`\eta(v_1)=h_k(u)=1`$. Select site 1's flag by property 1, imposing its required nonzero functional and requiring its $`h_1`$ to evaluate to one on some nonzero word in $`\mathop{\mathrm{im}}\nolimits E_1`$. This gives the next nonzero functional $`h_1 E_1`$. Continue in order and finish with the requirement on $`h_k`$. Every crossing factor is now one. This works also on a two-cycle.

Suppose all edge ranks are at least two, and the cycle length $`k\ge3`$. We will complete site 1 after fixing sites $`2,\ldots,k`$. At most one nonzero $`b_*\in W_1`$ has $`\mathop{\mathrm{im}}\nolimits(E_k^T)\subseteq K_1(b_*)`$, since the $`K_1(b)`$ for different nonzero $b$ meet only at zero. Choose $`\alpha\in W_1^*`$ annihilating that $`b_*`$ if it exists and with $`\alpha E_1\ne0`$. Such a choice exists because $`\mathop{\mathrm{im}}\nolimits E_1`$ has dimension at least two. Use property 1 at site 2 with covector $`\alpha E_1`$ and any nonzero element of $`\mathop{\mathrm{im}}\nolimits E_2`$. This selects $`b=E_1v_2\ne0`$ different from $`b_*`$, and leaves $`h_2 E_2\ne0`$.

Choose ordinary flags along the path up to site $k-1$, setting each edge bit to one and retaining a nonzero functional for the next step. Since $`\mathop{\mathrm{im}}\nolimits(E_k^T)`$ is not contained in $`K_1(b)`$, some $`c\in V_1`$ annihilates all of $`K_1(b)`$ but has $`E_k c\ne0`$. At the last site use property 1 with $`h_{k-1}E_{k-1}`$ and $`E_kc`$. This makes $`a=h_kE_k`$ lie outside $`K_1(b)`$. On some fixed plane direction at site 1, its remaining $j=1$ bit $`a(v_1)h_1(b)`$ is thus nonaffine in its translate, while all the interior edge bits are one. The combined higher-crossing terms are affine there, so the total determinant cannot vanish identically. Testing at most 24 charts finds an invertible one. The construction chooses a constant number of possibilities per site and does not enumerate a product of chart lists.

## OC-TWO. A linear filter closes the short-cycle case

Write $`A:V_1\to W_2`$ and $`B:V_2\to W_1`$ for the physical edges. Assume both ranks at least two. For any flag $(v,h)$ at site 2 the site 1 test above succeeds if $a=A^Th$ and $b=Bv$ yield a nonaffine translate table. Therefore a pair in which that test always fails must satisfy
```math
 Bv\in H_1(A^Th)\quad\text{for every flag }(v,h)\text{ of site 2},
 \qquad H_1(a)=\{b:a\in K_1(b)\}.
```
Here $`K_1(0)=V_1^*`$ and $`H_1(0)=W_1`$. Each $`H_1(a)`$ is a linear subspace by linearity in $b$; for $`a\ne0`$ it has dimension at most one. **For fixed $A$, these are linear equations in the 18 bits of $B$.** For each nonzero $h$ use a basis of its two-dimensional kernel-vector span, and for each such $v$ impose $u^TBv=0$ for a basis of $`H_1(A^Th)^\perp`$. This enumerates precisely the residual kernel of the sufficient one-site-variation test. In particular it cannot discard an edge pair with no invertible charts.

The checker loops over all 261,702 rank-at-least-two choices of $A$ per ordered pair of types. The largest residual linear-kernel dimension is six in each case. For every rank-at-least-two $B$ in that kernel it directly finds a six-by-six determinant equal to one among the $24^2$ actual chart pairs. The following table gives the number of pairs requiring that final lookup. Row is site 1's type and column site 2's.

| | 0 | 4 | 6 |
|---|---:|---:|---:|
| 0 | 4,158 | 4,158 | 2,646 |
| 4 | 4,158 | 4,158 | 2,646 |
| 6 | 378 | 378 | 378 |

For any concrete two-cycle the witness algorithm can directly test the 576 chart pairs. The linear-kernel procedure proves the uniform coverage of those trials. The finite certificate uses only binary truth tables, three-by-three kernels, 18-column elimination, and six-by-six rank tests. Its 23,058 residual edge pairs are all verified explicitly. It additionally constructs and checks 336 longer cycles of lengths 3 to 16 with mixed local types and physical edge maps of varying ranks. Compile the checker with `c++ -O2 -std=c++17 experiments/quadratic_orbit_cycles.cpp -o /tmp/pnp-orbit-cycles` and run the resulting executable with assertions enabled.

## OC-SOLVE. Power classification on six inputs

Solve an invertible single-site chart when available. Otherwise normalize the exceptional self terms by input translations. If the off-diagonal graph has a directed cycle, choose a shortest one and apply OC-LONG or OC-TWO, fixing its chart translates. Invert its matrix on the $3k$ chart coordinates, yielding affine formulas in every unselected input, then substitute into the remaining equations. They retain their local quadratic types because eliminated variables occur only affinely there. If no directed cycle exists, a row without off-diagonal inputs has a fixed target and can be solved by testing its 64 local words; all three types are one-copy robust. Repetition removes at least one site per operation. The chosen affine formulas and constants reconstruct a solution in reverse order. Each step takes polynomial time in the explicit data, including dense new couplings introduced by elimination.

In particular, for **every fixed nonaffine three-output quadratic block on at most six binary inputs**, either a one-copy affine perturbation has a hole, in which case the arbitrary-power affine-coupling decision problem is NP-complete by the known one-hole reduction, or every power is onto. For zero wedge the second alternative comprises exactly the three constructive types above. For nonzero wedge the odd-fiber argument gives the second alternative directly at the level of decision. A deterministic witness for a wedge-positive block with no isotropic half does not follow from this chart proof. Purely affine blocks are handled by Gaussian elimination. None of these restricted results decides unrestricted SAT. [One-hole reduction](singer-sat-interfaces.md) · [Wedge test and two-output result](quadratic-pair-dichotomy.md) · [Wedge-positive example without a binary half](quadratic-triple-planes.md)
