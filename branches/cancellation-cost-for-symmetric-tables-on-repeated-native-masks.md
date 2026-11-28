# The cost of cancellation on repeated native masks

Even an XOR of globally correlated [symmetric terminal tables](which-terminal-tables-survive-symmetric-rank-two-elimination.md) needs exponentially many terms to reproduce the full parity table on three copies of each free mask bit. This permits cancellations on every illegal copy assignment and arbitrary internal rank-two guards in each summand. On a fixed uniquely accepting verifier with a nonzero witness, either pinned marked output still requires at least $\tfrac12(21/16)^n$ terms for $n$ mask bits. A single affine test would suffice on consistent masks if its coefficients were known. This distinction matters for search.

## A binary creation and deletion calculation

For a binary table $f$ on $m$ bits encode its values as coefficients of $F=\sum_S f(S)X^S$ in the commutative algebra with $X_i^2=0$ over $\mathbb F_2$. Creation $C_i$ multiplies by $X_i$ and deletion $D_i$ is ordinary formal differentiation. Differentiation descends to this quotient in characteristic two. A bit flip acts by $C_i+D_i$, interchanging these two operations under conjugation and fixing those on other bits. Let $W_d(F)$ be the span of applying products of at most $d$ such operations to $F$, including the empty product. Since all operations are linear, its dimension is subadditive on sums of tables.

At a passing word, translate it to zero. A symmetric terminal table has coefficients $\det L[S,S]$ for a symmetric binary $L$. Expanding permutations in characteristic two leaves only involutions, giving the exact algebra element
$$
 G=\prod_i(1+L_{ii}X_i)\prod_{i<j}(1+L_{ij}X_iX_j).
$$
Each factor is its own inverse. For each $i$,
$$
        (D_i G)G^{-1}=L_{ii}+L_{ii}X_i+\sum_{j\ne i}L_{ij}X_j.
$$
Consequently multiplication by $G$ conjugates each deletion to a deletion plus a constant and a linear combination of creations. It commutes with creations. Both this multiplication and translations preserve the dimensions of the filtered spaces. At the constant state $1$ the space is exactly the span of squarefree monomials of degree at most $d$. Hence for every nonzero symmetric terminal table
$$
            \dim W_d(G)=\sum_{j=0}^d {m\choose j} .
$$
A zero table obeys the same upper bound. This is the creation/deletion filtration method used for complex fermionic Gaussian ranks by Reardon-Smith and by Wei, Wu, Liu and Liu. Here the calculation takes place in characteristic two, for symmetric principal minors, and accommodates odd and even terminal subsets in the same table. [Reardon-Smith](https://arxiv.org/abs/2610.03699) · [Wei, Wu, Liu and Liu](https://arxiv.org/abs/2610.02172)

## Tensoring the missing ternary entry

The three-way copy table is $V=1+X_1X_2X_3$. Its degree-zero space has dimension one. At degree one the three creations and three deletions give all distinct linear and quadratic monomials, so the dimension is seven. At degree two $C_1D_1 V=X_1X_2X_3$ completes the dimension to eight. The increments by degree are thus $1,6,1$. The same increments hold for every unrepresentable three-bit table. At a passing anchor, remove the matching symmetric table $G$ by multiplication by $G^{-1}$. The only differing coefficient was the top one, and $G^{-1}X_1X_2X_3=X_1X_2X_3$. The result is $V$. [Three-terminal classification](which-terminal-tables-survive-symmetric-rank-two-elimination.md)

With $n$ disjoint triples, the dimension increments for $V^{\otimes n}$ are the coefficients of $(1+6z+z^2)^n$. Indeed the filtered space is the sum of tensor products of local spaces of total degree at most $d$. A basis adapted to the single-block filtration gives an adapted product basis, so this count is exact. If $V^{\otimes n}$ is a sum of $r$ symmetric terminal tables on all $3n$ bits, subadditivity bounds its cumulative dimension at each $d$ by $r\sum_{j\le d}{3n\choose j}$. Multiply by $(1-z)z^d$ and sum over all $d\ge0$ with $0<z<1$, using ordinary real numbers only to weight these integer dimensions. This yields
$$
             r\ \ge\ \left(\frac{1+6z+z^2}{(1+z)^3}\right)^n
                \ \ge\ (21/16)^n \quad\text{at }z=1/3.
$$
The same bound holds for a product of arbitrary unrepresentable ternary tables on disjoint triples. It also tolerates $s$ arbitrarily placed point errors in the full binary truth table at cost $r+s\ge(21/16)^n$, since each point indicator is itself a symmetric terminal table.

## What is free on the isolated verifier

Before the [rigid occurrence compiler](one-relative-active-sign-of-an-isolated-native-word.md), add three tautological probes $(h_i,r,\neg r)$ for each public bit $h_i$. Their three positive occurrences of $h_i$ provide the visible triple. Ground the reference, and ground or omit the pointwise free fourth-class sites. The deterministic circuit and its polarity links now give exactly one completion per consistent mask on a uniquely accepting old input. When its marked output is unpinned, the projected completion parity on *all* assignments to the $3n$ named terminals is exactly $V^{\otimes n}$. The construction also allows using explicitly copied logical mask wires with the same unique-lift convention.

For a pinned output $b$ and isolated witness $w$, the projected table is one exactly at the tripled masks with $h\cdot w=b$. The two output tables add to $V^{\otimes n}$. If $w\ne0$, flipping all three terminals of a coordinate with $w_i=1$ interchanges them and preserves the allowed summand class. Thus both have the same minimum number of summands, at least $(21/16)^n/2$. If $w=0$, the zero-output table has the full copy bound. This is a representation lower bound on the complete terminal cube. On promised consistent masks, the single affine predicate $1+b+\sum_i w_i x_{i,1}$ computes the correct reply and has a one-by-one symmetric determinant representation. Reading the actual witness is a question about constructing that response, or another suitably correlated one, on those queries. [Finite filtration, translation and parity controls](../experiments/cancellation_cost_for_symmetric_tables_on_repeated_native_masks.py)
