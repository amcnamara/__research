# A cubic obstruction on the triangular prism

**SYM-PRISM**. Work over the binary field in the Boolean quotient on the vertices of a simple graph $G$. Write $`g_i=y_i\sum_{j\sim i}y_j`$. The common zeroes are the vertex sets inducing even degree at every selected vertex. Testing membership of a cubic in the span of the $`g_i`$ and $`y_k g_i`$ can miss an impossible joint assignment to three individual boundary bits.

Take two triangles $abc$ and $ABC$ with vertical matching $aA,bB,cC$. The monomial $p=abC$ vanishes on every feasible support. In coordinates with $a=b=C=1$, parity at $a,b$ gives $A=B=1+c$. Parity at $C$ then gives $c=0$, so $A=B=1$. Vertex $A$ now has three selected neighbors, a contradiction.

Here is an explicit linear functional on the Boolean monomials of degree at most three. Its value is one on the following thirteen triples and zero elsewhere.

- The three top pairs with the unmatched bottom vertex, $abC,acB,bcA$.
- The nine triples comprising any one top vertex and any two bottom vertices.
- The bottom triangle $ABC$.

It sends $p$ to one. Every $`g_i`$ and $`y_i g_i`$ is quadratic, so is sent to zero. For $`k\ne i`$ count the nonzero triple contributions in $`y_k g_i`$, omitting $j=k$ which gives a quadratic. If $i$ is on top, the counts for $k$ on the same face, at its matched partner and across at an unmatched partner are respectively $0,0,2$. If $i$ is on the bottom the corresponding counts are $2,2,2$. All vanish in the field. Thus no affine combination of the vertex generators produces $p$. This certificate is independent of any external result.

**What repairing the relaxation costs.** In the quotient conditioned on $a=b=C=1$, three active constraints are now *linear*: $`g_a=1+c+A`$, $`g_b=1+c+B`$, $`g_C=A+B+c`$. Their sum is $c$; consequently they imply $c=0$, $A=B=1$, after which $`g_A=1`$. These reductions are just linear substitution and one further parity check in the restricted problem. For arbitrary graphs and a partial boundary assignment, repeatedly propagate each forced active vertex's neighbor-parity equation by Gaussian elimination, fixing any newly forced bits, until either contradiction or no new forced bit. A pass strictly fixes a new bit or terminates, so this costs polynomial time. On this witness the propagation certifies infeasibility even though the unconditioned degree-three membership test fails. Completeness of propagation on general targets is open here.

**Finite check.** The script constructs the evaluation map on feasible supports and a row basis of all affine multiples in the squarefree monomial coordinates up to degree three. Their dimensions agree on all 1,099 labeled simple graphs through five vertices. On the prism the vanishing space has dimension 24 and the generator space has dimension 23. A second exhaustive scan of the six-vertex graphs by increasing edge count found no deficit up to eight edges, then found this nine-edge prism. The obstruction invalidates a universal cubic generation claim, including the weaker use restricted to products of three affine forms. It leaves open a deterministic algorithm for three boundary parities and certificates using higher degree.

The obstruction has an exact degree cost in the Boolean quotient. Quadratic multipliers suffice, as direct expansion gives
```math
 abC=bB g_C+C g_b+bC g_c+bC g_B+cC g_b .
```
All products before cancellation have multilinear degree at most four. The degree-three dual certificate shows that constant and linear multipliers alone cannot suffice. This local certificate does not give a uniform degree-four bound on larger graphs.

## Replacing a support by a pivot and a small residual set

**SYM-PIVOT**. Given the alternating binary adjacency matrix $A$ and a $k$-row readout $P$, a target $b$ occurs on an even induced support exactly when the following data exist. Choose a nonsingular principal block $`A[B]`$ (the empty block is permitted). On its complement form
```math
 A'= A_{\bar B,\bar B}+A_{\bar B,B}A[B]^{-1}A_{B,\bar B},\qquad
 P'=P_{\bar B}+P_B A[B]^{-1} A_{B,\bar B}.
```
There must be a set $T$ of at most $`\mathop{\mathrm{rank}}\nolimits P`$ residual vertices with $`A'[T]=0`$ and $`\sum_{i\in T}P'_i=b`$.

For the forward implication take the support $S$ of a feasible vector. Choose a nonsingular principal block $`B\subseteq S`$ maximal under inclusion. The residual Schur complement on $`S\setminus B`$ is alternating. For instance the inverse of a nonsingular alternating matrix represents an alternating form by congruence with the inverse, so the diagonal corrections vanish. A nonzero off-diagonal entry would give a nonsingular two-vertex residual minor and enlarge $B$ by two. Hence this entire residual block is zero. The first block of the homogeneous equations determines $`y_B=A[B]^{-1}A_{B,S\setminus B} y_{S\setminus B}`$. The target belongs to the span of the residual readout columns on $`S\setminus B`$, and a basis representation uses at most $`\mathop{\mathrm{rank}}\nolimits P`$ columns. Their vertices give $T$.

Conversely set $`y_T=1`$, $`y_B=A[B]^{-1}A_{B,T}1`$, and all other entries to zero. The equations at every vertex in $`B\cup T`$ hold by elimination. Thus the support is feasible even if some coordinates within $B$ vanish, and the readout equals $b$. This reformulation is exact for any number of readouts. Searching the small tuple costs $O(n^k)$ for fixed $k$; the unresolved combinatorial cost is choosing the pivot $B$ that gives the required residual labels and zero residual edges.

A concrete positive subcase uses low binary cut rank. Suppose a rooted binary decomposition of the vertex set is supplied such that for each subtree $X$ both cut blocks $`A_{X,\bar X}`$ and $`A_{\bar X,X}`$ have rank at most $r$. The following deterministic algorithm computes the exact feasible image under $k$ boundary forms in $`2^{3r+2k}\mathop{\mathrm{poly}}\nolimits(n,k)`$ time. It also permits nonsymmetric $A$ and arbitrary marks $c$, with each active row requiring $`(Ay)_i=c_i`$.

For $X$, store triples $(u,v,h)$: incoming vector $u$ in the image of $`A_{X,\bar X}`$, outgoing vector $`v=A_{\bar X,X}y_X`$, and partial readout $`h=P_X y_X`$. A triple means there exists a local choice with those outgoing data, satisfying the active rows in $X$ after adding $u$. Linear elimination enumerates the incoming and outgoing vector spaces. At a leaf, test the two bit choices. To join children $D,E$, loop over an incoming vector $u$ for $X$, the two outgoing child vectors $`v_D,v_E`$ and the two child readouts. Test their stored states at incoming vectors $`u|_D+v_E|_D`$ and $`u|_E+v_D|_E`$. A successful pair gives the parent state with outgoing vector $`(v_D+v_E)|_{\bar X}`$ (restrict each to $`\bar X`$ before adding) and XORed readout. The children have disjoint coordinates and these vectors account for every cross term, proving the recurrence in both directions. Backpointers reconstruct a witness. The root uses zero exterior data. In particular this handles three independent boundary parities on a supplied logarithmic-cut-rank decomposition. The unresolved case includes large cut ranks; the pivot reformulation may help distinguish instances on which they permit richer boundary behavior. Small unlabelled pivot-minor recognition results do not directly address elimination preserving prescribed boundary labels. [Dabrowski et al., Computing Pivot-Minors](https://arxiv.org/abs/2311.04656)
