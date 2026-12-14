# Exact-one feasibility with two or three overlapping incidence modes

Let $A$ be the ordinary clause-by-variable incidence matrix of a positive exact-one instance with three distinct variables per clause. Over the rationals, $`Ax=\mathbf 1`$ always contains the uniform $1/3$ point. A **systematic chart** chooses actual coordinate positions $B$ for which projection gives an affine bijection of this rational solution space with $`\mathbb Q^B`$. Every other physical coordinate is an affine function of these parameters. The overlap at a coordinate is the number of nonzero linear coefficients in that function. The support of one mode is the set of physical coordinates in which one parameter has a nonzero coefficient.

There is a deterministic polynomial decision and witness algorithm on every input admitting a systematic chart of overlap at most two, even when the chart is hidden and the nullity is linear. At overlap three parsimonious planar positive exact-one instances already encode planar cubic positive exact-one SAT, with bounded mode supports, bounded rational coefficients, and an explicit physical chart. A second construction maintains exact cubicity of every variable and clause, at overlap four. These instances have the single-apex unsigned cut presentation and the polynomial primitive-root compilation of WP-APEX. [Energy and primitive-root transfer](walsh-code-polytope.md) · [Moore–Robson, §§3.2–3.3](https://arxiv.org/pdf/math/0003039)

## IM-PAIR. Eliminate impossible physical pins before deciding the hidden 2-SAT

This works for any consistent rational affine system on Boolean variables, including extra affine equations and any preassigned physical pins $P$. Test each tuple $T$ of zero, one or two literal assignments on distinct physical positions. In $Ax=b,P,T$, perform exact Gaussian elimination. If inconsistent, forbid $T$. Otherwise find all coordinates fixed to single rational values; if any fixed value lies outside $`\{0,1\}`$, forbid $T$. The resulting conditions form one explicit 2-CNF $`D_P`$, including an empty clause if the nullary test fails. Every physical Boolean solution satisfies $`D_P`$. An empty $`D_P`$ solution set certifies impossibility for every input.

Suppose the original real system before adding the pins has a systematic chart of overlap two. On its unknown free bits impose the following theoretical 2-CNF. For each physical affine function $`f_i`$, forbid each assignment of its at most two parameters on which $`f_i`$ is non-Boolean. At a pin $`i=b_i`$ also forbid each assignment giving $`f_i\ne b_i`$. Every model extends through the chart to a genuine pinned solution, and the restriction of any genuine solution is a model. Every clause of this theoretical 2-CNF already occurs in $`D_P`$: its corner pins fix $`f_i`$ to the displayed bad value or contradict a preassigned value. This also covers constant and unary chart functions. Consequently emptiness of $`D_P`$ detects every negative restriction. No basis search enters the algorithm. Importantly, one fixed chart of the initial system suffices for *all* physical pin restrictions, including pins on dependent positions.

Obtain a witness by assigning the physical bits successively. Under the promise, try the next bit equal to zero and keep it if its $`D_P`$ is satisfiable; otherwise choose one. Check the completed word against the original equations. On unrestricted inputs, report infeasibility only from unsatisfiability of the initial $`D_{\varnothing}`$, and report success only after verifying a word. Otherwise the instrument can return undetermined. This gives an efficiently recognizable success or rejection certificate without a supplied chart. A sufficient chart promise itself can also be recognized by taking any specified variable order, performing elimination, and counting the nonzero entries of its parameter rows. The decision guarantee covers every favorable order at once. This does not establish polynomial recognition of the minimum chart overlap.

There are $`1+2n+4\binom n2`$ rational systems per call and at most $n+1$ calls for search. All coefficients in Gaussian elimination have polynomial bit length by the determinant bound, using fraction-free elimination or normalized minors. One SCC computation suffices for each 2-SAT test. The guarantee covers arbitrary signed rational systems of the indicated chart type, independent of topology and kernel dimension.

The class already represents arbitrary 2-SAT parsimoniously. Write $R(x,y,z)$ for $x+y+z=1$. A cap on $s$ consists of $R(s,a,b),R(s,a,c),R(a,b,c)$. Its unique rational extension is $b=c=s$, $a=1-2s$, and its Boolean condition is $s=0$. For each original variable use two independent physical parameters $`v,\bar v`$ and the clause $`R(v,\bar v,s)`$ with this cap on $s$. The cap forces complementation at Boolean points. For each binary clause add $R(i,j,t)$ on its two false-literal indicators and a new slack $t$. Tautologies can be removed; units may first be handled by propagation. All other physical coordinates are affine in at most two free bits. In the planar subclass, $`R(x_i,x_j,t_{ij})`$ along each edge of an arbitrary grid realizes exactly its independent sets, with unique extension. To force vertex $`x_i`$ true, attach $`R(x_i,a,b),R(x_i,b,c),R(x_i,c,a)`$; these give $`a=b=c=(1-x_i)/2`$. Two marked grid vertices can simultaneously be true precisely if nonadjacent. This gives both outcomes with growing planar width, many interacting modes and arbitrarily many branch vertices.

## IM-GRAM. Recover the rational equations from the sparse primitive-root input

The positive result can start with the actual sparse rational Laurent list on the factored relative-primitive grid. Apply RF-READ to check invariance on sign fibers and enumerate the Walsh support with cutoff $`1+n+\binom n2`$. Reject this recognition if the cutoff is exceeded or a recovered character has degree above two. Both steps cost polynomial time in the tap input and the stated prime data, including for lists that fail recognition. Substitute the affine Boolean spin convention to obtain the unique multilinear function
```math
 q(x)=c+\sum_i b_i x_i+\sum_{i\lt j} c_{ij} x_i x_j.
```
Take $`r=\mathbf 1/3`$. Set $`G_{ij}=G_{ji}=c_{ij}/2`$ off diagonal and
```math
 G_{ii}=\frac{b_i+2\sum_{j\ne i}G_{ij}r_j}{1-2r_i}.
```
Check $`G\succeq0`$ by rational symmetric elimination and $c=r^TGr$ exactly. These two tests recognize precisely the quadratics admitting a positive semidefinite completion centered at this $r$. In fact off-diagonal terms are forced; the Boolean identity $`x_i^2=x_i`$ then forces the displayed diagonal since $`r_i\ne1/2`$. Comparing constant terms finishes the proof. Rational PSD testing can pivot on a positive diagonal entry and recurse on its Schur complement; a negative diagonal rejects, and a zero diagonal with any nonzero entry in its row rejects by a principal $`2\times2`$ minor. The same formulas work at any supplied rational center whose coordinates differ from $1/2$.

On recognition,
```math
              q(x)=(x-r)^TG(x-r),\qquad
              q(x)=0\ \Longleftrightarrow\ Gx=Gr
                 \quad(x\in\{0,1\}^n).
```
For every sum of positive exact-one squared penalties the reconstruction succeeds with $G=A^TA$, because every clause is zero on $r$. Positive rational clause weights give $G=A^TWA$ with the same real kernel. This directly recovers the rational affine solution space even if the clause triples have disappeared through coefficient aggregation. Apply IM-PAIR to this matrix. Under its overlap promise an accepting sign word yields actual primitive exponents: hold one unit exponent equal to one, choose a local quadratic residue or nonresidue of the appropriate sign at every supplied prime, and combine by CRT. Trial through each small prime field is polynomial in the supplied numerical-prime budget. Thus the entire decision and witness search is available on the primitive representation without a clause factorization. [RF-READ](cyclotomic-fourier-filters.md) · [RC-PAIR](relative-cyclotomic-roots.md)

## IM-THREE. Three modes suffice for planar hardness, with no hidden chart cost

Replace a source clause $R(x,y,z)$ by four clauses on fresh $a,b,c,s$:
```math
 R(x,a,b),\qquad R(y,b,c),\qquad R(z,c,a),\qquad R(x,y,s).
```
The rational extension for every $(x,y,z)$ is unique:
```math
 a=(1-x+y-z)/2,\quad b=(1-x-y+z)/2,\quad
 c=(1+x-y-z)/2,\quad s=1-x-y.
```
At Boolean ports the triangle of the first three clauses accepts exactly odd weight. For weight one the unused two clause vertices are joined by the unique selected internal edge. For weight three no internal edge is selected. Even weight is excluded by summing the three covering equations. The final clause excludes weight three and admits every weight-one pattern. Thus every original physical assignment has exactly one Boolean extension if it satisfies the original clauses and none otherwise.

The gadget embeds in a disk with $x,y,z$ on the boundary in any prescribed order. The first three clauses and three internal edges form a hexagon with one port at each alternating node. Route the last clause along the boundary arc between $x,y$ away from $z$, attaching its slack as a leaf. Thus the full graph stays planar. For a cubic source with $n$ variables and $n$ clauses the transformed matrix has $5n$ columns, $4n$ rows and nullity $n$. Its systematic parameters are precisely the original variables. Its modes have support at most 13, coefficient magnitude at most one, denominator at most two, and all coordinates depending on a parameter lie in the incident clause gadgets. The variable graph has uniformly bounded degree, and the apex-energy transfer still applies. These features and the chart itself may be given to the evaluator at no cost.

One may also bound occurrences by three. Split each source variable of degree above three in the constructed instance into a path of equal copies, one for each old occurrence in cyclic order. For each consecutive pair $u,v$ add $R(u,h,j),R(v,h,j)$ with fresh $h,j$. Over the rationals this enforces $u=v$ while introducing one extra physical free parameter $h$ with $j=1-u-h$. In the Boolean model true copies extend uniquely and false copies extend in two ways per link. Planarity follows by placing the chain inside the variable disk. Only the original logical variables can have more than three occurrences, and their degrees before splitting are at most six, so the new modes still have bounded local support and overlap at most three. This occurrence-bounded variant preserves decision. The preceding four-clause replacement preserves exact counts.

## IM-CUBIC. A parsimonious planar cubic port with independent rational endpoints

Here both sides of the incidence graph can be made exactly cubic. Use index sets $`0,\ldots,r-1`$ separately for clauses and variables. Let $`B_r`$ for even $r$ have row $i$ incident with columns $i-1,i,i+1$ modulo $r$. Its incidence graph is the planar prism on two $r$-cycles. For example alternate clause and variable vertices on a top $r$-cycle, place the opposite type with the same index on the bottom cycle, and join equal indices. To combine two blocks $`A,B_r`$, offset the second block's indices by the size of the first, remove edges $(i,j)$ of $A$ and $`(k,\ell)`$ of the second block (in its original indices), and reconnect $`(i,\ell)`$ and $(k,j)$ across the two blocks. This 2-edge sum preserves cubicity, simplicity and planarity. Draw each removed edge on an outer face and join the two exposed pairs.

Start from $`B_4`$ and append the following three prisms with the indicated removed edges. The first listed edge uses the current accumulated indices.

| Added block | Removed edge of accumulated block | Removed edge of new block |
|---|---|---|
| $`B_6`$ | $(3,3)$ | $(5,0)$ |
| $`B_6`$ | $(2,3)$ | $(4,5)$ |
| $`B_8`$ | $(14,13)$ | $(4,5)$ |

This defines a fixed $`24\times24`$ matrix $A$. Open the edge from clause 6 to variable 5. Into that occurrence insert the external input $x$. Use local variable 5 as output $y$ for the next external clause. The open block has both terminals on its exterior face. Let $t$ denote physical local variable 23. Exact rational elimination on the other 22 variables has rank 22 and two zero residual rows for all $(1,x,y,t)$. For an explicit certificate the following are the four-tuples $(3c,3a,3b,3d)$ for each internal value $c+ax+by+dt$, in column order $`0,\ldots,23`$:
```
(3,-1,1,-6)  (0,2,-2,3) (0,-1,1,3) (0,-1,1,3) (0,2,-2,3) (0,0,3,0)
(3,-2,-1,-3) (0,-1,1,3) (0,3,0,0) (3,-2,-1,-3) (0,0,0,3) (0,1,-1,3)
(3,-1,1,-6) (0,0,0,3) (0,1,-1,3) (3,-1,1,-6) (3,0,0,-6) (0,0,0,3)
(0,0,0,3) (3,0,0,-6) (0,0,0,3) (3,0,0,-6) (0,0,0,3) (0,0,0,3)
```
Substitution yields every clause sum equal to one (replace the port entry by $x$ in row 6). The checker independently reconstructs the matrix from the three prisms and obtains the same affine parametrization by elimination.

For Boolean solutions, summing the 24 rows gives $`3\sum w_i+x-y=24`$, hence $x=y$. With ports equal the open solutions are exactly the ordinary solutions of the closed $A$. Column 16 has value $1-2t$, forcing $t=0$. Substitution into the certificate at $x=y=0$ and $x=y=1$ gives respectively the true coordinate sets
```math
 \{0,6,9,12,15,16,19,21\},\qquad \{0,5,8,12,15,16,19,21\}.
```
Thus both port values extend exactly once. This computation proves the port behavior without dependence on exhaustive search.

On each incidence of a planar cubic source, let the original variable drive $x$ of a new independent block and use $y$ in the original clause. Every old variable and each of the added variables and clauses now has degree three: the opened local variable regains its lost occurrence at the outer clause. Planarity follows by replacing each old edge in its own strip. The Boolean projection is a bijection. In a cubic source with $n$ clauses and $n$ variables, the result has precisely $73n$ variables and $73n$ clauses. Its real solution space has independent physical parameters consisting of the $n$ original $x$ bits, two of the three port outputs $y$ in each old clause, and one $t$ in each of the $3n$ boxes. The third $y$ of each clause equals one minus the previous two. Hence nullity is $6n$, every coordinate meets at most four independent modes, coefficients have magnitude at most two and denominator at most three. A mode of $t$ reaches 22 coordinates in one box. An original $x$ reaches its own site and 13 coordinates in each of its three boxes, hence at most 40. A free $y$ reaches 13 coordinates in each of two boxes, hence at most 26. All three kinds of supports have bounded graph radius. This gives the NP-hardness control with the uniform cubic apex weights of WP-APEX. It addresses localized bases with bounded overlap; the disjoint-support promise is covered by IM-PAIR. No orthogonality property of this exhibited basis is required.

The checker compared the raw pair test to complete Boolean enumeration on 80 signed affine systems with overlapping modes and extra pins, checked all eight boundary states of IM-THREE, compared Gram completion on 56 aggregated three-variable clause systems and their 1,792 Boolean evaluations, and verified the two exact covers, rational ranks and mode support sizes of the cubic port. [Finite checker](../experiments/compact_incidence_modes.py)
