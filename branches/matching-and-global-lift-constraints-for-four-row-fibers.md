# Which matching errors extend across disconnected four-row fibers?

On a connected tripartite four-row lift, the addresses of all locally possible matching errors form an explicitly computable affine space over \(\mathbb F_2\). The error sets that come from actual source words can form a strictly smaller, nonlinear set. One bounded-degree family has exactly \(32^k\) local lists and \(16^k\) realizable lists on the same satisfiable signed input. A different family has \(2^k\) choices using the clean groups alone and a unique list once matching is imposed. At \(k=96\), this recovers all 192 errors in 3,072 signed rows from the received clauses.

The input consists of a simple base triple system with two raw sites over every fiber \(i\). A base group \(e\) carries all four triples \(t\in\{0,1\}^3\) of a specified parity \(h_e\). Its literal signs are arbitrary. The fibers can be supplied or recovered from their open primal neighborhoods on both growing families below. More generally, a polynomial list of possible fiberings can be obtained on connected linear bases. All identifiability and counting statements here refer to the indicated fibering. [Four-row decoder](recovering-a-hidden-matching-from-four-row-fibers.md) · [Pairing from the signed input's scopes](propagating-fiber-pairs-from-one-site-in-a-linear-four-row-lift.md)

## The local space and the global equations

Write \(b_{e,t}=1+\#\{\text{negative literals in the row}\}\) modulo two. The raw bits are \(a_i\) and \(a_i+d_i\) on the two sites of fiber \(i\). If \(B\) is the base incidence matrix, the expected right-hand side at \((e,t)\) is \((Ba)_e+t\cdot d_e\). Call a group *odd* when its four observed \(b\)'s sum to one. Any two rows in one group share a physical site. Thus a site-disjoint error set has one error in each odd group and zero in every even group.

In an even group the two comparisons between a reference row and the rows differing in positions \(0,j\), for \(j=1,2\), determine \(d_0+d_j\). Evenness enforces the fourth observed bit. In an odd group define

\[
 \beta_{e,i}=1+\sum_{t:t_i=0}b_{e,t},\qquad
 T_{e,i}(d)=\beta_{e,i}+d_j+d_l,\qquad \{i,j,l\}=e .
\]

Indeed, the two adjusted observations \(b_{e,t}+t\cdot d_e\) at \(t_i=0\) differ exactly when the unique minority is in this pair. There is a unique minority for every \(d_e\) because the four observations have odd sum. Its three address coordinates are therefore exactly \(T_e(d)\), and their parity is \(h_e\).

Three odd groups at the same fiber are impossible under the matching requirement. Two odd groups \(e,f\) there must satisfy \(T_{e,i}+T_{f,i}=1\). These linear equations and the even-group comparisons are necessary and sufficient for a *local* explanation. Every solution \(d\) gives exactly one signed-row address in each odd group, and every pair of selected rows is disjoint. Gaussian elimination gives this affine space \(L\) and its affine location image \(T(L)\).

Choose a reference \(t^0\) in each group. With any two distinct coordinate positions \(i,j\), put

\[
 U_e(d)=b_{e,t^0}+t^0\cdot d_e+
 {\bf1}_{e\ {\rm odd}}(1+T_{e,i}(d)+t^0_i)(1+T_{e,j}(d)+t^0_j).
\]

The product equals the indicator that the minority is the reference, since the address parity fixes the third bit. The full corrected table in group \(e\) is \(U_e(d)+t\cdot d_e\). Thus the specified offsets and list extend exactly when \(Ba=U(d)\), equivalently when \(\ell\cdot U(d)=0\) for every \(\ell\in\ker B^\top\). These polynomials have degree at most two on \(L\).

A given location list extends if *some* representative \(d\) does. If \(r=\dim T(L)\), enumerate \(2^r\) representatives of the **location image** using independent images of the difference basis. For each resulting list solve the original full linear system on both raw sites, which allows all its offset representatives. This takes \(2^r\operatorname{poly}(s)\) time for \(s\) signed rows. With \(r=0\) a single such test decides and constructs the unique feasible list. When every odd group meets at most two clean components, its address depends on at most one relative component bit, so its intercept is affine. Then the list of all realizable addresses is an affine image computable in polynomial time. More generally the implementation detects affine global checks by taking all mixed differences on a basis of \(L\). [Solver](../experiments/matching_offsets_on_four_lift_components.py)

For any globally realizable matching, averaging a raw solution over the four even whole-shore flips gives ordinary loss at most \(|E|/4\) for at least one translate. Only the error rows can have zero true literals, and the even shifts make each such row all false with probability \(1/4\). Even without recovering a matching, separate input-only search attains loss \(s/12<3s/32\) on this promised class. These are verifier-word results. [Independent passage theorem](completing-the-free-fibers-of-dirty-quartets.md)

## A unique matching after the clean comparison fails

In each of \(k\ge3\) cyclic blocks take the clean rows of the base

\[
 (X_i,Y_i,Z_i),\quad(X_{i+1},Y_i,Z'_i),\quad
 (A_i,Y_i,C'_i),\quad(X_i,G_i,C''_i),\quad
 (X_i,B'_i,H_i),\quad(X_i,B''_i,C_i).
\]

The positions in each triple belong to the three respective shores. Primed names are private. Add two odd groups \((F_i,G_i,H_i)\) and \((A_i,G_i,C_i)\). Mark one row in each, using opposite sites of \(G_i\). No other marked rows intersect. Choose any planting, make every unmarked row have odd literal truth there, and give marked rows two true literals. This constructs a perfect signed word. The base is linear and connected with maximum degree five, and the printed source has \(32k\) signed rows and physical degree at most ten.

Every fiber except the \(F_i\) belongs to the connected clean component. In directions from the planting the clean differences are a common bit on that component. Each independent toggle on \(F_i\) changes the first odd address at \(G_i,H_i\) and leaves the second address fixed. The clean-only image therefore has dimension \(k\). The matching comparison at each \(G_i\) fixes that relative bit. The resulting location image is a singleton containing the planted errors. On these bases the neighborhood pairs can be recovered directly. For example, within each shore every leaf has its own neighbor pair by linearity, and the displayed non-leaf neighborhoods distinguish their block and role. Adjacent vertices have different open neighborhoods, and vertices on different shores have neighbors in the other's shore.

## A nonlinear loss of half the local lists per block

A clean module has three shores of five fibers indexed by \(\mathbb Z/5\). Include \((a,b,2b-a)\) for every \(a\ne b\), each with lift parity zero and received parity right-hand side zero. Its clean graph is connected. Its high bits are constant on each shore, with their three constants summing to zero. To verify the latter, compare the rows at \((a,b)\) and \((a+2h,b+h)\). This equates the increment of the first shore to the increment of the second for all \(b\notin\{a,a+h\}\). Any two choices of \(a\) have an admissible common \(b\). The first increment is constant and is zero on summing around the odd cycle for any \(h\ne0\). Both other shores are then constant as claimed.

Take six disjoint modules \(X_0,X_1,Y_0,Y_1,Z_0,Z_1\). Add four odd base groups with module indices \((X_i,Y_j,Z_{i+j})\) for \(i,j\in\mathbb F_2\). Use a distinct fiber at every one of the twelve incidences, always from the indicated global shore. Give the four groups lift parity zero and a single \(b=1\) at address \(000\). These planted errors are disjoint. Choosing one or three true literals on each \(b=0\) row and two on each \(b=1\) row makes the zero word perfect. A site switch carries the construction to an arbitrary planted word.

Let \(u_M\) be the common twin difference in module \(M\) in planted coordinates. All six are locally free. At a crossing triple with differences \(x,y,z\), evaluation at the planted error row gives

\[
 U(x,y,z)=1+{\bf1}_{x=y=z}=x+y+z+xy+xz+yz .
\]

The six exported high bits, one per module, are otherwise independent because the other two high shore values can absorb any export. The four crossing rows have exactly one dependency, their sum. Indeed, each module appears twice and its two rows must either both occur in a dependency or both be absent. These pairs connect all four rows. In the sum, the linear terms cancel and every pair between unlike module shores occurs once. With \(X=u_{X_0}+u_{X_1}\) and analogously \(Y,Z\), consistency becomes exactly

\[
 XY+XZ+YZ=0.
\]

Exactly four of the eight contrast patterns satisfy it, those of weight zero or one. This zero set is nonlinear. The local address list determines all six module differences up to a single common shift, since each triple determines all its relative differences and the four triples connect the modules. The contrasts are invariant under this last shift, so a rejected list has **no** globally feasible representative. There are \(2^5=32\) distinct locally matched lists and 16 globally feasible ones.

Join \(k\) copies in a path by identifying one previously unused first-shore fiber of \(X_0\) across each seam. Use different fibers for its two seams in an interior block. This preserves linearity and connectedness and gives maximum physical degree sixteen. A block's common shift in \(d\) preserves all its addresses and high equations because every row has lift parity zero. An even whole-shore flip can also set its first-shore high bit arbitrarily. Starting at one end, these choices match both bits at each shared fiber. The local counts and the realizable counts therefore multiply. There are \(496k\) signed rows. The five-coordinate module omits precisely the equal-index neighbors in each other shore, which distinguishes fibers. The extra crossing rows use at most one new neighbor in each shore at a port, and the two sides of a seam have their own internal neighbors. These additions preserve the distinction.

Under a **uniform proposal over locally matched error lists**, exact feasibility succeeds with probability \(2^{-k}\). For the uniform target on globally realizable lists the reverse second moment \(\sum_E P(E)^2/Q(E)\) is exactly \(2^k\). Selection among \(T\) such trials has cost at least \(2^k/T\) for any target supported on realizable lists, by the union bound and Cauchy–Schwarz. This concerns retaining sampled error locations. The construction has a separate efficient blockwise uniform sampler for its valid lists by drawing the five local location bits conditional on the displayed contrast test and gluing.

## When every group is odd

Every occupied fiber then has degree at most two in the base. In a connected component any nonempty base dependency must include both groups at every touched fiber. It therefore uses the whole component, which must have degree two everywhere. Components with a degree-one fiber have independent rows and every local list extends.

For a two-regular component with \(m\) groups, \(m\) is even. Fix one local representative \(d^0\) with addresses \(p_e\). For a homogeneous change \(v\), matching forces \(\sigma_e=\sum_{i\in e}v_i\) to be a common bit \(\sigma\) on the component. Calculation at \(p_e\) gives the intercept change

\[
 p_e\cdot v_e+\sigma+\sum_{i<j\in e}v_i v_j .
\]

Summing the first terms gives \(\sum_i v_i\) because the two selected sites at each fiber are opposite. If \(w_e\) is the integer number of ones in \(v_e\), the last term is \(\lfloor w_e/2\rfloor\bmod2\). Summing it gives \(\sum_i v_i-(m/2)\sigma\) modulo two. Thus the whole obstruction changes by \((m/2)\sigma\). If \(4\mid m\), the check is constant. Otherwise the common flip of every \(d_i\) preserves all locations and toggles the check. Consequently on every consistent all-odd input **every** locally allowed matching list lifts. Computing a single global check per two-regular component also decides arbitrary all-odd data.

## Reproduction

Run the checker from the repository root.

~~~sh
python3 experiments/check_matching_offsets_on_four_lift_components.py
~~~

It checks 128 local majority tables, 8,192 shared-site equations and the original signed rows after permuting names, rows and literal order. At \(k=3,17,96\) it recovers \(6,34,192\) errors respectively and scores both full native witness printings on 4,224, 23,936 and 135,168 clauses. For one nonlinear block it solves the entire raw system independently for all 32 local choices. Two joined blocks give exactly 256 feasible lists out of 1,024, including 17 independent full-system checks. The six-group all-odd example has 16 feasible lists, each represented by offsets that fail or pass its check. The four-group control checks both values of the constant obstruction. [Executable controls](../experiments/check_matching_offsets_on_four_lift_components.py)
