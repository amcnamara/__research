# Counting ordered clause packets on planar faces

Reading two successive marked edges in their printed order gives an exact polynomial-time cold partition and an exact expected-polynomial sampler when the private transfers between groups have rank one and the groups fit on planar faces. Reversing each group on a connected grid changes the native minimum from zero to \(3g\) on \(46g\) proper ternary clauses, while every retained edge keeps its signed transfer type. For three-edge groups the four-terminal Pfaffian test can fail. A positive rational replacement still decides the original gap on every such layout made from the registered five- and thirteen-row packets. A connected YES family separates this decision estimate from polynomial importance sampling with local planar replacements. [Signed transfer matrices and the earlier count-only readout](counting-signed-edge-types-around-a-private-clause-cycle.md)

## The literal reduction to faces

Split the proper printed clauses into a connected retained pair core and a cycle of private two-state links. As in the earlier compiler, compute *all* Walsh characters of eight times the retained failure count and require only pair or field terms to survive. A common fixed spin supplies the field anchor when needed. Free old variables retain their multiplicities. Supply groups of two or three consecutive distinct marked core edges on a simple face path \((x_0,\ldots,x_d)\), where \(d=2,3\). Multiple groups may share a face if their gadgets embed simultaneously. The decomposition, path orders and clauses are inputs to the certificate.

Every marked link uses its two core endpoints, successive private state bits and boundedly many private helpers. An unmarked separator between groups reads only its own adjacent state bits and helpers. The compiler checks these incidences, disjointness of all private sites except the successive shared state bits, distinctness of the marked core edges and closure of the state cycle. Enumerating the local clauses at the requested activity \(t>0\) gives positive two-by-two matrices after summing the helpers. On a marked link require the matrix to depend on its endpoints only through their difference \(b\), giving a matrix \(K^b\). On each separator check \(R_{00}R_{11}=R_{01}R_{10}\) and factor the actual table as \(R=u v^\top\), taking \(u=(R_{00},R_{10})^\top\) and \(v=(1,R_{01}/R_{00})^\top\).

The sum around the private cycle is its ordered trace. For a group following separator \(j\), set
\[
 f(b_0,\ldots,b_{d-1})=v_j^\top K_0^{b_0}\cdots K_{d-1}^{b_{d-1}}u_{j+1}.
\]
Multiplying these factors over all groups gives the exact trace, including every separator scalar. Each \(b_i=x_i\oplus x_{i+1}\). Consequently the boundary table is invariant under simultaneous spin reversal. The named private sites still have their original joint conditional given the core. An ordinary two-state backward transfer samples the initial state from the diagonal of the whole product and then each next state and helper word with its literal weight times the remaining suffix.

## A positive four-terminal table and its optimal planar replacement

For three path differences write \(v_i=f(b_0,b_1,b_2)>0\) with \(i=b_0+2b_1+4b_2\). Define
\[
 A=v_0v_7+v_2v_5,\qquad B=v_1v_6+v_3v_4 .
\]
Take the normalized binary Fourier transform \(c_S=2^{-4}\sum_x f(\Delta x)(-1)^{\sum_{j\in S}x_j}\) in the displayed cyclic terminal order. All odd entries vanish. The four-terminal identity has defect
\[
 c_\emptyset c_{0123}-c_{01}c_{23}+c_{02}c_{13}-c_{03}c_{12}=(A-B)/8. \tag{1}
\]
For a direct verification let \(G_b(a,c)=f(a,b,c)\) and \(H=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)\). The first two products on the left form \(\det[H(G_0+G_1)H]/64\). The last two give the negative of the same expression with a minus sign between the two matrices. Expanding the two determinants gives (1). Thus \(A=B\) tests the exact identity on the original positive weights.

Among all positive tables \(v'\) satisfying the identity in this order, the least attainable pointwise error in \(\log_2\) weight is exactly
\[
 \delta_*=\min_{v'}\max_i|\log_2(v'_i/v_i)|=\tfrac14|\log_2(A/B)|. \tag{2}
\]
Indeed, changing every weight by a factor at most \(D\) in either direction changes either complementary-product sum by at most \(D^2\) in either direction. Equality of the new sums requires \(D^4\ge\max(A/B,B/A)\). Put \(s=(B/A)^{1/4}\). Multiply entries with \(b_0=b_2\) by \(s\) and the four others by \(s^{-1}\). Each product in \(A\) receives \(s^2\) and each in \(B\) receives \(s^{-2}\). This realizes equality in both the identity and the bound.

The estimator uses only rationals. Compute a dyadic \(s'\le s<(1+2^{-p})s'\) by scaling the rational fourth power and applying two integer square roots. Use \(s'\) in the preceding prescription and further multiply entries with \(b_0=b_2,\ b_1=1\) by \((B/A)/(s')^4\). Each product in \(A\) contains exactly one such entry. The corrected identity is exact, and the ratio to the real optimal table lies within \((1+2^{-p})^3\) in both directions. With \(p=16+\operatorname{bitlength}(g)\) for \(g\) groups, the product of these extra factors is smaller than 2. The evaluator records the actual maximum rational ratio of every replacement and their product \(D_{\rm all}\). For any original retained-edge pins,
\[
 Z_{\rm calc}/D_{\rm all}\ \le Z_{\rm true}\le\ Z_{\rm calc}D_{\rm all}.
\]
Equation (2) optimizes the certificate on one disk. The actual global errors can depend on correlations between its boundary and those of other disks.

## The signed planar contraction

For any local table divide its Fourier coefficients by \(c_\emptyset>0\) and retain this scalar. In the spin sum every site contributes an even-parity tensor and an overall factor two. A field anchor is fixed by removing its extra factor two. Degree-two and degree-three face tensors are always realizable. Associate a port with every terminal and let an external matching edge cover a port exactly when its Fourier index is zero. If a pair of ports \(i,j\) is available internally, give the edge joining them weight \(w_{ij}=c_{ij}/c_\emptyset\). This supplies every possible even entry through arity three.

At arity four put two interior vertices \(l,r\) between cyclic ports \(0,1,2,3\). Give \(lr\) weight one. Join 0 and 1 to \(l\) with weights \(w_{02},w_{13}\), and join 2 and 3 to \(r\) with weights one. Along the rim give edges \(01,23,03,12\) respective weights \(w_{01},w_{23},w_{03}-w_{02},w_{12}-w_{13}\). The empty-port mass is one. Each two-port mass is \(w_{ij}\). With all four ports available the matching sum is \(w_{01}w_{23}-w_{02}w_{13}+w_{03}w_{12}\), exactly the required entry when (1) vanishes. Negative internal weights are permitted. The original spin table remains positive.

The identity is necessary for signed dimer disks too. Superpose a pair of matchings with complementary available port sets. The open alternating paths pair the four ports without crossing. Choose the first matching to omit port 0. Switching the colors of the path avoiding 0 gives a weight-preserving involution from the terms of \(c_\emptyset c_{0123}+c_{02}c_{13}\) to those of \(c_{01}c_{23}+c_{03}c_{12}\). Closed alternating components retain their colors. This proves necessity with the same cyclic signs.

The executable checks planarity of the assembled graph with its spin hubs, obtains their incidence rotations, and splits each hub into a path of ternary parity checks inside its disk. Each even external pattern has one admissible internal parity word. Summing the signed dimer weights uses a plane odd-face orientation and a rational skew Pfaffian. The perfect-matching orientation sign is common before the signed weights are inserted. Thus the absolute value of the final Pfaffian gives the desired nonnegative spin mass with its recorded scalars. The calculation supports any supplied pins on retained differences by zeroing their forbidden core edge weights. Rational skew elimination has polynomial bit complexity by clearing denominators and the minor bounds for its pivots. Local Fourier evaluation and graph size are polynomial at bounded packet size. The implementation takes a positive rational eighth root of the activity, including the required \(t=2^{-256}\).

With exact face tensors, self-reducing on the retained spanning tree and restoring the private conditional gives complete native cold words in expected polynomial time. With fitted faces the same program samples the fitted core and then the true private conditional. The partition comparison above is the certified result for that case.

## A test on the middle link

For three links direct multiplication gives \(G_b=L M_b R\), with rows of \(L\) the two possible incoming messages from the first link, columns of \(R\) the two outgoing messages from the third, and \(M_b=K_1^b\) the middle link. The Fourier defect is
\[
 \det L\,\det R\,\big[\det(M_0+M_1)-\det(M_0-M_1)\big]/16. \tag{3}
\]
An end of rank one or a zero middle mixed determinant therefore suffices for all the other positive messages. For a native exact four-terminal control, introduce a helper as a noisy XOR copy of its two core endpoints, and use another four XOR clauses on this helper and the two private states. Add four clauses giving the cost of a one on the left state. Summing the helper gives a row-weighted matrix with diagonal \(1+t^2\) and off-diagonal \(2t\) at \(b=0\), with these two values exchanged at \(b=1\). Both the sum and difference of the resulting two matrices have rank one. All six pair Fourier entries and the four-site entry are nonzero in the literal test.

To bound the two adverse alphabets, apply the complementary-product repair to the entries \(M_b(a,c)\) themselves, viewing them as a three-bit table. A positive middle repair of distortion \(D\) distorts each entry of \(L M_b R\) by at most the same factor, and (3) makes the repaired face exact. For the five-row type the two middle matrices are \(M_0\) and \(\operatorname{diag}(t,1)M_0\operatorname{diag}(t,1)\), with diagonal product \(2(1+t)\) and off-diagonal product 4 in \(M_0\). Their ratio \(A/B\) is \((1+t)(1+t^2)/(4t)\). For the thirteen-row type the two preferred endpoints are opposite. The diagonal to off-diagonal product ratio in \(M_0\) is \((1+t)/2\), and the additional wrong-state penalties for \(b=1\) act on opposite bits. Its ratio is \(t(1+t)/(1+t^2)\). Both types have \(\max(A/B,B/A)\le1/t\) at \(t=2^{-256}\). Thus the true four-terminal optimum costs at most 64 bits for every positive exterior. The algorithm fits the **contracted face** and can cost much less. With squared unary separators all eight three-letter words in each alphabet fail (1) at this activity. In the five-row fixtures every computed fit costs less than one bit.

For \(g_4\) failing groups made of these packets, the global log error is at most \(64g_4+1\) bits, and each such group contributes at least 15 proper rows. This fits the additive \(6m\)-bit budget. More generally, arbitrary supplied groups admit the same decision whenever their computed product of rational distortions meets that budget. On the original promise \(Z\ge1\) on YES and \(Z\le2^{3m}t^{m/16}=2^{-13m}\) on NO when at most \(3m\) old sites are declared. Comparing \(Z_{\rm calc}^2\) with \(2^{-13m}\) decides the two cases directly.

## A growing pair with identical marked edge types

Use the clockwise boundaries of the black squares of a checkerboard grid. At each directed edge \(u\to v\) use two complementary-pad ternary clauses charging one for the corner \(y_u=1,y_v=0\), where \(y\) is the original spin switched on one bipartite shore. The directed graph is balanced, so its cost is half the number of *equal* neighboring original spins. Every black face supplies two paths of consecutive edges, together covering the four edges. The two local face tensors fit on either side of the diagonal joining the shared ends of the paths. There are \(g\) groups, \(2g\) distinct core edges and \(4g\) core clauses.

On each two-edge path assign the original thirteen-row type \(A=(0,1)\) to its first edge and \(B=(1,0)\) to its second. A type \((a,c)\) has loss \((1+b)([h_L\ne a]+[h_R\ne c])+[h_L=h_R=z=0]\) on marked difference \(b\). In the first printing follow the path in order \(AB\). In the second follow it backwards in order \(BA\), keeping the type of each named edge. Between groups print a rank-one separator with cost \(2(h_L+h_R)\), independent of its single helper. This uses sixteen proper rows by printing its eight possible false corners with multiplicity equal to the desired cost. The full instance has \(m=46g\) rows. All variables have bounded occurrence.

In the first order choose a checkerboard core, private path states \(0,1,0\), and helpers one. Every clause passes. In the second order each group wants private end states 1 and middle state 0. Each end can either pay 2 to the separator or \(1+b\) to its own link. Setting the middle state to zero and helper to one attains the independent minima. At a core with marked differences \(b_e\), the complete optimum over private states and helpers is
\[
 \tfrac12\sum_e(1-b_e)+\sum_e(1+b_e)
       =3g+\tfrac12\sum_e b_e .
\]
The constant original core attains \(3g>m/16\). The retained rows, marked type on each named edge and every unordered count agree between printings. Each marked direction occurs as a pure pair coefficient of its own link. The retained and residual spans thus have common rank \(V-1\) on the connected \(V\)-vertex core. Its interior grid has growing width. This pair requires the order information to decide the promise.

A mixed family uses a three-edge group of five-row type \(AAA\) on every sixteenth black face, leaving the fourth edge unmarked. Give both ends of this group preferred value 1 in their incident separable resets. For \(g\) ordinary two-edge groups and \(h\) substituted faces the row count is \(46g+39h\). The first printing still has a perfect checkerboard word by using states one throughout each substituted group. In the second, the ordinary groups and their allocated retained edges alone cost at least \(3g\). With \(h=\lfloor B/16\rfloor\) for \(B\) black faces and \(g=2(B-h)\), \(48g\ge46g+39h\). These are opposite original promises with an extensive set of failed face identities. The certified approximation covers both.

## A decision estimate with an exponential sampling cost

Take a chain of distinct squares. At each of its four edges \(uv\) print both ordinary clauses defining \({\rm NAE}(u,v,y_e)\) with a fresh core spin \(y_e\). Summing \(y_e\) gives \(1+t\) at equal endpoints and 2 at unequal endpoints. Connect consecutive squares by an ordinary equality pair interaction with a free pad. On three consecutive sides of each square use five-row type \(BBB\) and the rank-one resets preferring both ends one at strength two. All squares with boundary zero, all \(y_e=1\), and all private states and helpers one give a literal satisfying word. There are \(39k+4(k-1)\) proper clauses on \(k\) squares.

The three local differences give a word \(i\in\{0,\ldots,7\}\). After summing the true remaining variables, their law is \(p^{\otimes k}\). Indeed the reset factors split, and summing the two global orientations per square along the chain gives the same bridge mass for every tuple of differences. The local nonzero-activity law \(p\) has
\[
 |p_0p_7+p_2p_5-p_1p_6-p_3p_4|>1/64.
\]
With one boundary spin fixed and the reset helper multiplicity divided out, the zero-loss counts are \((17,20,4,4,20,4,4,16)\). Their normalized defect is \(128/7921\). For each fixed difference word the four core helpers and eight private bits have at most \(2^{12}\) assignments. Adding the positive-loss words changes the normalized probability vector in \(\ell_1\) by at most \(2^{16}t\). The displayed signed quadratic is 1-Lipschitz in \(\ell_1\) on probabilities because each coordinate occurs once and its partner is at most one. The strict bound follows at the registered activity.

Consider any proposed chart using a positive planar Pfaffian disk in the same cyclic order on each square. It may have arbitrary weights per square, arbitrary pair weights on the four sides and spin-flip invariant bridge weights on the chain, and arbitrary completion after the difference draw. Its projected law is a product of single-square distributions \(q_i\) satisfying (1). Multiplying by a side factor preserves (1), since each complementary product contains both values of that side, including the closing side with difference \(b_0\oplus b_1\oplus b_2\). Unnormalized nonnegative tables with some zero atoms obey the same closed identity. The native \(p\) is thus at total variation distance at least \(1/128\) from each \(q_i\). The squared affinity of one square is at most \(1-1/16384\). Affinity multiplies across squares, and its value against a mixture is at most the sum of component affinities weighted by the square roots of the mixture weights. Hölder's inequality and marginalization give the full reverse moment bound
\[
 C_{\rm full}\ \ge\ \frac{(1-1/16384)^{-k}}{(\sum_j\sqrt{w_j})^2}.
\]
This is exponential for any polynomial library of these charts. The rational fitted proposal has one-square moment \(1.0216146653\ldots\) in the literal control. The statement prices this square-by-square proposal class. Joint sampling of the chain itself is elementary by its decomposition.

The checker verifies 300 rational optimal-disk comparisons and middle-link factorizations, 112 independent Pfaffians, 18,432 literal assignments for three local models, 24 pinned masses, 12 complete native draws and all 32,768 fixed-spin assignments of the YES square. The pure grid controls have common ranks 3, 6 and 22. On the mixed 1,603-row grid of common rank 46, the two fitted log partitions round down to 178 and −26,252 bits. Both have certified error below one bit. The optional large check recomputes those two full contractions. [Face Pfaffian and optimal rational replacement](../experiments/planar_face_spin_weights.py) · [Printed-row compiler and sampler](../experiments/ordered_clause_packets_on_planar_faces.py) · [Literal controls](../experiments/check_ordered_clause_packets_on_planar_faces.py)

    python3 -B experiments/check_ordered_clause_packets_on_planar_faces.py --large
