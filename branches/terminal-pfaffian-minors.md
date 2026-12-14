# Three symmetric readouts as one rank-two change of an alternating matrix

Let $A$ be binary alternating and $P$ a binary label matrix on its internal indices. A support vector $x$ is admissible when $`x_i(Ax)_i=0`$ for every $i$. We seek $Px=b$. Check linear consistency first, remove dependent rows and transform a nonzero target to the first unit vector. The zero target admits $x=0$. All Pfaffians below use the convention $`\mathop{\mathrm{Pf}}\nolimits(\varnothing)=1`$.

## TP-BORDER. A compulsory terminal in a principal extension

Write $T$ for the row indices of $P$, called terminals, and form the alternating matrix $`H=\left(\begin{smallmatrix}A&P^T\\P&0\end{smallmatrix}\right)`$. There is an admissible vector of label $`e_1`$ exactly when some internal set $S$ has at least one nonsingular principal extension $`H[S\cup U]`$ with $`U\subseteq T`$, and **every** such extension includes terminal 1.

For $S$ fixed put $`Z=\ker A[S]`$ and $`D=P_S Z`$. An admissible witness exists precisely when $`e_1\in D`$ for some $S$. A kernel vector can have support smaller than $S$; its zero extension is still admissible. If a nonzero $`z\in Z`$ has $`P_Sz=0`$, choose $j$ with $`z_j=1`$ and remove $j$ from $S$. The reduced radical identifies, by extension with zero, with $`\{v\in Z:v_j=0\}`$. Indeed the $`j`$th row of the original symmetric submatrix is a linear combination of the other rows with coefficients $`z_i`$, so a zero-extended reduced null vector satisfies the missing row. Replacing any $v$ by $`v+v_jz`$ preserves its label. Hence $D$ survives the deletion unchanged, and repetition makes $`P_S`$ injective on the radical.

If this injectivity fails, every extension is singular because the invisible vector, zero on all terminals, stays null. With injectivity, a necessary condition on $U$ is that its coordinate functionals separate $D$. Conversely every basis of the coordinate functionals on $D$ gives a nonsingular extension: the terminal equations kill the radical, and in a null vector of the extended matrix the internal equations tested against the radical force the terminal coordinates to vanish first. Thus extensions avoiding terminal 1 exist precisely when the remaining coordinate functionals separate $D$, equivalently $`e_1\notin D`$. This proves both directions and gives a witness by solving $`A[S]x=0,P_Sx=e_1`$ when a successful $S$ is known.

In delta-matroid language project the family of nonsingular principal sets of $H$ onto the internal indices, first requiring terminal 1 present and then requiring it absent. Acceptance is noninclusion of the first projected family in the second. These are the terminal contraction and deletion slices when nonempty. The existential projection onto the remaining indices permits either choice for each other terminal. Ordinary delta-matroid intersection tests a different predicate. [Koana and Wahlström, STACS 2025, definitions of linear and projected delta-matroids](https://doi.org/10.4230/LIPIcs.STACS.2025.62)

## TP-UPDATE. Two unprojected matrices over four elements suffice

Assume three readouts, with binary column vectors $`p_1,p_2,p_3`$ representing their rows transposed. Let $`\omega`$ generate $`\mathbb F_4`$, with $`\omega^2+\omega+1=0`$. Write $`a\wedge b=ab^T+ba^T`$. Introduce one extra internal index $s$ and set
```math
 w=p_2+\omega p_3,\qquad K=A+\omega(p_2\wedge p_3),\qquad
 C_0=\begin{pmatrix}K&w\\w^T&0\end{pmatrix},\quad
 C_1=\begin{pmatrix}K+p_1\wedge w&p_1\\p_1^T&0\end{pmatrix}.
```
Then the three-readout instance accepts if and only if there exists a principal subset $X$ nonsingular in $`C_1`$ and singular in $`C_0`$. These are normal even linear delta-matroids, with
```math
 C_1-C_0=(p_1,1)^T\wedge(w,1)^T
```
where the arguments denote $`p_1`$ and $w$ with an extra coordinate 1. All nonbinary coefficients come from the stated three binary readout vectors.

Fix an original internal subset $S$ and abbreviate $`f_U=\mathop{\mathrm{Pf}}\nolimits(H[S\cup U])`$ on subsets of even total size. In characteristic two an alternating update by $`a\wedge b`$ changes a Pfaffian by the Pfaffian with two zero-coupled borders $a,b$. This follows by multilinear expansion: the order-two correction on indices $i,j$ is $`a_i b_j+b_i a_j`$, and all larger Pfaffians of the update vanish by rank two. It also holds after appending further border columns. A borderline repetition or linear dependence among zero-coupled border columns makes their bordered Pfaffian zero.

For even $`|S|`$ take $X=S$. The two Pfaffians are
```math
 \mathop{\mathrm{Pf}}\nolimits C_0[X]=f_\varnothing+\omega f_{23},\qquad
 \mathop{\mathrm{Pf}}\nolimits C_1[X]=f_\varnothing+\omega f_{23}+f_{12}+\omega f_{13}.
```
The order-four cross term vanishes since $w$ belongs to the span of $`p_2,p_3`$. Vanishing of the first Pfaffian enforces both absent-terminal minors zero. Conditional on that, the second is nonzero exactly when at least one present-terminal minor is nonzero. For odd $`|S|`$ take $`X=S\cup\{s\}`$. The two Pfaffians are $`f_2+\omega f_3`$ and $`f_1+\omega f_{123}`$, respectively. The $`p_1\wedge w`$ correction vanishes in the latter because the border already uses $`p_1`$. The same border criterion results. Odd-cardinality $X$ are singular in both matrices. This proves the reduction, including witness recovery by TP-BORDER.

Equivalently, one may seek any $X$ for which $`\mathop{\mathrm{rank}}\nolimits C_1[X]\gt \mathop{\mathrm{rank}}\nolimits C_0[X]`$. For such an $X$ choose a maximal nonsingular principal block of $`C_1[X]`$; its size is the full alternating rank, exceeding even the rank of the whole $`C_0[X]`$. For a general update $`U\wedge V`$ growth occurs exactly when the restrictions of $U,V$ to the radical of the original principal block are independent. Necessity follows because after a symplectic basis change dependence leaves at most one nonzero bordering row on that radical, and an alternating matrix can gain at most zero in rank unless at least two radical dimensions are removed (if one restriction is zero, the codimension-one kernel in the radical already stays null). Sufficiency follows by choosing two radical vectors with independent evaluations: the entire old nondegenerate block plus these two remains nondegenerate after the update. For example, the Pfaffian on this block is the nonzero old Pfaffian times the nonzero two-by-two border determinant.

**A binary determinant for each nonzero test.** Write $`C_j=R+\omega(a\wedge b)`$ with $R$ binary alternating. For $`C_0`$ take $`a=(p_2,1)`$, $`b=(p_3,0)`$, and for $`C_1`$ take $`a=(p_1+p_2,0)`$, $`b=(p_3,0)`$. Form the binary, generally nonsymmetric matrix
```math
 D=R+[a\ b]\begin{pmatrix}1&1\\0&1\end{pmatrix}[a\ b]^T.
```
For **even** $X$, put $`p=\mathop{\mathrm{Pf}}\nolimits R[X]`$ and $q$ equal to the Pfaffian bordered by the two restricted columns $a,b$. Then
```math
 \det D[X]=p^2+pq+q^2=N_{\mathbb F_4/\mathbb F_2}(p+\omega q).
```
To verify the identity make $`R[X]`$ first a generic invertible alternating matrix. Its inverse is alternating and the restriction $`[a\ b]^TR[X]^{-1}[a\ b]`$ has off-diagonal $q/p$. The two-column determinant lemma yields the stated three terms. Polynomial specialization removes the invertibility hypothesis. Thus one seeks an even principal subset with binary determinants $1,0$ in the two lifted matrices. Comparing these determinants for equality would also detect the reverse direction. The binary lifts may have additional odd nonsingular sets.

## TP-FOLD. The odd binary minors and ordinary principal-minor equality

Use $(p,c)$ to append one coordinate to a binary vector. Set
```math
 f=(p_1,1),\quad g=(p_2,1),\quad h=(p_3,0),\quad
 R_*=\begin{pmatrix}A&p_2\\p_2^T&0\end{pmatrix}.
```
For $`t=a+\omega b`$ in $`\mathbb F_4`$, take $`C(t)=C_0+t f\wedge(g+\omega h)`$. Its real part is $`R_t=R_*+f\wedge(ag+bh)`$. Its imaginary part is $`u_t\wedge v_t`$ with $`u_t=g+(a+b)f`$ and $`v_t=h+bf`$. Form $`D_t`$ from $`R_t,u_t,v_t`$ by the binary lift above.

For any odd subset $Y$ and general lift $D$ of $`R+\omega u\wedge v`$,
```math
 \det D[Y]=N\bigl(\mathop{\mathrm{Pf}}\nolimits(R[Y]+\mathrm{border}\ u)
       +\omega\mathop{\mathrm{Pf}}\nolimits(R[Y]+\mathrm{border}\ v)\bigr).
```
In the expansion with respect to the rank-two update, the constant determinant vanishes. The adjugate of an odd alternating matrix is $zz^T$, where $`z_i`$ is its Pfaffian after deleting $i$. This follows by the cofactor identity, or by restricting first to generic corank one and specializing the polynomial identities. Thus the linear update contributes the displayed norm. For the quadratic term, Cauchy–Binet pairs the chosen two row indices and two column indices. Unequal index pairs cancel with their transposes in characteristic two, and the equal pairs have an odd-order principal complement with zero determinant.

Let $X$ be even on the augmented ground, $`Y=X\triangle\{s\}`$, $`P'=\mathop{\mathrm{Pf}}\nolimits C_0[X]`$ and $`Q'=\mathop{\mathrm{Pf}}\nolimits C_0[X]+\mathop{\mathrm{Pf}}\nolimits C_1[X]`$. Then
```math
 \det D_t[X]=N(P'+tQ'),\qquad
 \det D_t[Y]=N\bigl((1+\bar t)P'+\bar t Q'\bigr),\qquad \bar t=t^2 .
```
To see the odd identity write $`r_f,r_g,r_h,r_{fgh}`$ for the indicated border Pfaffians of the binary $`R_*[Y]`$. The two odd bordered values for $`R_t,u_t,v_t`$ are $`r_g+(a+b)r_f+b r_{fgh}`$ and $`r_h+b r_f+a r_{fgh}`$, by the alternating rank-two update formula. The norm argument is consequently $`r_g+\omega r_h+\bar t(r_f+\omega r_{fgh})`$. If $Y$ lacks $s$ these four $`r`$'s are $`f_1,f_2,f_3,f_{123}`$ on the original odd set. If $Y$ contains $s$ they are $`f_\varnothing+f_{12}, f_\varnothing,f_{23}, f_{23}+f_{13}`$ on the original even set. These two cases give $`r_g+\omega r_h=P'`$ and $`r_f+\omega r_{fgh}=P'+Q'`$.

In the five projective directions $`t\in\mathbb F_4\cup\{\infty\}`$, where $`\infty`$ tests $Q'$, toggling $s$ therefore sends the norm test for finite $t$ to that for $`\bar t/(1+\bar t)`$. This involution fixes $`0,\omega,\omega^2`$ and interchanges $`1,\infty`$. In particular for each of the **three fixed directions** the binary determinant at every odd subset exactly repeats the desired even-subset value at its apex toggle. For two distinct fixed directions $t,u$, compare all principal minors of $`D_t,D_u`$ with the deterministic principal-minor equivalence algorithm. A mismatch exists exactly when some even support has $`(P',Q')\ne(0,0)`$ and projective zero in $`\{t,u\}`$. An unequal subset can be extracted by successively deleting indices whenever inequality persists; on an inclusion-minimal differing restriction its whole ground has unequal minors. Toggle $s$ if that ground is odd. An individual projective direction, in particular zero, is the original target. A pair test answers a union of two directions. [Chatterjee, Ghosh, Gurjar and Raj, STOC 2025, Theorem 1.2, ESTABLISHED](https://www.cse.iitb.ac.in/~rgurjar/papers/PMESTOC25.pdf)

A fixed-direction mismatch family can itself fail the delta-matroid symmetric exchange axiom. Take $A$ with edges $01,02$ and no edge $12$, give the three vertices readout columns $1,5,7$ in binary notation with $`e_1=1`$, and let the apex carry mask bit three. For the pair $`0,\omega`$, the even support masks with unequal binary determinants are exactly $5,6,9,12,15$. Comparing $6$ to $9$ at bit two, exchanging with each of the other differing bits gives $3,0,10$, respectively. All are absent. Hence intersecting two such mismatch families by a general delta-matroid intersection algorithm requires an additional representation or different ground set.

**Limits of local and weak-map tests.** In the even-$`S`$ parity the four potentially nonzero coefficients are $`(f_\varnothing,f_{23},f_{12},f_{13})`$. Every binary four-vector is attainable. When $`f_\varnothing=1`$, use an invertible alternating space of dimension six and choose the three borders to have the prescribed pairings in its symplectic frame. For instance give each border its own independent first-half coordinate and choose the second-half coordinates to realize the desired three pairings. With $`f_\varnothing=0`$ and a nonzero triple of pair coefficients, use a two-dimensional zero internal block: the pair coefficients are the three minors of a two-by-three matrix, and every nonzero alternating form in dimension three has rank two. The zero vector is obtained with all borders zero and a singular block. For odd $`|S|`$ the coordinates are the three singleton coefficients and the full three-border coefficient. Realize a nonzero singleton triple by a one-dimensional zero radical with those three border values. An additional invertible symplectic pair can toggle the full coefficient by prescribing a nonzero pairing between the other two borders after a terminal basis change. If the singleton triple vanishes, a three-dimensional zero internal block and borders of either full or deficient rank realize either full coefficient. Padding by an uncoupled invertible binary pair does not change the coefficients. The accept set consists of three points, $u=v=0$ and $`(w,z)\ne(0,0)`$ in those coordinates. Any nonzero Boolean polynomial of degree at most two on four bits has at least four ones, by induction on variables or the minimum-distance bound for binary Reed–Muller codes. Hence even an OR of arbitrarily many positive degree-two tests, each individually sound on all four-vectors, cannot decide this local support event. The two cubic tests $w(w+u)(w+v)$ and $z(z+u)(z+v)$ do suffice as a disjunction. This concerns a fixed principal support, before searching over the internal subset.

Lucas's connected-image rigidity for rank-preserving weak maps of **ordinary binary matroids** has no direct delta-matroid extension here. Already the path on three vertices and the triangle are normal connected binary even delta-matroids. Their feasible sets are the empty set together with their graph edges, so the triangle strictly contains the path's feasible family despite connectedness of the latter. Connectivity follows directly since every edge pair must lie within one direct-sum part. Their adjacency matrices differ by one alternating rank-two update. Also, equality of the two TP-UPDATE families is stronger than their containment: for example if $`p_1=0`$, target one is impossible but the other two readouts can still yield nonsingular absent-terminal extensions not represented by present-terminal ones. Source weak-map tests require their ordinary equal-rank matroid hypotheses. [Geelen, Oxley, Vertigan and Whittle, *Weak Maps and Stabilizers of Classes of Matroids*](https://www.math.uwaterloo.ca/~jfgeelen/Publications/weakmaps.pdf)

The [finite checker](../experiments/terminal_pfaffian_minors.py) verified 38,560 principal support tests across 4,322 labelled matrices. It exhausts all binary alternating matrices up to order three with all three-bit labels, then samples larger cases with two through four readouts. It independently enumerates the kernel images and terminal extension families and checks the two quaternary Pfaffians and their binary determinant indicators in the three-readout cases. The same runs check both folded parities at all four finite pencil scalars and every pair-difference query among the three fixed directions.
