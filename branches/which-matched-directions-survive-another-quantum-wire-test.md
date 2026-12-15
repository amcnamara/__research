# Which matched directions survive another quantum wire test?

[The algebraic stopping rule](where-the-two-square-tests-stop-on-entangled-pencils.md) gives a rank-two entangled support where no square removes anything, and a regular pencil where two steps suffice.

Take a fixed finite bipartite state $`\rho`$ with marginals $`a,b`$, restricted to their supports. Two placements $`W,Y`$ of a wire of dimension $m$ use local isometries on $n$ copies and their own arbitrary finite shared pure resources independent of the input. Keep all work. The wire is produced on the left in $W$, on the right in $Y$. Define
```math
 L=(W-Y)^\dagger(W-Y),\qquad e^2=\mathrm{Tr}(\rho^{\otimes n}L),\qquad
 d=\mathrm{Tr}((a\otimes b)^{\otimes n}L).
```

**Result.** Suppose the support of $`\rho`$ is spanned by a product vector and one entangled vector of Schmidt rank $r$. Then absence of a nonconstant bit read perfectly in common by local measurements is equivalent to $`d\to0`$ whenever $`e\to0`$ for a fixed qubit wire, uniformly in the number of copies and both resources. In the absence case, for some $`t\le 2r-1`$ determined by the support, all wire dimensions satisfy
```math
 d\le C_\rho m^{\,9/14-8^{-t}/7} e^{\,2/8^t}
 \quad(0\le e\le1). \qquad (1)
```
With $t$ the number of strict steps, the same estimate holds whenever the finite descent below reaches the scalars in $t$ steps. A common bit itself gives two equal descriptions on the true state which disagree on independent marginals. The proof uses the [single-copy equivalence with matched orthogonal projections](when-moving-a-wire-preserves-agreement-on-independent-memories.md#what-is-matched-exactly).

The [earlier two tests](two-different-projection-tests-on-a-moving-quantum-wire.md) handle the case of central adjoint-closed parts in one step. Here the first tests can miss a shared oblique projection even when both are chosen optimally. The order can be arbitrarily large. [Sremac, Woerdeman and Wolkowicz, Fact 2.2](https://arxiv.org/pdf/1908.04357#page=5) state Sturm's error rate by singularity degree for a fixed spectrahedron. We need a bound independent of the ambient tensor and resource dimensions. Only the testing spaces below are fixed.

## The descent

Identify the matched pairs
```math
              (X\otimes I-I\otimes X')\sqrt\rho=0
```
as a single Hilbert space $`\mathcal M`$ by the column inner product $`\mathrm{Tr}(aX^\dagger Y)`$, which agrees with the mate inner product. Start at $`V_0=\mathcal M`$. Each step acts on a subspace $`V=V_l`$ containing identity. On either side, in its own local coordinates, choose a Hermitian matrix $H$ with
```math
             \mathrm{Tr}(HX)=0,\qquad
             \mathrm{Tr}(HX^\dagger X)\ge0\quad(X\in V).
```
Allow zero. Write $K$ for the null space of the second form. Define
```math
      D_H=V\cap\mathrm{span}\{Y^\dagger X:Y\in V,\ X\in K\}.
```
It contains $K$ and hence identity. Pull the two subspaces $`D_H`$ back to the paired space and let $`V_{l+1}`$ be their intersection. At a strict step let $`P,Q`$ be the orthogonal projections onto the respective complements of $`D_H`$ inside $V$, extended by zero outside $V$. For the projection $R$ onto $`V_l\ominus V_{l+1}`$, finite dimension gives
```math
                        P+Q\ge gR,\qquad g\gt0.
```
Only the chosen local tests enter $g$. All choices may be fixed before taking any copies. Any matched pair of orthogonal projections survives every step since its square equals itself. Thus reaching the scalars excludes a perfect common bit.

Why use $`D_H`$? For any unit $`X_i`$ in its complement in $V$, complete a column-orthonormal basis of $V$ starting with $I$ and including $`X_i`$. Trace duality extends its coordinate functional to $`\mathrm{Tr}(\,\cdot\, F)`$ annihilating the entire span in the definition of $`D_H`$. The compression $N$ of the corresponding label test has entries $`\mathrm{Tr}(X_j^\dagger X_k F)`$. Its identity row reads precisely coordinate $i$, and it kills $K$. Therefore the compressed form of $H$ dominates a positive multiple of $`N^\dagger N`$. This gives the [extra label output inequality (4)](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#a-norm-test-for-one-matched-direction) with the current plane $V$ throughout. Closure of $V$ under multiplication is unnecessary.

## Counting all positions at once

Use the [open contractions and two correlation norms](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#two-correlation-norms), including the [geometric endpoint premise](how-many-independent-copies-change-a-moving-wire.md#where-common-randomness-differs). In particular $`0\lt\nu\lt1`$ bounds the centered geometric correlation. In the column singular bases let $`f,b_*`$ be the two coefficient arrays with the input Schmidt weights already included. Let $`u_l`$ be their combined squared mass outside $`V_l^{\otimes n}`$, and put $`E_l=u_l+\sqrt m\,e^2`$. The original word costs give $`u_0\le C_\rho e^2`$. For $`0\lt e\le1`$ take $`k\ge1`$ of order $`1+\log(1/e)`$ with $`\nu^{k+1}\le e^2`$.

For any set $J$ of live sites repeat [the norm test leading to (6)](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#a-norm-test-for-one-matched-direction) with $`V_l`$ at each live position. The original contraction $T$ still has input and output spectator weights $`a_{\bar J}\otimes\eta`$ and $`a_{\bar J}\otimes\omega`$, respectively. Here $`a_{\bar J}=a^{\otimes|\bar J|}`$, and $`\eta,\omega`$ are the two original Schmidt probability lists. The other contraction $U$ uses marginal $b$ and reverses the lists. Project only the comparison vector $`\Theta`$ onto the current live plane and counts at most $k$. The discarded norm obeys
```math
             \delta^2\le u_l+e^2+2\sqrt m\,\nu^{k+1}\le 3 E_l .
```
The last two terms pay the full support tail using the original geometric estimate (3). The clipped second moment is still $`O_\rho(\sqrt m)`$ since within each support we only decrease mass. All the singleton coordinates tested survive the projection. Thus the old expansion bounds the squared vacuum output by
```math
        C_\rho(e^2+\delta+m^{1/4}\delta)
                     \le C_\rho m^{1/4} E_l^{1/2}.
```
Taking a square root and testing against the spectator matrix of Hilbert–Schmidt norm $`\sqrt m`$ gives
```math
 G_{J,P}(T)\le C_\rho m^{5/8} E_l^{1/4},\qquad
 G_{J,P}(U)\le C_\rho\sqrt m .
```
The second inequality uses the unchanged row and column budgets. For $Q$ interchange sides. In particular all spectator positions remain unrestricted in these quantities.

For a nonempty centered support $S$ and $`j\in S`$, let $`v_{P,S,j}`$ be the true overlap on $S$ restricted to $P$ at $j$ only. The [singleton Cauchy estimate](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#one-designated-site-per-support) gives
```math
 \sum_{S,j:\ S\cap J=\{j\}}\nu^{1-|S|}|v_{P,S,j}|
      \le \sqrt{G_{J,P}(T)G_{J,P}(U)} .
```
This sum can include **every** marked position. For a given $J$ each support still occurs at most once, and different remaining supports are orthogonal in the spectator geometric norm for a fixed singleton. Retain sites independently with probability $`1-\nu`$. Each specified pair $`S,j`$ occurs with probability $`(1-\nu)\nu^{|S|-1}`$. Hence, also paying for $Q$,
```math
 A=\sum_{S,j}(|v_{P,S,j}|+|v_{Q,S,j}|)
                 \le C_\rho m^{9/16} E_l^{1/8} .
```

On each support keep the two full matched coefficient vectors $`x_S,y_S`$ in $`\mathcal M^{\otimes n}`$, and let $`c_S`$ be its word cost plus its combined unmatched mass. Then $`\sum c_S\le e^2+u_0`$. The [projected distance expansion](two-different-projection-tests-on-a-moving-quantum-wire.md#one-position-and-two-payments) gives
```math
 g(\|R_j x_S\|^2+\|R_j y_S\|^2)
 \le 2c_S+2(|v_{P,S,j}|+|v_{Q,S,j}|).
```
Indeed the two squared projected differences are each bounded by the word cost. The difference of each marked overlap from its full matched contribution is at most half the unmatched mass, since the other slots split orthogonally into matched and unmatched singular directions. Thus the only error repeated for each mark concerns the **original** word costs and unmatched mass.

The sum of the $`R_j`$ dominates the projection onto $`V_l^{\otimes n}\ominus V_{l+1}^{\otimes n}`$ by counting positions in the difference space. Sum on supports of size at most $k$, using the original tail on the rest. This gives
```math
 g u_{l+1}\le g(u_l+e^2+2\sqrt m\,\nu^{k+1})
                   +2k(e^2+u_0)+2A .
```
[Lean checks](../lean/AllSitesInAMatchedSubspace.lean) verify the all-position cancellation and this finite aggregation given the support inequalities. Since $`E_l\le3\sqrt m`$ and $`ke^2=O(e^{1/4})`$,
```math
 E_{l+1}\le C_\rho m^{9/16} E_l^{1/8},\qquad E_0\le C_\rho\sqrt m\, e^2 .
```
Iteration and $`d\le e^2+u_t`$ at the scalar plane prove (1). At exact agreement apply the estimates with any positive upper bound on $e$ and take its limit.

## A product vector and a Schmidt block

Use the coefficient-matrix convention $`XP=P(X')^{\mathsf T}`$ for each vector $P$ in the support. Write the entangled vector in Schmidt bases as a positive diagonal $r$-by-$r$ block $B$, padded by zero outside its local spaces. Write the product as $`p q^{\mathsf T}`$. Each local space is just the Schmidt space and, if needed, one extra direction. Scale the product factors so that any extra coordinate is one. Use $`p_*,q_*`$ for their Schmidt coordinates.

Matching on the product fixes the same eigenvalue $`\alpha`$ on $`p,q`$. After subtracting $`\alpha I`$ at both ends, the actions restricted to the Schmidt spaces map into those spaces and are
```math
                 T,\qquad B T^{\mathsf T} B^{-1}.
```
If $p$ has an extra coordinate, the extra column is $`-T p_*`$. Otherwise $`T p_*=0`$. Use the corresponding rule on the right. This parameterizes *all* matched pairs because these are exactly the two matching equations.

Consequently $T$ runs over the rectangular block spanned by $`x y^\dagger`$ with $`x\in U,y\in V`$, initially with both subspaces equal to $`\mathbb C^r`$ except for the following restrictions.
* If $p$ is inside, restrict $V$ to $`p_*^\perp`$.
* If $q$ is inside, restrict $U$ to $`(B^{-1}\overline{q_*})^\perp`$.

Here $`U,V`$ refer to Schmidt subspaces only. For a nonzero rectangle the full physical spaces on either side have the form
```math
      \mathbb C I+\{T_0:T_0=P_G T_0 P_D\}.
```
Here $`P_Z`$ is orthogonal projection onto $Z$, and $D$ is the allowed input space, $G$ the output space. On the left $`G=U`$ and $D$ consists of the vectors $`y\in V`$ extended by the coordinate $`-p_*^\dagger y`$ if needed. On the right $`G'=B\overline V`$, and $`D'`$ consists of $`B^{-1}\overline x`$ for $`x\in U`$ extended by the corresponding rule using $`q_*`$. In particular $`D,D'`$ are proper since the product factors are killed. The dimensions obey
```math
                 \dim G=\dim D',\qquad \dim G'=\dim D .
```

On either side use
```math
 H=P_{G^\perp}-\frac{\dim G^\perp}{\dim D^\perp}P_{D^\perp}.
```
It annihilates the whole space in trace pairing and its square test on $`\alpha I+T_0`$ is $`\|T_0P_{G^\perp}\|_2^2`$ in Hilbert–Schmidt norm. Thus the kernel replaces $D$ by $`D\cap G`$. This kernel equals $`D_H`$. Indeed every product $`Y^\dagger X`$ in the definition acts as a scalar on $`G^\perp`$, since both the nonscalar part of $X$ and the adjoint nonscalar part of $Y$ vanish there. For an element of the original rectangle this forces $`T_0 P_{G^\perp}=0`$, as its range is in $G$. The case $`G^\perp=0`$ is immediate. Furthermore **every admissible square** vanishes on this kernel. Its trace annihilation on the rectangle forces $`P_D H P_G=0`$. When $`T_0`$ is supported on the input $`D\cap G`$, its adjoint square is in the rectangle too.

The left test thus restricts only $y$, the right test only $x$. Their intersection is the new rectangle with the two respective restrictions applied. To see this for arbitrary sums, identify the parameter space with $`U\otimes\overline V`$ and take the two subspace restrictions on the separate factors. If no dimension falls, then $`D\subseteq G`$ and $`D'\subseteq G'`$. The exchanged dimensions force equality at both ends. The units of the two rectangular blocks are then nonzero proper orthogonal projections. They are matched since the restricted pairing is an algebra anti-isomorphism between the blocks, still given on Schmidt restrictions by transposition and similarity. This produces a perfect bit. Absent that bit, at least one dimension falls at each step until a factor is zero. This proves the claimed bound of $`2r-1`$ steps.

## Why the first tests cannot be enough

Take $`B=I_2`$ with extra coordinates first, $`p=(1,1,0)^{\mathsf T}`$ and $`q=(1,1,1)^{\mathsf T}`$. Each local adjoint-closed part contains a noncentral projection onto the line in the Schmidt plane orthogonal to its product factor. The first restrictions remove one dimension from each factor. In addition to the identity the surviving pair is spanned by
```math
             E=\begin{pmatrix}0&0&0\\0&0&-1\\0&0&1\end{pmatrix},
             \qquad E'=E^{\mathsf T}.
```
Both are oblique idempotents. The entire first square cone misses them. The surviving plane admits the witnesses
```math
         H_1=\begin{pmatrix}0&0&0\\0&-1&1\\0&1&1\end{pmatrix},
         \qquad H'_1=-H_1 .
```
Each kills the identity and its local idempotent in trace pairing and pays two for the idempotent's adjoint square. Using the same sign would give a negative payment on the right. Here $`D_H=\mathbb C I`$ since the two-dimensional span intersects its adjoint only in the scalars. This proves continuity despite both noncentral projections. The only smaller supports are pure. The sole product ray already equals its own marginal rectangle, and all other rays admit a Schmidt bit. Thus the [hidden enlargement rule](changing-hidden-components-of-a-fixed-quantum-wire.md#replacing-a-hidden-part) on proper pieces cannot initiate any change.

For arbitrary $r$, take $`B=\mathrm{diag}(1,\ldots,r)`$, both extra coordinates present, $`p_*=\mathbf 1,\ q_*=0`$. Starting from both factors full, one round simultaneously replaces
```math
       V\longleftarrow V\cap U\cap p_*^\perp,\qquad
       U\longleftarrow U\cap B^2 V .
```
After rounds $`2s-1,2s`$ respectively the changed subspaces are
```math
 V_{2s-1}=\bigcap_{j=0}^{s-1}B^{2j}p_*^\perp,\qquad
 U_{2s}=\bigcap_{j=1}^{s}B^{2j}p_*^\perp .
```
The other subspace is unchanged at each of these rounds, up to termination. The normals $`B^{-2j}p_*`$ are independent for $r$ successive indices by Vandermonde. Hence termination takes $`2r-1`$ steps. No choice of admissible squares can reach the scalars faster in this descent. At each step of any slower procedure the full fast plane is contained in its current plane. Restricting a slower test to the fast plane is admissible there, so its kernel must retain the fast successor. This is a statement about the method, with no lower bound on the optimal continuity exponent. Setting the last entry of $`p_*`$ to zero leaves a common coordinate. Equalizing all the Schmidt weights leaves a common block of dimension $`r-1`$.

[The check](../experiments/iterating_two_local_squares_on_a_repeated_root.py) verifies exact ranks for all these chains through $`r=12`$. Complex inside and outside tests at $`r=4`$ give paired dimensions $`10,13,13,17`$. On the three-dimensional example it checks the trace annihilators and both signs exactly. With a coherent density on that support, two copies, one qubit, and prior Schmidt ranks two and three, direct contraction gives $`e^2=0.00141107523,\ d=0.01065057415`$. The first gap is $`0.911325546`$, the second is two. All live subsets and both orientations give total marked overlaps $`0.000022694,0.009232034`$ in succession.

The growing-wire boundary is already active on the same example. Use $`E/\sqrt2,E'/\sqrt2`$ in the [one-label-per-copy construction](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#an-entangled-input-with-only-the-left-witness) with activity $`1/2`$. The normalized idempotents are paired contractions with projection adjoint squares, and these projections have equal means. The same count variance calculation gives $`e^2\le1/(8n)`$ while $d$ is bounded below by the strictly positive left column variance of $`E/\sqrt2`$. This uses a wire of dimension $`n+1`$.

The tensor estimate grants the linked norm and endpoint comparisons. General noncentral matched spaces may lack the rectangular reduction. No computational class conclusion follows.
