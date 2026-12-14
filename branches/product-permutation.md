# Exact affine readouts with one permutation of product variables

**PP-SPAN.** A binary polar-product system admits the following recognizable class with an exact solver for every target, including the exceptional target of PR-REACH. After independent changes of coordinates on the two inputs at each site, suppose one variable per site occurs outside its own equation at exactly one other site and these destinations form a permutation. The other variables may enter all equations arbitrarily. The permutation may have arbitrarily many cycles, including two-cycles. There is a deterministic list of $O(n^3)$ selectors depending only on this permutation. The at most two actual solutions over each selector collectively span the full target fiber affinely. This yields a polynomial algorithm for all its forced affine readouts and an actual witness for either attainable value. [General product fibers and exceptional target](product-readout.md)

**Recognition.** For each site and each of its three nonzero binary directions compute the effect on all other rows. Whenever this is a unit vector, put a bipartite edge from the site to that destination and record the direction. A perfect matching finds the desired permutation and directions if they exist. Choose each matched direction as the $`x_i`$-direction and a complementary direction for $`y_i`$. The local product retains coefficient one on $`x_i y_i`$ since the change has binary determinant one. Absorb a local $`x_i`$ coefficient by translating $`y_i`$ and update constants. With $s$ the inverse of the matched permutation the equations now read
```math
       x_{s(i)}=y_i x_i+f_i(y),\qquad f_i(y)=a_i+(Cy)_i.
```
Recovering the initial polar chart from gate CNFs is a separate step. Fixed points do not occur in this condition, since the unit must be outside its site. Allowing every chosen direction to have zero outside column recovers arbitrary directed marked guards and their remaining open case. [Raw-clause chart recovery](singer-sat-interfaces.md) · [Directed exceptional marks](one-readout.md)

### The selector list

Call a cycle $J$ of $s$ saturated when all $`y_i`$ on it are one. Include the following selectors $y$.

1. A proper, possibly empty, consecutive interval of one cycle together with at most one additional site anywhere, provided no cycle is saturated.
2. One full cycle $J$ together with at most two additional sites outside it, provided no other cycle is saturated.

Include $y=0$ also for the empty system. On each nonsaturated cycle a zero selector gives a reset $`x_{s(i)}=f_i(y)`$; going around determines the unique $x$. A saturated cycle requires $`L_J(y)=\sum_{i\in J} f_i(y)=0`$ and then permits two solutions, differing by a constant shift of all its $`x_i`$. Discard inconsistent selectors and keep both lifts when available. These operations, followed by elimination on $(1,x,y)$, are polynomial. The bound on Hamming weight in family 2 is sharp as to the necessity of saturation: with $`f_i=0`$ on a single cycle the readout $`x_1=1`$ requires that entire cycle saturated.

### Vanishing on the nonsaturated selectors

We show that an affine probe indicator $W=c+p^Tx+q^Ty$ vanishing on every retained solution must vanish on the whole fiber. For a cyclic predecessor $`r=s^{-1}`$ put
```math
 X_i^\circ(y)=\sum_{d=1}^{|J|}\left(\prod_{h=1}^{d-1}y_{r^h(i)}\right) f_{r^d(i)}(y)
 \qquad (i\in J).
```
On a nonsaturated cycle this is the unrolled unique solution. At saturation the expression equals $`L_J(y)`$ independently of $i$ and is zero whenever the cycle is consistent. Write $`m_J=\prod_{i\in J}y_i`$. From an anchor in each cycle, let $`P_i(y)`$ denote the sum of $f$ from that anchor up to but excluding $i$ in cycle order. On all consistent selectors the complete solution formula is
```math
              x_i=X_i^\circ(y)+m_J\big(t_J+P_i(y)\big),
```
where the bit $`t_J`$ is needed only at saturation.

Each squarefree monomial in $`W^\circ=c+p^TX^\circ+q^Ty`$ is an interval plus at most one site. On the downset of selectors containing no full cycle, the monomials whose supports are in the downset give a unique basis of functions: evaluate on their own supports in inclusion order. In particular if a surviving monomial has minimum size, its support gives value one. Family 1 would have retained that point. Thus every remaining monomial contains a full cycle. Since intervals in $`X^\circ`$ have length at most $`|J|-1`$ and each cycle has at least two sites, each remaining term is exactly one full cycle monomial $`m_J`$. On the full feasible set we now have
```math
       W=\sum_J m_J\,g_J(y_{\bar J},t_J).
```
Here $`g_J`$ is affine, formed from the coefficient of $`m_J`$, the anchor shift with coefficient $`\sum_{i\in J}p_i`$, and $`\sum_{i\in J}p_iP_i(y)`$ after setting $`y_J=\mathbf1`$.

### Each possible contribution needs another two-cycle

Fix $J$ saturated. The two equations $`L_J=0`$ and $`g_J=1`$ on the remaining selector bits and $`t_J`$ are affine. If they have a solution with no other saturated cycle, they have one with at most two outside selector bits set: retain from the selected columns only a basis representation of the two-bit syndrome. Deleting selected bits preserves nonsaturation elsewhere. Such a word would have been retained in family 2. Assume it does not exist.

Each other cycle of length at least three can produce its entire column span in these two equations without saturation, since at most two columns suffice. So can a two-cycle with dependent columns. A two-cycle with independent columns can produce three of the four syndromes without saturation; it misses only the sum of its two columns. A nonzero column anywhere else, including the anchor variable, fills that last hole by translation. Hence either the two equations together are inconsistent even without other nonsaturation restrictions, or there is precisely one other cycle $K$, of size two, carrying all nonzero columns, its two columns are independent, and both its selector bits are required to equal one.

In the inconsistent case $`m_Jg_J`$ is identically zero on feasible words. Otherwise put an arrow $`J\to K`$. On feasible words its contribution equals $`m_Jm_K`$: when $J,K$ are saturated both affine requirements hold, and with $J$ saturated the requirements imply $K$ saturated. The exceptional two-cycle case also forces $`p_J`$ to have even parity, since otherwise $`t_J`$ gives a nonzero independent-location column.

Even without the reciprocity argument below, testing two saturated cycles would suffice. An odd sum of arrows would include a selected nonreciprocal arrow $`J\to K`$. Saturating just its two endpoints automatically meets the guard on $J$, and any consistent guard on $K$ can be met with at most one other selected bit. The following argument removes this additional search.

### Every such arrow is reciprocal

For $`J\to K`$ the independent pair of columns in $`(L_J,g_J)`$ gives a perturbation of the two outside coordinates in $K$ whose induced local right-side increment $`\beta=C[J,K]d`$ has
```math
             \sum_{i\in J}\beta_i=0,\qquad \sum_{i\in J}p_iP_i(\beta)=1.
```
Here $`P_i(\beta)`$ denotes the prefix sum of the vector $`\beta`$ itself. The constant term and the saturated $J$ coordinates drop out of this second derivative. In particular the block readout on the *saturated* difference recurrence $`v_{s(i)}=v_i+\beta_i`$ is one, independent of the free anchor because $`p_J`$ is even.

For a fixed increment $`\beta`$ define $`\phi_\beta(u)`$ on $J$ by using the $`X^\circ`$ formula with selector $u$ and constant right sides $`\beta`$, and then applying $`p_J`$. It has degree at most $`|J|-1`$. For each exterior unit increment at site $k$, the corresponding $`\phi_{C[J,k]}`$ is affine on nonsaturated $u$. Indeed evaluate the globally vanishing nonsaturated probe twice, setting all selectors outside $J$ to zero and then turning on only $k$. Those outside cycles stay nonsaturated since their lengths are at least two. Their respective readout contributions are affine functions of $u$ for fixed outside selectors. Subtraction gives the claim. Linearity in the increment gives it for $`\beta`$ as well. Its affine equality continues to the full $`u=\mathbf1`$: the only nonzero function supported just at that point is the full monomial, of degree $`|J|`$. Its continued value there is zero since each constant-right-side $`X_i^\circ(\mathbf1)=\sum\beta_i=0`$.

At every one-zero selector $`u=\mathbf1+e_i`$, the value of $`\phi_\beta`$ is one. Start from the saturated difference recurrence, for which the readout is one, and use the free shift to set $`v_i=0`$. The same solution works for this one-zero selector and is its unique solution. Thus every linear coefficient of the affine $`\phi_\beta`$ is one. The coefficient at $`u_i`$ from the displayed interval formula is $`p_{s(i)}\beta_{r(i)}`$, so all entries of $`p_J`$ and $`\beta`$ are one. If $`|J|\ge3`$, the consecutive two-bit monomial $`u_i u_{s(i)}`$ has coefficient $`p_{s^2(i)}\beta_{r(i)}=1`$, contradicting affinity. It follows that $J$ is itself a two-cycle, with both probe entries one. The independent $`(L_J,g_J)`$ columns also imply that $`C[J,K]`$ is invertible.

Finally take a site $`i\in J`$, $`k\in K`$. The coefficient of the nonsaturated monomial $`y_i y_k`$ in $`W^\circ`$ is
```math
       p_{s(i)}C_{r(i),k}+p_{s(k)}C_{r(k),i}=0 .
```
Only the length-one intervals on the two distinct cycles can contribute. As a two-by-two matrix of coefficients the first term is invertible, by $`p_J=\mathbf1`$ and invertibility of $`C[J,K]`$. Hence $`p_K=\mathbf1`$ and $`C[K,J]`$ is also invertible. On a two-cycle with this probe the local sum $`L_K`$ reads the sum of its two right sides, while the prefix term in $`g_K`$ reads one of them. These functionals are independent. Thus the two outside sites in $J$ supply independent columns to $`(L_K,g_K)`$, which is certainly consistent without nonsaturation restrictions. By the failed-singleton argument at $K$, its arrow must go back to $J$. All arrow contributions cancel in pairs. This proves $W=0$ on every feasible word and completes the affine-span proof.

### PP-DEGREE. Several readouts on arbitrary permutation cycles

For every fixed $k$ the same recognized class has a deterministic $`n^{O(k+1)}`$ solver for any supplied polynomial truth test $Q(x,y)$ of Boolean degree at most $k$, including $k$ simultaneous affine readouts. More strongly there is a universal selector list of this size whose actual lifts span the degree-$`k`$ moment vectors of the entire fiber. The bound is polynomial in the chart input and test size when $k$ is fixed.

Take any accepting solution minimizing the weight of $y$, fix its anchor bits $t$, and let $S$ consist of its $s$ saturated cycles. Use the polynomial formula for $`x_i`$ above as a total function $`X_i(y,t)`$, even away from legal selectors. On submasks $u$ of $y$ consider
```math
       D(u)=Q(X(u,t),u)\prod_{J\in S}(1+L_J(u)).
```
It is one on $y$. Any other nonzero point in this downset selects a consistent system: every saturated cycle lies in $S$ and has its guard enforced by the product. Its lifted word would satisfy $Q$, contrary to minimality. Thus the multilinear expansion of $D$ contains the monomial with precisely the support of $y$, by Boolean Möbius inversion on this downset.

Any monomial in one substituted coordinate consists of an interval from one cycle (possibly empty or the full cycle) plus at most one other site. This follows from $`X^\circ`$ and $`m_J(t_J+P_i)`$; it also holds for a selector coordinate. Each term after expanding a degree-$`k`$ test therefore uses intervals from at most $k$ cycles and at most $k$ extra sites. The $s$ affine guards add at most $s$ more individual sites. On the support monomial certified above, among the $s$ entire saturated cycles at least $s-k$ must be covered by these extra sites alone. Their lengths are at least two, giving $`2(s-k)\le s+k`$ and hence $`s\le3k`$. If all cycle lengths are at least $`d>1`$, the same reasoning gives $`(d-1)s\le(d+1)k`$.

In particular it suffices to enumerate unions of at most $k$ cyclic intervals and at most $4k$ additional sites, discarding selectors with more than $3k$ full cycles. Test all guards there and retain the at most $`2^{3k}`$ actual lifts. Some retained point makes $Q=1$ whenever any point does. Dualizing this statement for every degree-$`k`$ polynomial proves the simultaneous moment-span claim. The sharper PP-SPAN list for $k=1$ uses at most one saturated cycle. If the number of singleton cycles is bounded by $r$, the support calculation with their lower cost instead gives $`s\le 3k+r`$ and extends the moment algorithm in $`n^{O(k+r+1)}`$ time. Here a singleton denotes a site whose selected $x$-direction has zero off-site column, with its local linear coefficient shifted so that its recurrence has the same displayed form.

**Recognition at bounded rank distance.** Fix $r$. The solver also works when, in local coordinates, the $x$ coupling matrix differs from a fixed-point-free permutation plus an arbitrary diagonal by a matrix of rank at most $r$. The permutation, the directions and the error subspace can all be discovered in $`n^{O(r+1)}`$ time. For site $j$ and nonzero direction $d$ let $`v_{jd}`$ be its column of effects on other rows, extended by a zero at $j$. Every possible error column has the form $`v_{jd}+e_i+\epsilon e_j`$ for $`i\ne j`$ and $`\epsilon`$ binary. From this $O(n^2)$-element list enumerate a span of at most $r$ vectors. Put an edge to $i$ whenever some direction and diagonal choice give an error inside that span, and test for a perfect matching. On a promised chart one enumerated span is the actual error image, using independent columns of the error itself. Conversely a matching certifies and constructs such a chart. After absorbing the diagonal, factor the error matrix as $UV$ with $`r'\le r`$ rows of $V$. Guess $Vx$ in $`2^{r'}`$ ways, absorb its contribution through $U$ into the target, and impose the $r'$ affine consistency readouts along with the degree-$`k`$ test. PP-DEGREE on this ordinary permutation chart costs $`n^{O(k+r+1)}`$ altogether, including recognition. Dense perturbations in the other variable remain unrestricted.

### Boundaries and checks

The normalized cycle pair $s=(01)(23)$, $C$ row masks $(13,6,14,15)$, and target mask $10$ has seventeen feasible words. At every site the two off-site outgoing columns are independent; the directed system is strongly connected. With $x$ bits packed first and then $y$ bits, the nonzero probe with mask $63$ is forced to zero. This gives a truly mixed rejection on the exceptional target. In contrast, the missing-channel case when there are arbitrary singleton sites still contains the directed exceptional probe problem. The degree-$`k`$ procedure covers multiple simultaneous probes; the sharper single-cycle support theorem applies to one affine truth test at a time.

A separate restriction on SAT reductions follows from the general affine-section cover, without the permutation hypothesis. Suppose arbitrary external bits $u$ enter a full product gadget only through an affine target $a+Du$, and its output is one affine readout of $(z,u)$ tested against a bit. At each affine section $`z=\sigma(a+Du)`$, the external inputs on which this section fails the test form an affine flat. Intersecting those flats over all sections gives the complete set of rejecting external inputs. Thus an exact black-box checker accepting only when two independent external bits are both one is already impossible in this interface: its three rejecting inputs in their plane do not form an affine flat. Likewise if every internal solution is required to give the same decoded affine output on each $u$, that output is affine in $u$ by any single section. This restricts wire-copying and gate-checking approaches that expose data only as an affine right side. It gives no obstruction when the data itself supplies part of a product or changes its coupling coefficients.

The checker compares the one-probe solver with exhaustive assignments on 15,488 targets, including 289 rejections. It compares the universal list with the full affine span on 2,688 fibers through seven sites, and the recognition matching against exhaustive local-direction choices on 144 systems (35 recovered charts). On two 14-site systems the degree-two list dropped 1,024 and 128 actual solutions while preserving moment ranks 218 and 365, respectively. All 32 further rank-one perturbations recovered a valid chart despite lacking any exact permutation channel. [Verifier and solver](../experiments/product_permutation.py)
