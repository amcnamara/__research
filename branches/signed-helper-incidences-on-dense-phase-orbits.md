# Signed helper incidences on the dense three-lap phase orbit

For the fully frustrated all-$`(0,1)`$ private preference family, keep the printed packet order, scopes, and all 51 clauses per triangle. Choose the signs of the two private literals in each packet's final helper clause. The third literal is still its fresh positive helper. On the expanding three-lap orders, the native minimum stays $9n/2$ for every such signing. Choosing every final clause as $`(h_i\lor\neg h_{i+1}\lor z_i)`$ gives a size-independent probability of crossing the named cut on the actual printed ring with **every variable free**. The same ring with the original all-positive final clauses has exponentially rare whole-lap changes at stationarity. [Original one-site barrier and phase weights](a-wall-barrier-for-the-all-frustrated-triangle-heat-bath.md)

The stationary probability of flipping the first lap on a general signing can be read to exponential order from three counts. Weighted by the actual stationary distribution, genuine cut crossings obey the same exponent. Dividing by the smaller basin mass can give a different answer.

## What changes under a flip

Write $L=3n$ and index each lap cyclically for the **closed reference**. Denote the final helper's forbidden private corner by $`(a_i,b_i)`$, and set $`\lambda_i=(-1)^{a_i}`$ and $`\mu_i=(-1)^{b_i}`$. The helper contributes $1+t$ at this corner and 2 elsewhere. Write $r=2/(1+t)$, where $`0\lt t<1`$ is fixed. At site $i$, define

```math
s_i=(\mu_{i-1}+\lambda_i)/2\ \in\{-1,0,1\}.
```

The predecessor here is on the same closed lap. Let $`m_j`$ count the nonzero $`s_i`$ in lap $j$, numbered one through three. The group consists of the identity and the three choices of two whole laps to flip. For a group element $g$, let $`I_g`$ be the positions of its flipped laps and $`W_c(h)`$ the native closed private mass. Then

```math
\frac{W_c(gh)}{W_c(h)}
=r^{\,\sum_{i\in I_g}s_i(1-2h_i)} .
```

To see the cancellation before summing geometry, write $`x_i`$ for its retained difference and $`d_i=h_i-h_{i+1}`$. The core and the first twelve rows per private packet together have loss $`2L+\sum_i x_i d_i`$. Complementing the two selected coordinates of every triangle record preserves its even parity. On a flipped closed lap $`(x_i,d_i)\mapsto(1-x_i,-d_i)`$ changes the sum by $`-\sum_i d_i=0`$. The common number of native core lifts stays fixed. For a flipped helper edge, the indicator of the forbidden corner minus that of its complement is $`[\lambda_i(1-2h_i)+\mu_i(1-2h_{i+1})]/2`$. Summing over that lap gives the displayed ratio.

The actual ring differs from the closed reference only in three successor sites. The three starting bits are cyclically permuted, so either zero or two seam comparisons change. At fixed $x,h$, the change in the nonhelper loss has absolute value at most one because the two changes in $`d_i`$ are opposite. Each changed helper sum is altered by a ratio between $1/r$ and $r$. Thus the unnormalized actual-to-closed ratio after summing the geometry is in $`[1/D,D]`$ for $D=r^2/t$. This allows an exact four-member heat bath for arbitrary words using the closed ratios and seam factors. The latter require only the changed joins and their triangle owners once the signed sums have been obtained.

## How many unmatched incidences suppress stationary flow?

Let $`m_*=m_1+\min(m_2,m_3)`$ and $P$ be the stationary probability that the heat bath changes the first lap. For the actual printed ring,

```math
\frac{1}{1+D^2r^{m_*}}\ \le\ P\ \le\space
\min\!\left(\frac12,\ 2D^2
\big[1+\delta(1-\delta)(\sqrt r-1/\sqrt r)^2\big]^{-m_*/22}\right),
\quad \delta=\frac{t}{r^2+t}.
```

For the lower bound pair each member of an orbit with its image under the cheaper of the two flips involving lap one. The corresponding weight ratio is at least $`r^{-m_*}/D^2`$ in either direction. Summing the two paired masses shows that **from every starting word** the chance of a first-lap flip is at least the displayed lower bound. At stationarity two independent conditional members of the same orbit differ in the first lap with probability at most $1/2$.

For the other upper bound let $`W=W_c`$, fix a crossing flip $g$, and write $`A(h)=\log[W(gh)/W(h)]`$. Consider the probability law $M(h)$ proportional to $`\sqrt{W(h)W(gh)}`$. Its normalizer divided by $`\sum W`$ is the affinity of the closed law with its translate. The reciprocal of that affinity is $`\mathbb E_M\cosh(A/2)`$ by the symmetry $`h\leftrightarrow gh`$.

The collapsed closed private mass is a product of one triangle factor on at most six private sites for each name and neighboring helper factors. A private site belongs to at most two triangle factors and has at most ten neighbors, including the two helper neighbors. The same graph works for $M$. At fixed geometry, flipping one private bit changes the nonhelper loss by at most one and two helper factors by at most $r$ each. Summing over the geometry preserves the one-site odds bound, and so does taking the geometric mean with the translated weights. Consequently every conditional private bit under $M$ has both probabilities at least $`\delta`$.

Choose an independent subset of at least $`|\{i\in I_g:s_i\ne0\}|/11`$ contributing sites. Given its exterior, these bits are independent. The conditional exponential moments of $A/2$ and $-A/2$ factor. Averaging the two and using their geometric mean cancels the exterior term. Each selected site then gives at least a factor $`\sqrt{1+\delta(1-\delta)(\sqrt r-1/\sqrt r)^2}`$. This bounds the affinity. For a particular flip, stationary transition mass is at most the affinity since $`W(h)W(gh)/\sum_{h'\in O(h)}W(h')\le\sqrt{W(h)W(gh)}`$. Changing from the closed to the printed normalized law increases the affinity by at most $D^2$. Sum over the two crossing flips.

The named lower side has fewer than $n/2$ ones of $`(1-h_i)\oplus(i\bmod2)`$ on the first lap. A first-lap flip crosses this cut unless the count is tied. Conditional on the other bits, at most one value of a designated first-lap bit gives a tie. The printed one-site bound gives non-tie mass at least $`\delta`$. Multiplying the pointwise lower bound by $`\delta/2`$ therefore bounds the stationary one-way cut flow below. The upper bound on $P$ also bounds this one-way flow. Hence both absolute rates are inverse polynomial in size precisely when $`m_*=O(\log n)`$, at fixed $`t<1`$.

Starting from all-positive helper rows, changing one endpoint literal can cancel the coefficient of only its own site. After at most $k$ changes, $`m_*\ge(2n-k)_+`$. This minimum is attained by changing one occurrence at successive sites of the first two laps. In particular $`2n-O(\log n)`$ sign changes are necessary, and the corresponding allocation suffices, for an inverse-polynomial stationary first-lap flip rate. To make every closed orbit uniform requires cancellation at all $3n$ sites. The single rule forbidding $01$ at every position does so with one changed literal per packet.

There is a simple reason to distinguish absolute flow from flow divided by the smaller basin. On the first closed lap choose $`s_i=-(-1)^i`$, with the two incident forbidden signs agreeing. Set $`s_i=0`$ on the other laps. Such a signing is realized by choosing the two endpoint signs of each clause separately. At first-lap count $k$ the closed ratio of either crossing flip is $`r^{n-2k}`$. Thus from the strict lower side the closed crossing chance is at least $1/2$, and on the printed ring it is at least $1/(1+D^2)$. Flow divided by the smaller basin mass is bounded below by this constant. Here $`m_*=n`$, so absolute stationary flow is exponentially small. The strict lower basin itself is exponentially rare.

## A bijection of complete native words

With every helper free there is a move on the original variables for every signing. Choose one of the four group elements uniformly. Complement its private laps and the corresponding coordinates in every geometric record. Keep the first geometric spin and all geometric pads, then reconstruct the triangle path from the new differences. Feasibility follows from the even number of flipped coordinates at each triangle.

For a private word $h$, order **all** helper positions by listing first the forbidden corners presently matched on the closed laps, in index order, and then the remaining positions in index order. Call the first list $E(h)$. Transport the helper bits by rank in the entire list of length $3n$ from $h$ to $gh$. Rank transport composes under successive flips even when $`|E(h)|\ne|E(gh)|`$. Together with geometric reconstruction this gives a group action on the full original words.

The closed nonhelper loss is exactly invariant. If $`|E(gh)|>|E(h)|`$, only the added helper ranks can now cause extra losses. Under the conditional native closed law given $h$, or even given $h$ and the geometry, these helper bits were independently fair. Averaging literal Metropolis acceptance over them gives $`[(1+t)/2]^{|E(gh)|-|E(h)|}`$. If the list shrinks, helpers can only remove failures, so acceptance is one. In either direction the result is exactly $`\min(1,W_c(gh)/W_c(h))`$. Thus the full-word involution realizes the collapsed Metropolis flow across every paired set of private words at closed equilibrium. If the signed incidences cancel, it preserves literal closed loss on every individual word.

On the actual printed ring accept the same proposal with probability $`t^{\max(0,\Delta\mathrm{loss})}`$ from its two literal scores. The symmetric involution preserves the actual full law by detailed balance. There is a useful bound on the cost of the three joins. Let $`e_j`$ be the departing seam geometry bit and $`v_j`$ the first private bit of closed lap $j$. The actual-minus-closed nonhelper loss is $`Q=\sum_j e_j(v_j-v_{j+1})`$. For a flip of laps 1 and 2, with lap 3 fixed, the change in $Q$ is

```math
(1/2-e_3)(1-2v_1)+(1/2-e_2)(1-2v_3),
```

of absolute value at most one. Cyclic relabeling handles the other flips. For either of the two words, at most two seam helper rows have different successors. If both starting triples of private bits are nonconstant and the flipped laps are 1 and 2, then $`v_1\ne v_2`$. The 1-to-2 join has different binary successors in both words, and its departing private bit is complemented in the flip. It can match its forbidden left bit in at most one of them. Thus at most three seam helper discrepancies over the two words can be nonzero. If either starting triple is constant, that triple contributes none. The extra printed loss change, compared with the closed move, has absolute value at most four.

Consequently the accept probability on every complete word for a prescribed flip is at least $`t^{4+|\{i\in I_g:s_i\ne0\}|}`$. For incidence-balanced signings it is at least $t^4$ for every flip. Two of the four group elements cross from every strict lower-side word, giving a lower bound $t^4/2$ on that exit probability. The worst-case exponent four for a prescribed flip is sharp. On a 204-row signing, one tested full word crosses the cut with literal loss changing from 24 to 28. The uniform lower bound is independent of size and is numerically small at $`t=2^{-256}`$. A phase move samples only among the images of its starting word. Generating the equilibrium fluctuations across these orbits is a separate problem. [Full-word implementation and checks](../experiments/balanced_helper_phase_move.py)

## Partial pins

The incidence identity also treats a helper pinned to one by deleting that edge's two terms. The remaining coefficients can be half-integers. For free edges with the original positive helper signs, the number of nonzero coefficients is between the number of free edges and twice that number on each closed lap. The same proof applies with $`\sqrt r-1/\sqrt r`$ replaced by $`r^{1/4}-r^{-1/4}`$ in the affinity bound. This gives the matching scale for **absolute** stationary flip probability under partial pins. The normalized basin-flow result on the original stratified family uses additional information about its smaller basin. [Original all-positive and pinned helper results](stationary-flow-of-whole-lap-private-orbits.md)

## Reproduction

With NetworkX available, run both programs from the repository root.

~~~sh
python3 -B experiments/signed_helper_lap_orbits.py
python3 -B experiments/balanced_helper_phase_move.py
~~~

The marginal tests compare 40,960 printed masses and 40,960 closed masses against direct native sums, including five helper signings at two temperatures. They check 2,560 strict lower-side comparisons on the staggered signing and 65,536 exponent identities with partial helper pins. The microscopic checker covers 49,152 helper permutations, 3,840 group products, 960 detailed-balance pairs, 12,288 signed seam cases, and 64 conditional acceptance averages on unbalanced signings. The 204-row signings retain minimum loss 18. [Orbit scores and finite controls](../experiments/signed_helper_lap_orbits.py)
