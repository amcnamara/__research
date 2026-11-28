# Deterministic counts on dense frustrated triangle laps

On the original positive-helper, all-$A$ family with $t=2^{-256}$, the full printed native partition has a deterministic fully polynomial relative approximation scheme. This holds on every supplied order satisfying the two internal-wall bounds of the [four-phase sampling theorem](four-phase-sampling-on-dense-frustrated-triangle-laps.md), hence with probability tending to one on its stratified random orders, also conditional on simplicity. If prescribed geometry records or original private bits touch $k$ triangle names, their **unnormalized** printed mass has deterministic relative bounds in $\exp(O(k))\operatorname{poly}(n,1/\epsilon)$ bit time. The initial record and private pins may include any of the three lap starts. In particular, logarithmically many marked names permit polynomial-time relative inference even when the given evidence has small probability.

## Finite-volume errors

Use the canonical open weights in planted units. Write $W_*$ for the reference scale, $Z_\alpha$ for the four gases with component sizes at most $n/2$, and $S=\sum_\alpha Z_\alpha$. Each labeled open word owned by a strict phase occurs once in its gas with the right weight. A gas can also generate words without its strict majority. The occupied support then has size at least $n/2$. For a specified support $U$ its component decomposition is unique and its summed weight is at most $r^{|U|}$, where $r=31/2^{14}$. Consequently the **unnormalized** surplus per gas is at most

$$
 \sum_{j\ge n/2}\binom nj r^j \le (2\sqrt r)^n < 8^{-n}.
$$

The fifth canonical sector has mass at most $32^{-n}$ by the original wall theorem. Define $F_E$ on canonical labels as the average over the eight equally likely start flags of the product of the six missing factors times the indicator of the supplied evidence $E$. This payoff lies in $[0,1]$. If $Q_E$ is its unnormalized integral summed over the four full gases, the true pinned mass $T_E$ in units of $8W_*$ satisfies

$$
 Q_E-4\cdot8^{-n}\ \le\ T_E\ \le\ Q_E+32^{-n}.
$$

The lower correction removes every surplus word even if it also occurs in another gas with its correct owner. The upper correction allows all unowned words. The inequalities continue to hold for evidence that excludes every planted word.

## Deterministic local sums at the printed joins

The missing factors read only the first, second and last slots of each lap. Thus $F_E$ reads a set $B$ of at most $9+k$ triangle names, with no dependence on the distance between them. Fix a gas and expose the first unresolved marked name on its current induced host. Its vacant branch deletes the name and leaves its label at baseline. Its occupied branches enumerate the connected component through that name and its allowed decoration. Multiply by the component activity for this particular decoration and delete its closed neighborhood. Deleted neighbors outside the component have baseline labels. Whenever all the marked names have been resolved, multiply the resulting payoff by the partition of the remaining induced host, using the deterministic insertion-ratio bounds of the [weighted-host construction](physical-xor-tables-with-the-parents-supplied.md). Each gas configuration contributes exactly once to this decomposition.

For the three joins alone one can truncate each exposed component separately. The omitted weight is at most $9r(36r)^L Z_\alpha/(1-36r)$ for a component cutoff $L$, by the bound $36^{s-1}$ on rooted connected sets of size $s$. To allow growing $k$, truncate the **total** number $X_B$ of names in components that meet $B$. Removing any compatible list of occupied components shows that the probability they are all occupied is at most the product of their activities. Expand $2^{X_B}$ as a product of $1+(2^{|C|}-1){\bf1}_{C\text{ occupied}}$ over components meeting $B$. Summing the bound gives

$$
 \mathbb E[2^{X_B}]
 \le \exp\!\left(|B|\frac{2r}{1-72r}\right) \le 2^{|B|}.
$$

Omitting configurations with $X_B>L$ loses at most $2^{|B|-L} Z_\alpha$. With a relative enclosure of width $\xi$ at every terminal partition and for the whole gas, the retained sum has interval width at most $\xi Z_\alpha$. Its additional upper tail costs at most $(1+\xi)2^{|B|-L} Z_\alpha$. Nonnegative terms let all terminal errors use the same relative precision. The number of recursion branches is at most $\exp(O(|B|+L))$. To see this, order the marked roots, record vacancy or the component size at each visited root, and encode each occupied set by a depth-first return walk and one of at most 31 decorations per site. All these encodings take $O(|B|+L)$ bits. Each deletion and terminal count costs polynomial time in $n$ and $1/\xi$.

## Relative precision and evidence

The unconditional printed join payoff is at least $J=t^3[(1+t)/2]^6$ for every configuration, with any start flags. Hence $T_{\varnothing}\ge J(S-4\cdot8^{-n})\ge JS/2$, since $S\ge4$. It is also at least $1/8$, by the planted printed word. Conditional on every other name, any fixed choice of a named geometry record and its three physical private bits has probability at least

$$
 c=(t/2)^6/32.
$$

Indeed the name has 32 legal labels and changes at most six incident printed pair factors. Each factor lies between $t/2$ and one. Fixing one compatible complete label at each of the $k$ names, then averaging this finite-energy bound successively, gives $\Pr(E)\ge c^k$. This proves both $T_E\ge c^k/8$ and $T_E\ge c^k JS/2$. The factor $c^k$ reflects the number of pinned names, including when several of the supplied bits belong to one name.

Take $0<\epsilon\le1$. If the finite-volume error $4\cdot8^{-n}+32^{-n}$ exceeds $\epsilon c^k/128$, then $n=O(k+\log(1/\epsilon)+1)$ at fixed $t$. In that case the [exact pinned transfer](counting-majorities-on-the-three-frustrated-laps.md) costs $\exp(O(k))\operatorname{poly}(n,1/\epsilon)$. Otherwise take $\xi=\epsilon c^k J/64$ and choose $L$ so $2^{|B|-L}\le\xi$. The estimates above bound the total interval width by less than $\epsilon T_E/2$, so its upper endpoint is at most $1+\epsilon$ times its lower endpoint. Multiply the endpoints by $8W_*$ to recover the absolute native units. For small evidence probabilities or high precision the exponential fallback is exact. Dividing sufficiently narrow positive intervals for two nested events gives their conditional probability at the same asymptotic cost. The expected-polynomial exact sampler from the original construction can also be conditioned by ordinary rejection at an expected overhead of at most $c^{-k}$.

[Unpinned partition algorithm](../experiments/dense_lap_partition_count.py) · [Pinned counts](../experiments/pinned_dense_lap_counts.py) · [Native and transfer controls](../experiments/check_dense_lap_partition_count.py)

The result supplies a deterministic count on this family of hard local-dynamics examples. The general gap-SAT constructor remains open.

## Reproduction

At 204 printed clauses the seam calculation agrees with an independent literal contraction. The tests compare 11,264 individual join corrections and 13,036 decorated gas words, then repeat the calculation for 8,448 labelings on 16 induced hosts. The evidence checks cover 1,600 start-averaged payoffs, 16 complete single-name conditional rows, and eight pinned intervals at two precisions. They exercise both approximate enclosures and exact fallback. [Join and gas tests](../experiments/check_dense_lap_partition_count.py) · [Evidence tests](../experiments/check_pinned_dense_lap_counts.py)
