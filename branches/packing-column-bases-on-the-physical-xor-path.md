# Packing column bases on the physical XOR path

At every original fixed strength and in every private order, consider the 24-copy XOR path with local parity and parent pins and additional binary equations on edge parities. Substitute the pins and eliminate redundant equations. For a consistent system \(Az=b\), let \(k\) be the number of involved columns, \(r>0\) the row rank, and \(t\) the maximum number of disjoint column bases. Let \(\eta<1\) be the printed bound on the absolute conditional edge-parity mean. The matrix itself supplies \(t\), a packing attaining it, and a certificate of maximality in deterministic polynomial time. [Original path, conditional odds and clamped physical algorithms](conditioning-the-physical-xor-path-on-coupled-parities.md)

**Full sampling.** Put \(x=\eta^t\). An exact microscopic draw takes at most \(((1+x)/(1-x))^r\) base draws in expectation, with polynomial additional work per draw. It samples all parental, selector, gate, reward, output and color variables with the affine evidence. Thus \(r\eta^t=O(\log(k+1))\) suffices for expected polynomial time, and \(r\eta^t=O(1)\) gives a bounded number of attempts. These conclusions hold for every right side.

**Relative counting.** For fixed \(\gamma>0\), if \(x\le(r+1)^{-1-\gamma}\), the constrained partition, observation probability and probability of a supplied complete atom have deterministic fully polynomial relative approximation schemes. Both the sampler and counter also retain the original exponential-in-\(\min(r,k-r)\) bounds. Inconsistency gives zero mass. Rank zero uses the local-pin algorithm. [Physical entry points](../experiments/affine_physical_xor_path.py) · [Packing and dual proposals](../experiments/binary_column_base_packing.py)

## Finding the bases

For a proposed number \(t\), keep \(t\) disjoint independent column sets. Start greedily. Search a directed exchange graph from all unused columns. From \(e\), try each independent set \(I\) other than its current owner. If \(A_e\) lies outside its span, the search can finish by adding \(e\) there. Otherwise its unique expression in \(I\) gives an arc to each column in that expression. Follow a shortest augmenting path, moving its columns to their new sets simultaneously. This is the linear-matroid union algorithm. Gaussian elimination gives the expressions. [Edmonds, *Minimum partition of a matroid into independent subsets*](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf)

For completeness, in any one destination set, order the exchanges by path position. Each inserted column has a one on the corresponding evicted coordinate in its expression in the old independent set. It has zeros on all later evictions in that set, since such a one would give a shorter path. This triangular minor preserves independence for the simultaneous substitutions. The final addition is independent of its old destination span. Each augmentation increases the number assigned by one.

If search stops below \(tr\), let \(U\) be the reached columns. In every set \(I\), each column in \(U\) is in the span of \(I\cap U\), by the exchange rule. All unused columns are in \(U\). The assigned count is therefore
\[
 |E\setminus U|+t\,\mathrm{rank}(A_U)<tr .
\]
Any \(t\) bases would require \(t(r-\mathrm{rank}(A_U))\) distinct columns outside \(U\). This verifies failure directly. Test \(\lfloor k/r\rfloor\) and, if needed, binary search the smaller values. A packing and the failed-set witness for the next integer certify the optimum. At the cardinality ceiling the empty failed set suffices.

## A positive dual proposal and the physical exterior

Freeze every variable except the 24 outputs of each involved edge. At this exterior \(E\) the edge parities are independent with means \(m_i=\mathbb E[(-1)^{z_i}\mid E]\), \(|m_i|\le\eta\). The two output weights and their actual microscopic color entries determine each individual bias. Write \(B_1,\ldots,B_t\) for the found bases and \(S(u)=\operatorname{supp}(uA)\). For every binary row combination \(u\), define
\[
 W(u)=\frac1t\sum_{j=1}^t x^{|u B_j|},\qquad H=\sum_u W(u)=(1+x)^r.
\]
An invertible change of coordinates proves the normalization. AM–GM and disjointness give \(W(u)\ge\eta^{\sum_j |u B_j|}\ge\eta^{|S(u)|}\). Choose \(j\) uniformly, draw \(r\) independent bits of one-probability \(x/(1+x)\), and invert the basis map. This samples \(u\) with probability \(W(u)/H\) and lets us evaluate its exact weight.

Start each attempt with a fresh full draw from the local-pin law \(P_0\). Retain its exterior. Propose \(u\) and thin with probability \(\prod_{i\in S(u)}|m_i|/W(u)\). Declare the coordinates in \(S(u)\) preferred, with bit \({\bf1}_{m_i<0}\). For each remaining coordinate independently use a fair-bit flag with probability \(1-|m_i|\) and its preferred value otherwise. Restart if the resulting preferred bits cannot extend to the evidence. On success draw a uniform affine solution on the fair coordinates and restore each edge's individual outputs by the two-state conditional parity recursion.

For a fixed set \(F\) of fair coordinates there are exactly \(2^{r-\mathrm{rank}(A_F)}\) dual words whose supports avoid it. Each contributes its ordinary flag probability divided by \(H\) after thinning. Ordinary fair bits satisfy a consistent affine residual with probability \(2^{-\mathrm{rank}(A_F)}\). Hence the accepted measure on **every full atom** is \(2^r P_0(\cdot){\bf1}_{Az=b}/H\). Restarting the entire attempt gives the correct posterior on the frozen exterior. When \(\eta=0\) the dual proposal is concentrated on zero and the same identity holds directly.

At every exterior the probability that the ordinary fair columns span the check space is at least \((1-x)^r\). To prove this, expose fair flags on the bases successively. At rank deficiency \(j\), the next basis has \(j\) columns independent modulo the present span. Each independently fails to be fair with probability at most \(\eta\). The new deficiency is stochastically at most \(\operatorname{Bin}(j,\eta)\), with any further columns only decreasing it. Iterating by monotone coupling bounds the final deficiency by \(\operatorname{Bin}(r,\eta^t)\) in stochastic order. Full fair rank makes the syndrome uniform independently of the preferred bits. Fourier inversion also gives the upper bound, so
\[
 (1-x)^r\le 2^r P_0(Az=b\mid E)\le (1+x)^r .
\]
The acceptance and complexity claims follow by averaging. Independent parity means equal to \(\eta\) on \(t\) identical bases and right side all ones attain the lower endpoint in the abstract product model.

## Keeping only the priced characters

Keep the union of all dual words of image weight at most \(h\) on at least one found basis. It contains at most
\[
 M_h=\min\!\left(2^r,\;1+t\sum_{j=1}^h\binom rj\right)
\]
words. Generate each basis's words by XORs of its inverse-coordinate units and remove duplicates. The discarded total absolute Fourier mass is bounded by \(T_h=\sum_{j>h}\binom rj x^j\), since on every individual basis all discarded words have image weight greater than \(h\).

Put \(L_*=(1-x)^r\). Take the smallest \(h\) with \(T_h\le\epsilon L_*/64\) and \(\xi=\epsilon L_* /(64M_h)\). Use a relative \(\xi\)-interval for \(Z_0\), the local-pin partition, with upper endpoint \(U\). Enclose the discarded terms of the unnormalized signed sum in \([-T_h U,T_h U]\). For a retained term with \(\eta^{|S(u)|}\le\xi\), use \([-\eta^{|S(u)|}U,\eta^{|S(u)|}U]\). For each other retained character take the signed sum of all positive \(\xi\)-relative clamped masses on its support. These masses sum to \(Z_0\), so cancellation adds at most \(\xi Z_0\) in interval width per character. Dividing by \(2^r\) encloses the constrained partition. The base term, retained terms and tail together have width at most \((2M_h\xi+2T_h)(1+\xi)Z_0/2^r\), below \(\epsilon L_*Z_0/(2^{r+1})\). The enclosure's upper-to-lower ratio is at most \(1+\epsilon\) for \(0<\epsilon\le1\). Division by a relative enclosure for the base partition gives the evidence probability. A literal atom weight divided by the constrained partition gives its conditional probability.

In the stated growth regime \(L_*\) is bounded below, and \(\binom rj x^j\le (r+1)^{-\gamma j}\). Hence \(h=O_\gamma(1+\log(1/\epsilon)/\log(r+1))\) suffices and \(M_h\) is polynomial in \(k,1/\epsilon\). Every explicitly evaluated support has size \(O_\eta(\log(1/\xi))\), so its positive pattern enumeration is also polynomial. The implementation chooses among this method, the original unit-column counter and the affine-solution sum by comparing their computable work parameters. The corresponding sampler chooses among the two rejection bounds and the solution count.

## Distinct columns and logarithmic distance

For odd prime \(p\), take on \(\mathbb F_p\) the Hamilton cycles of steps \(1,\ldots,t\), where \(t\le(p-1)/2\). Use their undirected incidence columns over \(\mathbb F_2\) and delete one vertex row. These are equational incidences on \(k=pt\) separate printed *path* edge parities. The observed matrix has rank \(p-1\). Each cycle supplies a disjoint spanning-tree basis, and the column count rules out \(t+1\). Every nontrivial cut crosses every cycle at least twice. A singleton has cut \(2t\), so the exact row distance is \(2t\). All columns are distinct under every invertible row change. The observation incidence graph is connected, since each cycle with the deleted vertex removed leaves a path through all remaining vertices.

At any original fixed strength choose \(t=\lceil(1+\gamma)\log p/\log(1/\eta)\rceil\) for sufficiently large \(p\) and positive \(\eta\). Then \(r=\Theta_\eta(k/\log k)\), the nullity is \((t-1)p+1\), and the full sampling and deterministic relative counting bounds apply. Every unit-column bank has size at most one in every coordinate system. Even the *true* distance yields \((2^r-1)\eta^{2t}=\exp(\Omega_\eta(r))\) in the earlier uniform distance test. A width-three nonzero check, as present in the unpinned SAT evidence, forces \(t\le d(A)\le3\). The search and estimation problems on that complete reduction stay open. [Sparse evidence reduction](sat-from-affine-observations-on-the-physical-xor-path.md)

## Finite checks

The reproducer compared 613 maximal packings and next-integer obstruction certificates against exhaustive subset-rank bounds. It ran the actual flag program on complete rational random-choice trees, including two latent exteriors and all four syndromes. Together with the six-distinct-column signed controls it checked 1,280 probabilities. It also checked 4,367 positive pin intervals on 115 mixtures. At ranks 30, 60 and 126 with \(\eta=1/2\), the 5% counter used just the unpinned mass on 465, 1,098 and 2,667 distinct columns.

A dispersed six-edge, 24-copy print checked 144 frozen individual output odds and eight absolute atom weights against 9,377 literal rows. On the scaled four-edge sampler control, direct ordered matrices summed all sixteen syndrome masses. Both protocol selection and explicit packing gave complete microscopic draws, and all sixteen evidence and atom enclosures contained the independently computed target. The maximality tests, finite-strength controls and growing-family bounds have different roles. [Reproducer](../experiments/check_packed_bases_on_the_physical_xor_path.py)

    python3 -B experiments/check_packed_bases_on_the_physical_xor_path.py
