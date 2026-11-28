# Exact active sampling from edge-disjoint cycle spaces

Let \(G=(V,E)\) be a finite undirected multigraph with an equality interaction on each indexed edge. A spin word \(x\in\{0,1\}^V\) has active weight \(w(x)=\prod_{e=uv:\,x_u\ne x_v}t_e\), where \(0<t_e\le1\). Supply edge-disjoint subgraphs \(H_1,\ldots,H_j\), which may share vertices. Let \(\beta(F)=|F|-|V|+k(F)\) be the binary cycle rank of a bond set \(F\), with isolated vertices included in the component count \(k(F)\). Define
\[
 b=\beta(E)-\sum_i\beta(H_i),\qquad M=2^b.
\]
Here and below a subgraph in a bond expression denotes its indexed edge set.

**Theorem.** Draw bonds independently between the supplied subgraphs, using the local cycle correction described below, then give each connected component a fair spin. For the normalized active law \(P\) and this proposal \(Q\), the relative second moment satisfies
\[
 C(P,Q)=\sum_x P(x)^2/Q(x)\ \le\ \frac{(M+1)^2}{4M}.
\]
A rejection step before coloring yields an exact draw from \(P\) in at most \(M\) proposals on average. In particular, \(b=0\) gives an exact draw on the first trial. For rational input weights, \(b=O(\log N)\) and \(\max_i\beta(H_i)=O(\log N)\) suffice for expected polynomial bit time, where \(N\) is the input length. In the same regime the normalized active spin probability at any specified word is exactly evaluable. These statements also hold for a consistent signing after flipping the spins indicated by a satisfying assignment. The target is the homogeneous active source. Incorporating the physical selectors and bridges requires a separate argument. [Local cycle correction on joined expanders](retuned-cluster-bonds-on-joined-expanders.md#correcting-the-odds-on-a-fixed-collection-of-patches)

## The omitted dimension bounds rejection

Use independent base bonds \(A\subseteq E\) with retention \(r_e=(1-t_e)/(1+t_e)\), and denote their product measure by \(\mu\). Multiply its density by \(2^{\sum_i\beta(A\cap H_i)}\) and normalize to obtain the bond proposal \(Q_B\). Each factor uses a disjoint set of bonds, so these factors normalize separately and uncovered bonds keep their base law.

Write \(Z(F)\subseteq\mathbb F_2^E\) for the even edge subsets supported on \(F\), with dimension \(\beta(F)\). The edge-disjoint supports give
\[
 Z(A)\ \cap\ \bigoplus_i Z(H_i)=\bigoplus_i Z(A\cap H_i).
\]
Indeed, the restriction of a sum of local cycles to any one subgraph recovers that summand. Mapping \(Z(A)\) into \(Z(E)/\bigoplus_i Z(H_i)\) therefore gives
\[
 0\le\delta(A)=\beta(A)-\sum_i\beta(A\cap H_i)\le b .
\]
Accept \(A\) with probability \(2^{\delta(A)-b}\). The accepted bond density is proportional to \(\mu(A)2^{\beta(A)}\), and every trial succeeds with probability at least \(1/M\). Conditional on \(A\), color its components independently and fairly. For a prescribed word \(x\), only subsets of its agreeing edges \(E_x\) can yield that word. Its unnormalized probability is
\[
 \sum_{A\subseteq E_x}\mu(A)2^{\beta(A)-k(A)}
  =2^{-|V|}\prod_{e\in E}(1+r_e)\,w(x).
\]
The identity uses \(\beta(A)-k(A)=|A|-|V|\) and \((1-r_e)/(1+r_e)=t_e\). This is the two-state random-cluster representation in independent-bond coordinates. [Edwards and Sokal, 1988](https://doi.org/10.1103/PhysRevD.38.2009)

For the moment before rejection, let \(R=2^{\delta(A)}\) and \(m=\mathbb E_{Q_B}R\). The exact bond law has likelihood ratio \(R/m\) against \(Q_B\). Since \(1\le R\le M\), the inequality \((R-1)(M-R)\ge0\) gives
\[
 \frac{\mathbb E_{Q_B}R^2}{m^2}
 \le \frac{(M+1)m-M}{m^2}
 \le \frac{(M+1)^2}{4M}.
\]
The second inequality follows by squaring \((M+1)m-2M\). Attaching the same conditional coloring to both bond laws preserves their joint moment, and summing out the bonds can only reduce it by Cauchy–Schwarz.

## Computing the normalizers

Put \(r(F)=\prod_{e\in F}r_e\). Each retained bond set contains exactly \(2^{\beta(A)}\) even subsets, so its corrected normalizer is
\[
 L_G=\mathbb E_\mu 2^{\beta(A)}=\sum_{F\in Z(E)} r(F).
\]
For a single patch the same formula gives \(L_i=\sum_{F\in Z(H_i)}r(F)\). To generate its bond proposal, choose an even \(F\subseteq H_i\) with probability \(r(F)/L_i\), retain all of \(F\), and draw the other edges independently with probabilities \(r_e\). The mass of each resulting bond set is its base mass times its number of even subsets, divided by \(L_i\). Thus the expected number of rejection trials is exactly \(2^b\prod_i L_i/L_G\).

Build a binary cycle basis for each patch, then extend their union to a basis of \(Z(E)\). Let \(U\) be the span of the \(b\) added vectors and let \(E_0\) be the uncovered edges. Every global even subset has a unique representation as \(u\in U\) plus one even subset per patch, with addition given by symmetric difference. Hence
\[
 L_G=\sum_{u\in U}r(u\cap E_0)
       \prod_i\left(\sum_{F\in Z(H_i)}
          r\big((u\cap H_i)\mathbin{\triangle}F\big)\right),
 \qquad
 \sum_x w(x)=\frac{2^{|V|}L_G}{\prod_{e\in E}(1+r_e)} .
\]
This computation takes \(2^{b+\max_i\beta(H_i)}\operatorname{poly}(N)\) bit operations, with the maximum taken as zero for an empty family. Fundamental cycles of a spanning forest and binary elimination give the required bases. Every product uses an edge at most once. A common denominator is the product of the input denominators for \(r_e\), and summing even sets adds at most \(|E|\) numerator bits. For a direct exact draw, choose \(u\) with its displayed summand as weight, draw each local even subset with its corresponding shifted weight, and obtain a global even set by symmetric difference. Force this set open, draw all other base bonds, then color. Finite rational table draws have expected polynomial bit cost in the stated regime.

For example, a chain of \(k\) triangles joined by bridges has cycle rank \(k\). Supplying the individual triangles accounts for every cycle. Adding \(h\) extra indexed edges between vertices of the connected chain leaves \(b=h\), so correcting the triangle bonds costs at most \(2^h\) expected trials even when \(k\) is large. The exact-sampling cost on the joined expanders depends on the omitted rank of the supplied packing. [Triangle source](sampler-counterexamples.md#retuned-spanning-trees-on-a-chain-of-triangles) · [Exact checks](../experiments/omitted_cycle_rank.py)

## When the rejection cost is exponential

For this count, use every uncovered edge as a singleton piece with its original independent bond law. Split each supplied subgraph into its edge-containing connected components. This leaves its local cycle correction unchanged. Suppose each piece has at most \(h\ge1\) edges, all \(t_e\ge t_0>0\), and put \(q=t_0^h\). The mean number of trials of the stated rejection rule satisfies
\[
 \left(1-\frac q2\right)^{-\lceil b/h\rceil}
 \ \le\ \mathbb E T\ \le\ 2^b.
\]
Thus for fixed \(h,t_0\), this rule takes polynomially many expected trials precisely when \(b=O(\log N)\).

For a global even set \(F\), record the degree parity at every vertex separately in each supplied piece, and the membership bit of each uncovered edge. This includes an uncovered loop. These bits vanish together exactly when \(F\) is a sum of local even sets. They therefore separate the \(b\)-dimensional quotient, and \(b\) of the coordinate functionals are linearly independent on it. Within one piece the bits are linear functions of at most \(h\) edges. At least \(\lceil b/h\rceil\) distinct pieces supply selected coordinates. If a supplying piece has no bonds in \(A\), all its coordinates vanish on the image of \(Z(A)\) in the quotient. Each such empty piece drops the image dimension \(\delta(A)\) by at least one, since the selected functionals are independent.

Under \(Q_B\) the empty-piece events are independent. In a supplied piece the probability of emptiness is \(\prod_e(1-r_e)/L_i\). Since \(L_i\le\mathbb E_\mu 2^{|A\cap H_i|}=\prod_e(1+r_e)\), this probability is at least \(\prod_e t_e\ge q\). An uncovered edge is empty with probability \(1-r_e\ge t_e\). If \(J\) is the number of empty supplying pieces, the acceptance probability at a draw is at most \(2^{-J}\). Its mean is at most \((1-q/2)^{\lceil b/h\rceil}\), which proves the lower trial bound. It describes this specific rejection rule. For example, \(t_e=1\) on every edge gives spin moment \(C=1\) and exactly \(2^b\) expected trials.

**Joined expanders.** On the two joined \(m\)-vertex Margulis regions, every such packing satisfies
\[
              b+h+1\ \ge\ 9m/169 .
\]
To see this, form the bipartite incidence graph of original vertices and connected pieces, with one incidence for each vertex in each piece. Its cycle rank is \(b\). Its component count equals that of \(G\), and a connected piece contributes \(|V(H_i)|-1=|E(H_i)|-\beta(H_i)\) to incidences minus piece nodes. In a spanning forest, the \(b\) omitted incidences each have an original vertex endpoint. Deleting the set \(T\) of these endpoints leaves an incidence forest with \(|T|\le b\).

This gives a tree decomposition. Give each surviving original vertex its singleton bag and each piece the bag of its surviving vertices, connect the forest components into a tree, and add \(T\) to all bags. Each graph edge is covered and the bags containing any given vertex form a connected subtree. Every bag has size at most \(b+h+1\). Assign unit mass at one containing bag for each vertex of one Margulis region. A centroid bag splits the remaining tree into subtrees of mass at most \(m/2\). Removing its regional vertices \(S\) leaves regional components of size at most \(m/2\), since two vertices outside the bag that belong to different subtrees cannot be adjacent. Each such component has edge boundary at least \(9/20\) times its size within the region, and the internal graph has maximum degree eight. Summing the boundaries gives \((9/20)(m-|S|)\le8|S|\), as claimed. Hence bounded-size patches at the original fixed strengths force exponentially many expected trials of this rejection rule on the joined expanders. [Regional expansion estimate](sampler-counterexamples.md#the-necessary-crossing-and-its-weight)

The exact checker compares all accepted bond and spin probabilities, both moment bounds, the trial bounds and the coset normalizer on 14 weighted instances, including parallel edges, loops and patches sharing vertices. A 128-triangle chain with a return edge has total cycle rank 129. Its exact normalizer uses two quotient representatives. [Reproducer](../experiments/omitted_cycle_rank.py)
