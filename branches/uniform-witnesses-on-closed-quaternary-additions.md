# Uniform witnesses on closed quaternary additions

A connected simple cubic graph of \(p\) addition packets with crossed bit orders on all \(r=3p/2\) shared registers admits an exact uniform named witness in expected polynomial time. For every choice of four-digit port permutations, the digit count \(M\) satisfies
\[
       \left|M/4^{r-p}-1\right|\le (53/64)^{p/6}.
       \tag{1}
\]
Here “crossed” means that the two incident orders use different partitions of the four digits into even and odd. This includes the ordinary low/high swap. Even arbitrary translated crossed packets always have a witness. The count has a deterministic fully polynomial relative approximation scheme. Modifications allowing aligned edges are given below.

In the signed source representation with identifiable low XORs, recover the registers and packets from the received rows. Testing each constant-size packet gives its three frame permutations \(f_{ve}\) and the unique private completion of every allowed digit triple. The modular constraint at a packet \(v\) is \(\sum_{e\ni v}\sigma_{ve} f_{ve}(x_e)=0\bmod4\), with the output carrying sign \(-1\). An unused declared bit is free. Counts below are for digits; multiply by two per unused bit for the full named count. All sampling costs include reading the input, reconstructing its packets, and filling its original names. [Polynomial packet recovery](recovering-quaternary-registers-from-unlabelled-signed-clauses.md) · [Earlier open-component sampler and degree-three hardness](a-single-port-order-for-quaternary-witness-search.md) · [Closed-network implementation](../experiments/sampling_closed_quaternary_additions.py)

## The signed independent-set sum

Write \(\pi=(0,2,1,3)\) for bit swap. On each edge choose a common coordinate \(x\). Up to separate signed translations \(z\mapsto\pm z+b\) at its ends, the two orders are \(x,x\) on an aligned edge and \(x,\pi(x)\) on a crossed edge. Indeed the eight signed translations are precisely the permutations preserving the partition into opposite pairs. The other sixteen form their double coset through \(\pi\), since a bit swap sends this partition to a different one and the preserving subgroup interchanges the two other partitions. This can also be checked directly on the 24 permutations. Absorb the signs into incidence coefficients \(a_{ve}\in\{-1,1\}\) and sum the signed translations at a vertex into \(c_v\bmod4\).

Expand each modular constraint in the four characters \(i^{k_vz}\). The contribution with all \(k_v=0\) is \(4^{r-p}\). After division by this quantity the crossed edge factor is
\[
                 K(a,b)=\tfrac14\sum_{x=0}^3 i^{ax+b\pi(x)}.
\]
Both indices include their incidence signs. A zero index forces the other index to be zero on either edge type, so connectivity leaves exactly the all-zero sector and an everywhere-nonzero sector. The four-digit sum gives \(K(2,2)=0\). For \(a,b\in\{-1,1\}\) it gives
\[
       K(a,b)=\tfrac12 e^{-\pi i(a+b)/4},\qquad
       K(2,b)=K(b,2)=2^{-1/2}e^{\pi i b/4}.
       \tag{2}
\]
Suppose every edge is crossed. The frequency-two sites form an independent set \(I\). The odd frequencies on the other vertices now sum separately. Vertex \(v\notin I\) contributes a factor \(2\cos(\pi L_v/4)\), where
\[
       L_v=2c_v+\sum_{e=vw}a_{ve}\big(2[w\in I]-1\big).
\]
This is odd at every cubic vertex, so the magnitude of the cosine factor including its two is \(\sqrt2\). The edge magnitudes give \(2^{-3p/2+3|I|/2}\). The sites of \(I\) also supply the translation sign \((-1)^{\sum_{v\in I}c_v}\). Since \(4^{r-p}=2^p\), there is an integer identity
\[
          M=2^p+\sum_{\text{independent }I} 2^{|I|}
          (-1)^{\sum_{v\in I}c_v}
          \prod_{v\notin I}\operatorname{sgn}\cos(\pi L_v/4).
          \tag{3}
\]
The individual signs can cancel, and the total correction can have either sign. Zhao's Theorem 2 bounds the independence polynomial of a simple \(d\)-regular graph on \(p\) vertices at activity \(\lambda\ge0\) by \([2(1+\lambda)^d-1]^{p/(2d)}\). With \(d=3,\lambda=2\), taking absolute values in (3) proves (1). This is an established external theorem, arXiv v1 of September 18, 2009, published in *Combinatorics, Probability and Computing* in 2010. [Zhao, Theorem 2](https://arxiv.org/pdf/0909.3354)

## Sampling, counting and physical completion

Choose a spanning tree rooted at any packet. Assign independent uniform digits to its \(r-p+1\) non-tree registers. Work up the tree, using the invertible Latin constraint at each nonroot packet to set its parent register. The resulting word satisfies every equation except possibly the root. Every perfect digit word is reached by exactly one seed. The acceptance probability is \(M/4^{r-p+1}\), within \((53/64)^{p/6}/4\) of \(1/4\) and at least \(1/64\) at every possible cubic order \(p\ge4\). Each accepted digit word has exactly one private named completion. Draw unused names fairly. Independent calls thus give exactly uniform raw witnesses.

For relative width \(0<\epsilon\le1\) compare the error bound to \(u=\epsilon/(2+\epsilon)\) using rational integer powers. If the bound is at most \(u\), return \([(1-u)2^p,(1+u)2^p]\), with the free-bit factor restored. Otherwise (1)'s error bound exceeds \(u\), which forces \(p=O(\log(1/\epsilon)+1)\). Enumerate the spanning-tree seeds and return the exact count. This is a deterministic relative scheme in the printed length and \(1/\epsilon\).

The calibrated seven-window compiler accepts an independent uniform-witness routine. Pass the *original* signed clauses, in their original row and literal order, and the sampler just constructed. At every fixed retained order this supplies an exact expected-polynomial draw of the entire balanced physical configuration, including both selector sectors and all microscopic colors, with full reverse moment one. The complexity uses the explicit balanced print length. The two ordinary direct five-row printers also admit a zero-loss completion for every returned witness and either anchor value. Their perfect native fibers may have different sizes. A four-packet example below computes these differences explicitly. [Exact balanced completion](completing-uniform-witnesses-on-the-balanced-physical-template.md) · [Direct printer witness extension](sat-loss-at-five-row-private-junctions.md)

## Aligned orders

Let \(b\) be the number of aligned edges. With \(U\) their endpoints, fix every frequency in \(U\) in the nonzero sector. Write \(J\subseteq U\) for its frequency-two sites. The frequency-two set \(I\) outside \(U\) is independent in the original graph. The \(3p/2-b\) crossed edges contribute at most \(2^{-(3p/2-b)+(3|I|+3|J|)/2}\) in magnitude. Every odd site outside \(U\) still supplies a factor of magnitude \(\sqrt2\) after summation, even when its neighbor in \(U\) has its frequency fixed. The aligned factors have magnitude at most one. Summing the three choices at each marked vertex and all independent sets outside gives
\[
 \left|M/2^p-1\right|
 \le 2^b(2+\sqrt2)^{|U|}(53/64)^{p/6}
 \le 32^b(53/64)^{p/6}.
 \tag{4}
\]
The middle multiplier comes from \(2^{-|U|/2}(2+2^{3/2})^{|U|}\). Since \(|U|\le2b\) and \(32^6\,53^{128}<64^{128}\), all \(b\le p/128\) retain exponential decay. The preceding draw and relative counter apply on this range, with a constant enumeration cost for the bounded orders at which a coarse bound is insufficient.

There is an independent exact method for any mixture. Take a spanning forest of the aligned-edge subgraph, counting isolated vertices as components, and let their number be \(h\). On each tree assign vertex signs \(\lambda_v\) so that \(\lambda_v a_{ve}+\lambda_w a_{we}=0\) on every tree edge \(e=vw\). After summing the signed modular equations within each tree, its tree digits disappear and the known translation constants remain. Conversely, once the other digits are fixed, upward Latin substitution uniquely sets every forest digit. The resulting assignment satisfies all equations precisely when each of the \(h\) residual sums is zero. Tabulate the contribution of each free register's four values to the residual vector in \((\mathbb Z/4)^h\). A suffix dynamic program counts each possible sum, and its four child counts give exact uniform unranking. This costs \(4^h\operatorname{poly}(p)\) in bit operations, including infeasibility detection. In particular it applies at an extensive number of crossed edges when \(h=O(\log p)\).

Another tractable regime uses the graph of crossed edges after contracting the aligned components. Suppose it is simple and \(d\)-regular, \(d\ge3\), on \(h\) vertices. Aligned forest edges propagate one frequency \(k\) throughout a component with the signs \(\lambda_v\). Each further aligned edge either imposes no new condition or rules out the odd \(k\)'s. Its translation only modifies a phase. The remaining everywhere-nonzero sector is controlled by (2) on the quotient. At an odd block the two signs sum to a cosine of magnitude at most \(2\), or exactly \(\sqrt2\) in absolute value if \(d\) is odd and the state is allowed. Multiplying the crossed edge factors gives, for an independent set \(I\) of even blocks, absolute contribution at most \(a_d^{h-|I|}\) with \(a_d=2^{1-\lceil d/2\rceil}\). Zhao's bound now gives
\[
 \left|M/2^p-1\right|\le
 \left[a_d^{2d}\{2(1+1/a_d)^d-1\}\right]^{h/(2d)}.
 \tag{5}
\]
Its base per block is at most \([2^{1/d}a_d(1+a_d)]^{1/2}\le(27/32)^{1/6}<1\). This gives constant expected tree trials for large \(h\); small \(h\) admits exact counting by the forest. At a requested precision finer than the bound one has \(h=O(1+\log(1/\epsilon))\), so the same forest supplies the exact count in polynomial time. For example, splitting each vertex of a simple 4-regular graph into two cubic vertices linked by an aligned edge gives (5) with base \((161/256)^{1/8}\) per block. Both the aligned matching and the remaining crossed set can grow linearly.

Alignment can change the leading count. On an even cycle plus its diametrical matching, orient the cycle consistently and orient matching edges from its first half to its second. Each cubic vertex uses its single minority-direction edge as output. Vertex sign choices make the two coefficients on every aligned edge cancel. With all orders aligned the one residual equation vanishes, giving \(M=4\cdot2^p\). Crossing just one cycle edge leaves its aligned complement connected and its residual becomes \(x-\pi(x)=0\) up to sign. Exactly two digits pass, giving \(M=2\cdot2^p\). This holds on growing connected untranslated inputs. The forest sampler handles them exactly. The completely unrestricted mixed-order graph with many aligned components and an irregular crossed quotient retains a finite exact algorithm with potentially exponential cost.

The checker exhausts both double cosets, the signed independent-set sum, the forest counts and all tree seeds on finite simple cubic graphs. Literal witness tests include general signed frame presentations. The two direct microscopic encodings are scored at both anchor values. On a crossed \(K_4\) instance with 17 named source witnesses, the bare printer has seven distinct perfect-fiber sizes with largest/smallest \(1048576/13689\). The decorated printer has two with ratio \(4096/81\). These are exact finite ratios using the zero-loss local tables, and identify the physical role of the balanced compiler. The balanced callback test verifies its input order and witness interface. Its full registered-size guarantee follows from the cited composition. [Finite and growing controls](../experiments/check_sampling_closed_quaternary_additions.py)

## Irregular crossed neighborhoods

The distinct-neighbor condition also admits unequal degrees, parallel edges and loops. Form a simple graph \(Q\) on the \(h\) aligned components by retaining one edge between each pair of distinct crossed neighbors. Let its 3-core have \(k\) vertices, obtained by removing vertices with fewer than three remaining neighbors. If \(h>1\), the normalized count obeys
\[
       |M/2^p-1|\le 2^{h-k}(107/128)^{k/7}.
       \tag{6}
\]
Thus three distinct neighbors per component suffice throughout. When \(h-k\le k/32\), the correction still decays exponentially in \(h\), since \(2^7(107/128)^{32}<1\). The tree draw and relative counting algorithm use (6) directly. If the precision test fails on this range, the exact forest dynamic program costs only a polynomial in \(1/\epsilon\) and the input length.

For the proof write \(D_v\) for the full crossed degree, counting loops twice. The odd-sign sum at a block is bounded by \(\sqrt2\) for odd \(D_v\) and two for even \(D_v\). As in (5), the term with frequency-two set \(I\) has magnitude at most \(\prod_{v\notin I}a_{D_v}\). A loop forbids its block to be in \(I\); dropping this restriction can only increase the positive sum. Multiple edges give the same independence restriction as one. Every vertex has \(D_v\ge1\) for \(h>1\). Drop the edges incident to the removed vertices, summing their two weights at cost \(1+a_{D_v}\le2\) each. Within the surviving simple core, put \(d_v=\deg_{\rm core}(v)\). Replacing \(a_{D_v}\) by \(a_{d_v}\) also increases the bound since \(a_d=2^{1-\lceil d/2\rceil}\) is nonincreasing.

It remains to bound the weighted independence sum on a simple graph of minimum degree three. Give vertex \(v\) weight \(a_{d_v}\) when absent and one when present. Its sum squared is at most the sum on the bipartite double cover with the same measures on both copies of every vertex. The independent-pair swapping injection preserves the number of occupied copies at *each* vertex, so it preserves these unequal weights. Apply Theorem 1.12 of Sah, Sawhney, Stoner and Zhao on this triangle-free cover. Their graphical Brascamp–Lieb inequality permits a separate measure space at each vertex. Use a two-point measure and the edge indicator forbidding both occupied. After taking the square root, the bound is \(\prod_{uv}T_{ij}^{1/(ij)}\) with \(i=d_u,\ j=d_v\) and
\[
       T_{ij}=a_i^j[(1+a_j)^i-a_j^i]+(1+a_i)^j a_j^i .
\]
This is the integral on the complete bipartite graph with \(j\) copies of the first measure and \(i\) of the second. The theorem is published in *Inventiones Mathematicae* 221 (2020), 665–711, arXiv v3 of May 21, 2020. [Theorem 1.12](https://arxiv.org/pdf/1809.09462) · [Published manuscript](https://dspace.mit.edu/entities/publication/da8a59a8-a67c-4673-bc1d-d9fd55e4790e) · [Double-cover injection](https://arxiv.org/pdf/0909.3354)

For all \(i,j\ge3\), the new first term is at most its previous value times \(a_i^2\le1/4\) on replacing \(j\) by \(j+2\), since \((1+x)^i-x^i\) is increasing and \(a_{j+2}=a_j/2\). The second term acquires the factor \((1+a_i)^2/2^i\le9/32\). By symmetry the same bound holds upon increasing \(i\) by two. The initial values \(T_{33},T_{34},T_{44}\) equal \(53/64,107/128,161/256\). With \(q=(107/128)^{1/7}\) these give \(T_{ij}\le q^{i+j}\) on the initial pairs, and \(9/32<q^2\) propagates it to every pair. Finally \(\sum_{uv}(1/d_u+1/d_v)=k\). This proves (6). The positive independent-set bound \(q^k\) is attained on \(K_{3,4}\); the original character sum can have additional cancellation.

The finite check evaluates all 676 degree pairs through 28, the exact positive sum on \(K_{3,4}\), and both translated and untranslated ten-packet realizations. On growing irregular controls the quotient has 128 core blocks. Subdividing one edge introduces a 129th, degree-two block with the two-port connection realized by four actual cubic packets. Both counts return certified finite intervals and both samplers produce satisfying named words. [Irregular quotient tests](../experiments/check_irregular_quaternary_quotients.py)
