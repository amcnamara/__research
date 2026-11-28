# Repeated witnesses force exponential variance in products of site weights on terminal supports

Consider a proposal on Boolean sites with probability proportional to the indicator of one nonempty symmetric rank-one terminal table times arbitrary nonnegative single-site weights. The matrix and weights may depend on every input clause. A mixture can choose a different matrix, hidden rank-two guard network, site weights and normalizer in each component. An admissible terminal has weight exactly the product specified for that terminal word. Hidden guards enter through the parity of their completions. Weighting a terminal by the ordinary number of its hidden completions gives a different proposal.

A component that gives appreciable mass to two far-apart words must give mass to many other words between them. This yields an exponential relative second moment for polynomial mixtures on an explicit connected SAT family and for the full positive physical law on a related connected family. The result allows spurious words throughout the cube. It strengthens the earlier obstruction for filters supported entirely on repeated codewords. [Terminal representation and exact filters](which-terminal-tables-survive-symmetric-rank-two-elimination.md)

## The two-endpoint inequality

Let $w,y$ have positive probabilities in one component $q$, and let $D$ be the coordinates on which they differ, with $d=|D|$. For $S\subseteq D$ put $z_S=w\mathbin\oplus 1_S$. By the principal-minor representation at $w$, membership of $z_S$ in the support of the terminal table is $\det A[S]$ for a binary symmetric matrix $A$ on $D$. The two endpoints pass, so $\det A=1$. Consider
$$
 f(s)=\det A[S]\det A[D\setminus S],\qquad S=\{i:s_i=1\}.
$$
Expand the determinants over the binary field. Permutations with a cycle of length at least three cancel by reversing the first such cycle in a fixed order. The remaining terms partition the sites into singletons and pairs. In the product on the two sides of the cut, a pair $ij$ contributes only when $s_i=s_j$. Equivalently, sum over all singleton/pair partitions of $D$, using factors $A_{ii}$ at singletons and $A_{ij}^2(1+s_i+s_j)$ at pairs. Thus $f$ has degree at most $\lfloor d/2\rfloor$. At zero its value is one. A nonzero multilinear Boolean polynomial of degree $t$ has weight at least $2^{d-t}$, since on each assignment outside a highest-degree monomial's variables the sum over those variables is one. Hence at least $2^{\lceil d/2\rceil}$ choices of $S$ have **both** complementary words feasible. The count is sharp for independent exchange pairs, with a diagonal singleton if $d$ is odd.

For each such $S$, the product of the two proposal probabilities is exactly $q(w)q(y)$. Across the two complementary words each disagreeing site uses each endpoint activity once; all other activities and both normalizers are fixed. Positivity at both endpoints suffices even when some site weights are zero. Summing the arithmetic-mean/geometric-mean inequality over these $S$ gives
$$
                 2^{\lceil d/2\rceil}\sqrt{q(w)q(y)}\ \le\ 1 .
$$
This counts the two complementary choices separately, once for each word. No bound on the ratios of the positive activities is needed. The classical binary delta-matroid representation supplies the principal minors. The degree calculation and the probability bound are the steps used here. [Bouchet and Duchamp](https://doi.org/10.1016/0024-3795(91)90020-W)

## A connected source with an exact sampler

Take $k$ path vertices, require no adjacent ones, and represent each bit by 24 linked copies. Two opposite binary implications on each consecutive pair of copies enforce equality. The edge clause on the first copy at adjacent vertices forbids two adjacent ones. These are actual constraints in a connected bounded-occurrence 2-CNF. The set $C$ of satisfying words has $F_{k+2}$ members, one repeated word for each path independent set. The target $P$ is uniform on $C$.

Say a codeword is heavy for a particular component if its mass is at least $t=2^{-3k/2}$. Our two-endpoint inequality implies that two heavy words differ on at most $3k$ visible bits, hence on at most $k/8$ underlying path bits. If a component has a heavy codeword, all its heavy codewords are within this radius of any one of them. Thus each component is heavy at no more than $B_k=\sum_{j\le k/8}\binom{k}{j}\le 2^{H_2(1/8)k}$ codewords. With $R$ components, delete their heavy codewords from $C$ and call the remaining event $G$. Then
$$
 P(G)\ge 1-RB_k/F_{k+2},\qquad Q(G)\le |C|t\le 2^{-k/2}.
$$
For $Q=\sum_j p_j q_j$, its normalized relative second moment is $\sum_x P(x)^2/Q(x)$. Cauchy–Schwarz on $G$ lower-bounds this by $2^{k/2}(1-RB_k/F_{k+2})_+^2$. Since $\log_2\varphi>0.694$ and $H_2(1/8)<0.544$, it grows exponentially for polynomial $R$ and even for $R\le 2^{0.14k}$. A missing target atom gives infinite second moment. The source is easy to sample exactly by counting independent-set suffixes with the Fibonacci recurrence, choosing each next bit in proportion to its remaining extensions, then writing its 24 identical copies. The equality links make the correlated write essential to this comparison. An arbitrary deterministic expansion of a sampled latent bit is outside the direct terminal-marginal class above.

## Transfer to the full positive spin law

Use the established IS ring compiler on the following connected 3-CNF at its bounded-occurrence source interface. On a path of $k+1$ free vertex bits, use 24 parallel edges per adjacent pair, each with a distinct Boolean output equal to the XOR of its two ends. Encode each output by four proper width-three clauses, with the output literal first to preserve the gate-packet identity. Vertex occurrence is at most 192 and each output occurs four times. The clean law is uniform on vertex words. On the $24k$ edge outputs it is uniform over the $2^k$ repeated parity words, since each vector of path differences has exactly two vertex preimages.

Write $E$ for the multiset of $24k$ edges. In the established bridge comparison all clean words have equal weight and physical mass $\alpha\ge [4(1+u)^{N+5|E|}]^{-1}$, with $N\le64|E|$ and $u\le 2^{-95}$. To apply the bound here, summing each private output and its four gates at fixed vertex inputs yields $(1+u)^5$ independently for each parallel edge. The two possible vertex values at a fixed end account for the two preimages. The passive and minority-selector estimates do not use expansion of the source graph. The compiler's selector expander and all strengths are unchanged. Therefore the edge marginal of the full physical target dominates $\alpha$ times the clean uniform repeated law pointwise. [Clean weight, gate summation and selector bounds](sampler-counterexamples.md#transferring-the-uniform-code-to-the-physical-ring)

Suppose the proposal's marginal on these actual edge output sites is a mixture of the specified weighted terminal tables. Every other conditional distribution in the full proposal is unrestricted. Take the same event $G$, now on the repeated path differences. Its physical probability is at least $\alpha(1-RB_k/2^k)_+$. The proposal mass is at most $2^{-k/2}$. Consequently the full relative second moment is at least
$$
 \frac{2^{k/2}}{16(1+u)^{3312k}}\left(1-\frac{RB_k}{2^k}\right)_+^2 .
$$
For polynomial $R$ this exceeds $2^{0.49k}/64$ for sufficiently large $k$. The source has $96k$ clauses and the fixed-strength physical compiler has linear size before indexing. The lower bound is superpolynomial in indexed input length. A sampler using independent fair path differences and explicit repeated writes generates the clean restriction exactly. The full law also has positive mass on defects and on other selector settings.

The component count is the resource being bounded. A nonnegative factor of arbitrary complexity on $s$ additional binary sites can be absorbed, if the otherwise multiplicative weights retain this form, by conditioning those sites and treating their at most $2^s$ outcomes as separate pinned components. The same argument accommodates $o(k)$ such binary coordinates in total per original component, including latent coordinates integrated by ordinary positive summation when pinning leaves the rank-one terminal presentation intact. A linear number of copied coordinates, general pushforwards and unrestricted numbers of latent completions require separate analysis. [Enumeration and product-activity checks](../experiments/product_weights_on_repeated_terminal_witnesses.py)
