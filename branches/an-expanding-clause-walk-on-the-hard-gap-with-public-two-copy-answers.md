# An expanding clause walk on the hard gap with public two-copy answers

A deterministic permutation of the filler endpoints in the numbered kernel construction gives its actual clause–variable–clause walk spectral gap at least $1/170000$. For a proper five-occurrence input of $m$ clauses the output still has $4900m$ clauses, the same integer optimum, and a public parser for its compatible two-copy three-label lists. On this hard family at **three** copies it is NP-hard to distinguish a perfectly agreeing collection of three-label answers from the case in which every such responder has a constant rate of disagreement at complete shared left questions. This rate is measured using two independently sampled incident clause tuples. A fixed nonzero gap suffices even though the answers can disagree on smaller subtuples. The proof gives an old word with an explicit score. [Conflicting-list decoder](recovering-a-sat-word-from-disagreements-on-repeated-clause-questions.md) · [Numbered endpoint transformation](../experiments/expanding_the_clause_walk_by_rewiring_unused_helpers.py)

## Routing the existing filler occurrences

Before the occurrence split, let there be $R\ge8$ proper rows. The split has one primary row $C_r$ per base row, two guards $G_{r,i,\pm}$ for each of its three clones $z_{ri}$, and a private helper $h_{ri}$. A guard reads the implication from $z_{ri}$ to its next occurrence, together with $\pm h_{ri}$. Group the $3R$ helpers into $R$ triples. On each group print the three previous filler clauses $(-a,-b,-c),(-a,b,-c),(a,-b,-c)$. Their zero assignment satisfies every group. Each named variable still occurs five times and every printed row has three distinct sites.

Put $s=\lfloor\sqrt{R/8}\rfloor$. Split the numbered $R$ rows into $s^2$ contiguous groups with lengths differing by at most one. Each length is between 8 and 32. When $R\ge2312$ each length is at most nine, since $s\ge17$ and $R<8(s+1)^2$. On each group $x$ the permutation $\tau$ cycles its rows. Use the first eight positions as directed ports of the Margulis–Gabber–Galil multigraph on $(\mathbb Z/s)^2$. The four forward maps are $(i+2j,j),(i+2j+1,j),(i,j+2i),(i,j+2i+1)$. The other four are their inverses. Let $\pi$ exchange each forward port with its reverse at its endpoint, fixing surplus positions. Loops and parallel edges retain all their port names. The new filler triple at index $r$ is
\[
               (h_{r,0},h_{\tau(r),1},h_{\pi(r),2}).
\]
The row number, guard cycles and all primary literals retain their original encodings. A parser checks the three actual signed filler rows before restoring the former schedule in memory and applying the old proof-type or SAT parser. The inverse then reproduces the supplied schedule. [Old optimum and public parser](old-gap-sat-remains-hard-with-every-two-copy-three-label-answer-supplied.md)

## The gap of the walk on the printed clauses

For a real function $f$ of the $R$ raw indices write $D_\rho=\sum_r(f_r-f_{\rho(r)})^2$. Let $u_x$ be the group mean, $k$ the maximum group size and $I=\sum_{x,r\in x}(f_r-u_x)^2$. The cycle of length $d$ has Laplacian gap $4\sin^2(\pi/d)$. Here $8\le d\le k$. Concavity of sine on $[0,\pi/6]$ gives $I\le (k^2/36)D_\tau$. The unnormalized torus Laplacian has gap $\lambda\ge8-5\sqrt2>9/10$ by the published expander bound. At $s=1$ the between-group variance vanishes. At all sizes, comparing the two endpoint means along each active port through its two individual values gives
\[
 \sum_x(u_x-\bar u)^2
 \le \frac{3}{2\lambda}(2I+D_\pi).
\]
Here $\bar u$ is the unweighted group mean. Each port value is used once at each end before the change of variable under $\pi$. The sum of squares bound uses the three successive differences between the means. The original graph theorem and Karayel's formalization cover the labelled multigraph, with its loops and repeated edges. [Gabber and Galil, JCSS 22 (1981)](https://doi.org/10.1016/0022-0000%2881%2990040-4) · [Karayel, Archive of Formal Proofs, March 2023](https://isa-afp.org/entries/Expander_Graphs.html)

Taking $a=\bar u$ yields
\[
 \sum_r(f_r-a)^2\le I+k\sum_x(u_x-\bar u)^2
                  \le C(D_\tau+D_\pi).
\]
One can take $C=70$ at $k\le9$ and $C=3100$ at $k\le32$. Indeed the two coefficients are at most $(k^2/36)(1+10k/3)$ and $5k/3$.

For arbitrary values $F$ on the $10R$ printed clauses take $f_r=F(C_r)$. Let $E$ be the sum of squared differences over distinct unordered pairs of mutually incident printed clauses, counting a pair only once. Assign the six own guards and the three indexed filler rows to primary $C_r$. A path to an own guard has length one. A path to an own filler uses $G_{r,0,+}$ and has length two. At most four paths use any one edge, so the sum of squares about their assigned primary values costs at most $8E$. To connect $C_r$ to $C_t$ for $t=\tau(r)$ or $t=\pi(r)$ use
\[
       C_r,\ G_{r,0,+},\ F_{r,0},\ G_{t,i,+},\ C_t
\]
with $i=1$ or $2$ respectively. Here $F_{r,0}$ denotes the first signed filler clause at index $r$. Every step uses an actual common clone or helper. The maximum edge congestion of these directed paths together is two, including when $t=r$. Thus $D_\tau+D_\pi\le8E$. The sum of squared differences from $a$ over all clauses is at most $(16+20\cdot8C)E$. Each distinct neighboring clause is selected by the actual walk with probability at least $1/15$ because each of three sites occurs in five clauses. Its unnormalized Dirichlet form is at least $E/15$. The spectral gap therefore exceeds $1/170000$ for $R\ge2312$ and $1/7500000$ for every $R\ge8$.

## Two gap-preserving source reductions

Starting with Feige's five-occurrence SAT gap of $\epsilon$, the exact integer-loss kernel construction has $R=490m$ and $10R=4900m$. A nonempty such source has $m\ge5$, so the stronger gap applies. Every coherent witness lifts with the same cost and the old majority decoder charges each old loss to its own primary or guard failure. The filler rows only contribute nonnegative loss, and all of them pass at zero helpers. Thus the pointwise inequalities and the public two-copy responses transfer unchanged to the new numbering. On a NO every word loses fraction $h\ge\epsilon/4900$. A complete three-copy list table must have full shared-address disagreement $\delta\ge h^3/(36\cdot170000)$. The bound also applies to a fresh randomized responder with independent draws by sampling one answer at each right context and taking expectations. On YES a satisfying word supplies perfectly compatible singletons. Testing the optimum of this explicit polynomial-size list game, up to any smaller constant gap, is therefore NP-hard. A uniform polynomial-cost BQP responder on every YES with mean disagreement below $(\epsilon/4900)^3/(72\cdot170000)$ would decide SAT in BQP by constructing and checking an old word. Finding it remains open. [Feige, JACM 45 (1998), §2.1 Proposition 2](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=7) · [Exact Boolean kernel decoding](old-gap-sat-remains-hard-with-every-two-copy-three-label-answer-supplied.md)

Applying the same split and endpoint permutation **directly** to the five-occurrence source gives $10m$ rows and a NO fraction at least $\epsilon/20$. Indeed each inconsistent occurrence cycle costs at least one failed guarded implication. Majority among its five clone bits changes at most two positions. Each old row that fails after rounding either already failed on its received primary row or contains a changed occurrence. Thus its total loss is at most twice the printed loss, while a coherent assignment lifts with the same loss. Bounded small $m$ can be handled directly or by taking a fixed number of disjoint input copies before applying the connecting split. This cheaper variant provides the same constant-gap conflicting-list hardness. The public two-copy proof uses the kernel variant.

The checker reversed 228,633 labelled row ports and compared 1,024 actual coherent and perturbed word costs on the direct split. On both 73,500-clause kernel inputs it checked every signed filler, five-occurrence counts, the complete types parser, and the 88,200 internal and 58,800 external path edge uses for each print. The clauses-only near-word lost one row on the NO and zero on the YES. The YES witness produced ten marked mismatches among 64 stars and zero loss on 1,920 sampled ordinary clauses and the corresponding 36,480-row and 48,000-row concealed native prints. [Complete endpoint and word checks](../experiments/check_expanding_the_exact_five_occurrence_sat_gap.py)
