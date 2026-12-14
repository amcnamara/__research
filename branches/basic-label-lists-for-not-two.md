# Decoding Håstad's folded Not-2 verifier from basic label lists

The annotations of the [signed reduction](prescribed-exceptions-in-near-parity-sat.md) give its basic projection game and the folded-table addresses. Suppose lists of at most $k$ answers to each *basic* left question contain a perfect answer on a question-weighted fraction $`\lambda`$. The decoder constructs an entire native word with score at least $`\lambda\beta_k`$, where $`\beta_k=\mathbb E|\sum_{j=1}^k X_j|/k`$ for independent fair spins. The prediction loses a factor of order $`\sqrt k`$. The shared coordinates of the smooth extension cost nothing in this bound. All alphabets and verifier parameters below are fixed.

## Exact violation probability

Write $`u,v,\pi`$ for a basic game edge with $`\pi:[L_0]\to[M_0]`$ exactly $d$-to-one and the verifier's actual edge weights. The extension sends both provers the same $T$ independent extra right questions. Choose any public dictionary $h$ assigning one label to each basic right question. For every extended right question use the dictator at the tuple of its $T+1$ dictionary answers. Choose any odd function $`F_u`$ of $`M_0`$ spins for the left. Read it on the slice of the extended query $x$ in which the answers to all shared questions are fixed by the same $h$. Each output defines a folded table. The construction works with repeated question names and with the original coordinate permuted in the right tuple. [Håstad, Sections 3–4](https://people.kth.se/~johanh/sicompnottwo.pdf)

Let $`c_u(a)=\mathbb E_X F_u(X)X_a`$. Define $`A=\mathbb E_{u,v,\pi} c_u(\pi h(v))`$ and $`r=\mathbb E_{\delta}\delta/d`$. Before deleting collisions or rationally reweighting tests, the mean parity correlation and raw clause violation of this explicit pair of tables are respectively
```math
                       (1-r)A,\qquad (3-r)(1-A)/24. \qquad (1)
```
The chosen right index $j$ projects into the left slice at coordinate $`a=\pi h(v)`$. With probability $1-r$ the right outputs are $`Y,-YX_a`$ for a uniform spin $Y$ independent of the entire left query. Upon reset both outputs equal $`X_a`$. The three outputs $F,G,H$ each have zero mean. Their pair means are $rA,rA,r$ and their triple mean is $-(1-r)A$. Substitution in $`\mathbf1_{\mathrm{wt}=2}/3=(3-F-G-H-FG-FH-GH+3FGH)/24`$ gives (1). Each printed block incurs at most one failure among its three raw clauses. If total variation from the ideal test is at most $`\eta`$, the raw loss changes by at most $`\eta/3`$. Hence the following strict threshold gives a word of raw loss below $`1/8-\alpha`$.
```math
                       A>t_\alpha=\frac{24\alpha+8\eta-r}{3-r}. \qquad (2)
```
The algorithm checks success by scoring the explicit printed clauses.

For given templates $F$, maximize $A$ exactly by choosing $h(v)$ separately to maximize $`\mathbb E_{u,\pi\mid v} c_u(\pi b)`$ over $`b\in[L_0]`$. This choice also determines the previously unspecified shared slice on the left. Conversely, given $h$, put
```math
            p_u^h(a)=\Pr[\pi h(v)=a\mid u],\qquad
            K(p)=\mathbb E_X|p\cdot X|.
```
The best $`F_u`$ is the sign of $`p_u^h\cdot X`$, with any odd rule on ties. It achieves $`\mathbb E_u K(p_u^h)`$. Even an arbitrary folded extended left table cannot improve this optimum for that fixed right dictionary. Conditioning on the shared questions preserves the original edge distribution given $u$, and the objective multiplies the left output by a linear functional of the spins in the indicated slice. On every genuine NO, every $h$ therefore satisfies $`\mathbb E_u K(p_u^h)\le t_\alpha`$.

The outer game value is $`V=\max_h\mathbb E_u\max_a p_u^h(a)`$. The optimum of this family of folded words obeys
```math
             V\ \le\ \max_h\mathbb E_u K(p_u^h)\ \le\ \sqrt V .
```
Indeed $`\max_a p_a\le K(p)\le\|p\|_2\le\sqrt{\max_a p_a}`$. The lower bound tests a single coordinate $`X_a`$ against $`p\cdot X`$ and the upper bound uses Cauchy–Schwarz. Apply Jensen when averaging over $u$. Any dictionary with score at least $`z\ge0`$ produces a basic labeling of value at least $z^2$ by taking the most frequent projected answer separately for each $u$.

## Two list templates and an LP rounding

Give $u$ a nonempty list $`S_u`$ of basic answers. Use $`F_u^\pm=\mathrm{sign}(\sum_{a\in S_u}X_a)`$ away from ties and $`\pm X_{\min S_u}`$ on ties. Both functions are odd. Averaging them gives the permutation-symmetric sign with zero on ties. Its singleton coefficients equal $`\beta_{|S_u|}`$ on the list and zero elsewhere. This follows by summing the coefficients and taking the expected absolute sum. The two templates use one common choice of $+$ or $-$ across all questions.

Suppose $`(\ell,h_*)`$ is a perfect basic strategy. Evaluate the unknown fixed $`h_*`$ against the average template. This gives $`\mathbb E_u {\bf1}_{\ell(u)\in S_u}\beta_{|S_u|}`$. Try both public templates, each time computing its own public best $h$. At least one achieves that lower bound. For $`|S_u|\le k`$ and coverage $`\lambda`$ the score is at least $`\lambda\beta_k`$. Indeed $`\beta_k=\binom{2m}{m}/4^m`$ for $k=2m$ or $2m+1$, a nonincreasing sequence. With an imperfect basic strategy the same proof weights the event $`\pi h_*(v)\in S_u`$ on edges. The bound for one unknown answer in a list of size $k$ is minimax sharp. For any odd table, choosing signs of its singleton coefficients gives $`\sum_{a\in S}|c(a)|\le\mathbb E|\sum_{a\in S}X_a|=k\beta_k`$. Averaging over randomized strategies gives the same upper bound on the worst-label guarantee.

A polynomial algorithm for fixed $s$ enumerates up to $s$ basic questions and their labels, pins those domains, and propagates deletions to a fixed point. On each edge remove a left answer with no right preimage in the current domain and a right answer whose projection is absent on the left. Discard any branch with an empty domain. Every correct pinning retains the entire perfect strategy. If one such branch has $`\mathbb E_u\beta_{|S_u|}>t_\alpha`$ for its surviving left domains, the two templates recover a word. Full domains may survive on a YES.

More generally suppose basic projection-LP marginals $`x_u,y_v`$ are supplied, with $`\pi_*y_v=x_u`$ on every edge. Select $`F_u`$ as the sign of $`x_u\cdot X`$ with an odd tie rule. Compare the best public $h(v)$ to drawing $b$ according to $`y_v`$. The mean score of the draw is
```math
      \mathbb E_{u,v,\pi}\sum_b y_v(b)c_u(\pi b)
       =\mathbb E_u\sum_a x_u(a)c_u(a)=\mathbb E_u K(x_u).
```
The best response therefore achieves at least this score. Among LP marginals supported on domains of size $`k_u`$, convexity and permutation invariance of $K$ imply $`K(x_u)\ge\beta_{k_u}`$. A polynomial-time conditional LP test can strengthen domain propagation. On every pinned branch solve LP feasibility, exclude each label whose maximum feasible mass is zero, and round any feasible solution. A correct branch retains every planted label. Any discovered marginals with score above (2) suffice. Regularity of the projections makes the uniform question marginals feasible in the unpinned LP. Maximizing the sum of their entropies always returns these uniform marginals. The symmetric tie average then has ideal score $`\beta_{M_0}`$ against each fixed dictionary on every input, including genuine NO. Choosing a different best dictionary for each individual tie template can improve the score. Producing sufficiently concentrated lists or marginals on every YES remains open.

The [finite checker](../experiments/basic_label_lists_for_not_two.py) enumerates folded tables, an extended projection test, basic dictionary optima and list responses with exact arithmetic.

## Conditioning a basic projection Gram

Take a feasible vector relaxation of the basic game. At each question its label vectors are pairwise orthogonal and sum to a common unit vector $z$. All cross-question inner products are nonnegative. Each projection edge satisfies $`w_{u,a}=\sum_{b:\pi b=a} w_{v,b}`$. These are linear Gram conditions, writing the vector equalities as zero squared distances. On every YES the integral strategy gives a feasible Gram. Uniform marginals are an additional condition here.

For every basic left anchor $(q,b)$ of positive mass $`p_{qb}=\|w_{q,b}\|^2`$, calculate
```math
          x_u(a)=\langle w_{q,b},w_{u,a}\rangle/p_{qb}
```
and define the right marginals the same way. Orthogonality gives $`\langle w_{q,b},z\rangle=p_{qb}`$. Nonnegativity and the projection equalities make these distributions a feasible basic LP solution. Try all resulting weighted-majority templates and compute each one's best right dictionary. Write
```math
 H=\mathbb E_u\sum_a w_{u,a}w_{u,a}^{\mathsf T},\qquad
 P=\mathbb E_q\mathop{\mathrm{Proj}}\nolimits\mathop{\mathrm{span}}\nolimits\{w_{q,b}:b\in[M_0]\}.
```
Both question averages are the basic left marginal. Some tested word has $`A\ge\mathop{\mathrm{tr}}\nolimits(HP)`$. Indeed $`K(x)\ge\max_a x_a\ge\sum_a x_a^2`$. Average this last sum over $u$ and over anchors drawn with weights $`\Pr[q]p_{qb}`$. The resulting sum is
```math
 \mathbb E_{q,u}\sum_{a,b:p_{qb}>0}
           \langle w_{u,a},w_{q,b}\rangle^2/p_{qb}=\mathop{\mathrm{tr}}\nolimits(HP).
```
In particular, when the basic left label masses are all $`1/M_0`$, orthogonality gives $`P=M_0H`$ and $`\mathop{\mathrm{tr}}\nolimits H=1`$. The achieved score is at least $`M_0\mathop{\mathrm{tr}}\nolimits(H^2)=M_0/r_{\rm eff}`$ with $`r_{\rm eff}=1/\mathop{\mathrm{tr}}\nolimits(H^2)`$. Every such feasible Gram on a genuine NO must have $`M_0/r_{\rm eff}\le t_\alpha`$. More generally $`P\succeq H/p_{\max}`$ with $`p_{\max}=\max_{q,b}p_{qb}`$, giving the score lower bound $`\mathop{\mathrm{tr}}\nolimits(H^2)/p_{\max}`$.

The algorithm only reads the left-left cross entries of this Gram. They may be supplied to entrywise precision $`\nu`$ from a feasible Gram. Build the majority weights from the unnormalized cross entries, including every anchor. For one anchor and one question the loss against its true unnormalized linear functional is at most $`2M_0\nu`$: the approximate signed sum is within $`M_0\nu`$ of the true sum for every spin word, and maximizing its sign costs at most twice that discrepancy. Odd tie-breaking still works. Summing over anchor labels and averaging over question names gives a loss of at most $`2M_0^2\nu`$. A tested word therefore succeeds whenever $`\mathop{\mathrm{tr}}\nolimits(HP)-2M_0^2\nu>t_\alpha`$. This extraction avoids dividing approximate entries by small anchor masses. Constructing a high-overlap Gram uniformly remains open.
