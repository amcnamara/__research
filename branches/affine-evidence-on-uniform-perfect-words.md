# What global parity observations reveal in the positive-leaf reduction

Use the [regular physical graph](gluing-high-girth-expanders-on-cut-edges.md) or any loopless graph with bounded maximum degree $D$. Print a positive NAE triple on each oriented edge $e=uv$ and its private leaf $z_e$. The data $x$ are the vertex bits. A uniform perfect word has data law $\pi(x)\propto 2^{|\delta(x)|}$. All arithmetic on bits below is over $\mathbb F_2$. A probe may contain arbitrary parities of data **and** leaves. For $k$ probes there is a deterministic $2^{O(k)}\operatorname{poly}(|G|)$ procedure for testing feasibility and constructing a perfect word with the reported answers. Any feasible answers have probability at least $(2(1+2^D))^{-k}$ in the actual uniform-perfect-word law. This holds even if the observations were selected to favor a particular signing.

## Exact projection and a witness for the observed parities

Introduce one selector $t_e$ per edge and write
$$
               z_e=1+x_u+t_e(x_u+x_v).
$$
Its two choices make the leaf opposite one endpoint. Every perfect word occurs, and for fixed selectors this is an affine map of all data with no restrictions on the data. Write the observations as $A x+Bz=b$ with $k$ rows, and let $B_e$ be the column of $B$ on leaf $e$. Fixing $x$, the residual right side is $c(x)=b+Ax+B(1+x_{\rm tail})$. The observation is feasible over its leaves precisely when
$$
             c(x)\in\operatorname{span}\{B_e:e\in\delta(x)\}.
$$
Conditional on $x$ the leaves on cut edges are independent fair bits and the remaining leaves are forced. Thus the conditional probability is zero on infeasible data and $2^{-r(x)}$ on feasible data, where $r(x)$ is the displayed span's dimension. The compatible leaf count is $2^{|\delta(x)|-r(x)}$. Feasibility is equivalently the exclusion of at most $2^k-1$ explicit affine data flats: for a nonzero row vector $y$, the excluded flat has $y c(x)=1$ and $x_u=x_v$ on every edge with $yB_e=1$.

For construction, substitute the selector formula in the $k$ observations. This gives $k$ quadratic equations on the data and selectors. Count their joint solutions by summing the $2^k$ binary quadratic character sums of their linear combinations and dividing by $2^k$. To evaluate a sign sum, eliminate a cross term $uv$ by summing those two bits in $uv+uL+vM+Q_0$. The result is twice the sign sum for $LM+Q_0$ on the remaining bits. When no cross term remains the affine sum is immediate. Integer bit lengths and the per-sum work are polynomial. These counts are for selector representations; positivity detects a perfect word, and fixing successive bits by the same calculation recovers one. Variables already fixed are substituted before elimination. With the recovered selectors held fixed, the observations on data are affine of rank at most $k$. The algorithm therefore also returns a data flat of codimension at most $k$ all of whose points have explicitly constructible compatible perfect extensions. Every compatible word lies on some such chart.

For the actual data law, let $\alpha=1/(1+2^D)$. Both values of a site have probability at least $\alpha$ given all other sites, by the effect of flipping one bit on the number of cut edges. Averaging preserves this bound under partial exposure. Any nonempty affine data flat of codimension $j$ has probability at least $\alpha^j$: expose the nonpivot sites first, then prescribe the unique pivot values. Apply this to one compatible selector chart. On its data flat the conditional observation probability is at least $2^{-k}$. The joint evidence probability is therefore at least $(\alpha/2)^k$. In particular, an unconditional sampler of the real law gives a conditional sampler in expected polynomial time for $k=O(\log |G|)$ and fixed $D$, by rejection after the feasibility check. For a sampler within TV error $\epsilon'$ the conditional error is at most $2\epsilon'/p$ when the evidence probability is $p$ and $\epsilon'<p/2$, by comparing restricted and normalized laws.

## A limitation even for the exact affine hull

On a fixed consistent branch suppose an algorithm imposes these $k$ parity answers and adds any affine consequences valid for **every** compatible perfect word. It may even take their full affine hull. The projection of its final affine chart on the vertex data still contains the entire compatible data flat constructed above. Hence the projected chart has codimension at most $k$. The data from a uniform draw on that chart are uniform on its projection, irrespective of how many sound affine consequences were deduced. The same conclusion holds if a fixed feasible selector chart is chosen first, even using a witness, and the sample is uniform on its intersection with the observations. It also holds componentwise for mixtures of such proposals. It concerns uniform chart sampling; the actual uniform-perfect-word law retains unequal numbers of leaf extensions.

For a $D$-regular graph on $N$ data sites and $M=ND/2$ edges, fair independent data have mean cut $M/2$ and a flip changes at most $D$ edge outcomes. By bounded differences and the volume of a codimension-$k$ flat,
$$
 \Pr_{\rm chart}\!\left[\,|\delta(x)|\ge(1/2+\tau)M\,\right]
             \le 2^k\exp(-\tau^2 N/2).
$$
The decision cutoff in the regular SAT reduction has fixed $\tau>0$. Even a small linear number of arbitrary full-register parity answers and complete affine inference leave this success probability exponentially small on **every** compiled YES. Completing the remaining leaves cannot change a data cut. Polynomial-time construction of a compatible perfect word above uses only the requested affine evidence. Constructing a word that also beats the cut threshold is the unresolved step. [Projection and evidence checks](../experiments/affine_evidence_on_uniform_perfect_words.py)
