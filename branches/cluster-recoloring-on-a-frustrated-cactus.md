# Cluster recoloring from fixed defects on a chain of triangles

Join $k$ vertex-disjoint signed equality triangles by $k-1$ bridge edges. Give each triangle odd sign parity, so every spin word fails at least one equality per triangle. The graph has $3k$ vertices and $4k-1$ edges. Printing the two padded implications per equality gives a connected formula with minimum violation count $k$. The homogeneous active target assigns a source word $x$ probability $`\mu(x)\propto t^{d(x)}`$, where $d(x)$ is its number of failed equalities and $`0\lt t<1`$ is fixed. A signed Swendsen–Wang sweep retains each satisfied edge independently with probability $1-t$ and assigns an independent fair spin orientation to each retained component, respecting its edge signs. Start from any specified minimum-error spin word and write $`Q_s`$ for the law after $s$ sweeps. [Active clause weights](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases) · [Frustrated-cycle transition](cluster-recoloring-on-a-frustrated-cycle.md)

Put $`\beta=(1-t)(1-t/2)`$. The relative second moment $`C_s=\sum_x\mu(x)^2/Q_s(x)`$ is polynomial in $k$ exactly when $`k\beta^{2s}=O(\log k)`$, and bounded exactly when $`k\beta^{2s}=O(1)`$. If $`k\beta^{2s}\to v<\infty`$ as $`k\to\infty`$, then
```math
                       C_s\longrightarrow \exp\!\left(\frac{2(3+t^2)}{3}\,v\right).
```
The polynomial threshold also holds for any mixture over polynomially many clause-selected minimum-error starts with the same sweep budget. Sampling the initial defect position independently and uniformly on every triangle gives the faster rate $`\alpha=(1-t)/2`$ in both threshold criteria.

## Spin lifts and the four-state block

Mark a wall on every failed equality. A legal wall word has odd parity on each triangle and arbitrary bridge bits. Each has exactly two spin lifts. Fix a root spin and propagate along a spanning tree. The omitted edge from each triangle is consistent precisely under its parity condition. For any retained set, the spin recoloring is uniform on the compatible spins. The compatible wall words form a product of odd subsets of opened edges in each triangle and arbitrary subsets of opened bridges. Every word has the same two lifts. Thus the wall outcomes are independent across the blocks and bridges given the retained bonds. The initial bond draws are themselves independent across these blocks given the old walls. This factors the entire wall transition, even when a retained spin component crosses several bridges. The root is an independent fair spin after any positive number of sweeps. The target also factors in these coordinates.

Label the triangle states by their singleton wall $1,2,3$ or by $D$ when all three edges fail. Set $u=t/2$. From singleton $i$ the probabilities to stay, go to each different singleton, and go to $D$ are respectively $`(1-u)^2,\ u(1-u),\ u^2`$. From $D$ all four probabilities are $1/4$. For example, this follows by forcing the old failed edge open, opening each of the other two with probability $t$, and choosing uniformly among the odd subsets of the opened set. A bridge has wall probabilities $t/2$ and $1/2$ from its states zero and one. Its stationary probability of one is $p=t/(1+t)$. [One-dimensional cluster dynamics](https://arxiv.org/abs/cond-mat/0603038)

Each singleton has target mass $r=1/(3+t^2)$ and $D$ has mass $d=t^2r$. Subtraction of two singleton coordinates multiplies their difference by $`\beta=(1-u)^2-u(1-u)`$. The mass of $D$ obeys $z'=u^2+(1/4-u^2)z$. Put $`\gamma=(1-t^2)/4`$. At sweep $s$ from a specified singleton the probabilities are
```math
 z_s=d(1-\gamma^s),\qquad m_s=(1-z_s)/3,\qquad
 q_s(i)=m_s+2\beta^s/3,\quad q_s(j)=m_s-\beta^s/3\quad(j\ne i).
```
For a ground start each bridge initially has zero walls. Its wall probability after $s$ sweeps is $`w_s=p(1-\alpha^s)`$. All three decay rates are positive and $`\gamma<\alpha<\beta<1`$.

## Full active moment

For $`s\ge1`$ the exact moment is $`C_s=T_s^k B_s^{k-1}`$, where
```math
 T_s=\frac{r^2}{m_s+2\beta^s/3}+\frac{2r^2}{m_s-\beta^s/3}+\frac{d^2}{z_s},
 \qquad B_s=1+\frac{(p-w_s)^2}{w_s(1-w_s)}.
```
The global spin has cost one. At zero sweeps the point-mass start misses target words. To find the rate, write $`T_s-1=\sum_a(q_s(a)-\mu(a))^2/q_s(a)`$. The singleton-location difference vector is $`\beta^s(2,-1,-1,0)/3`$. The remaining difference is $`O_t(\gamma^s)`$ in every coordinate. All four denominators tend to their positive target masses. Consequently $`T_s-1\sim [2/(3r)]\beta^{2s}`$ and $`B_s-1\sim t\alpha^{2s}`$. This proves the stated critical limit. Enlarging the constants over the finitely many smaller $`s\ge1`$ gives $`\log C_s=\Theta_t(k\beta^{2s})`$ uniformly, since the location difference is nonzero at each finite sweep.

For a mixture of $R$ starts, let $`H(P,Q)=\sum_x\sqrt{P(x)Q(x)}`$. For a single start $`H(\mu,Q_s)`$ factors over the blocks. On one triangle,
```math
 1-H(\mu_\triangle,q_s)=\frac12\sum_a
      \frac{(q_s(a)-\mu_\triangle(a))^2}{(\sqrt{q_s(a)}+\sqrt{\mu_\triangle(a)})^2}
      =\Theta_t(\beta^{2s})
```
uniformly for $`s\ge1`$. The bound is identical for every initial choice of singleton. Subadditivity of the square root and Cauchy–Schwarz give $`H(\mu,Q_{\rm mix})\le\sqrt R\,\exp(-c_t k\beta^{2s})`$. Jensen gives $`C(\mu,Q_{\rm mix})\ge H(\mu,Q_{\rm mix})^{-2}`$. Conversely convexity in the proposal bounds its moment by the common single-start moment. This proves the same polynomial criterion when $`R=k^{O(1)}`$.

If the start is uniform over ground words, its defect positions are independent uniform singletons and all bridges are satisfied. The location difference vector then vanishes. Use the same formula for $`T_s`$ with $`\beta^s`$ replaced by zero. Now $`T_s-1=\Theta_t(\gamma^{2s})`$ and the $k-1$ bridges give the leading term. In particular, if $`k\alpha^{2s}\to v<\infty`$ then $`C_s\to e^{tv}`$. Directly sampling each triangle's four-state target, each bridge's Bernoulli target and the fair root also gives an exact linear-work active sampler. The fixed-strength physical marginal introduces additional selector and gate weights outside this calculation.

Run the spin-and-bond enumeration from the repository root.

    python3 -B experiments/frustrated_cactus_cluster.py

The enumeration checks 24,960 full spin transition probabilities on one triangle and two joined triangles for two sign layouts and three rational values of $t$. Direct iteration verifies 120 moments through five sweeps from deterministic and uniform ground starts. With $k=32,t=1/3$, the first three moments from fixed defects are approximately $`77{,}091{,}975`$, $207.108$ and $5.56910$. From uniformly placed defects they are $4.88927$, $1.15156$ and $1.01479$. [Reproducer](../experiments/frustrated_cactus_cluster.py)
