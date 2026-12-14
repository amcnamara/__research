# Thermal sign queries when the cycle parity is hidden

Consider a connected cycle of $`n\ge3`$ signed equalities with arbitrary hidden edge signs $h$. The homogeneous active law has fixed wall odds $`0\lt t<1`$. Write $p=t/(1+t)$, $`a=\bigoplus_i h_i`$, and $`e_i=x_i\oplus x_{i+1}\oplus h_i`$ for the thermal errors. The edge differences of a spin word have even parity. Thus the errors have the product Bernoulli($p$) law conditioned on parity $a$, with two equiprobable spin lifts. A randomized sampler may adaptively query up to $r$ individual edge signs on each draw. Set $k=n-r$. The minimax moment $`C^*_{\rm cyc}`$ is the least worst-signing relative second moment of the complete active spin word, including both possible input parities. [Active cycle law](cluster-recoloring-on-a-frustrated-cycle.md)

**Theorem.** For fixed $p$, put $`\delta=(k-2pn)_+`$. Positive constants depending only on $p$ give
```math
  c_p e^{c_p\delta^2/n}\ \le\ C^*_{\rm cyc}(n,k,p)\space
       \le\ A_p e^{A_p\delta^2/n}.
```
The minimax moment is bounded exactly for $`\delta=O(\sqrt n)`$ and polynomial exactly for $`\delta=O(\sqrt{n\log n})`$. Exact sampling has a distinct boundary. One sign can always remain unread, and an exact sampler can leave $2p(1-p)n+o(n)$ signs unread on average. A sampler that leaves at least two unread on every draw cannot be exact for all signings.

## The two attainable count laws

Let $`P_j=\binom njp^j(1-p)^{n-j}`$, $d=(1-2p)^n$ and $`z_a=(1+(-1)^a d)/2`$. The target error count has mass $`P_j/z_a`$ at $`j\equiv a\pmod2`$. For $`k\ge1`$, the symmetrized proposals have count distributions
```math
  Q_a(j)=2\,\mathbf1_{\{j\equiv a\pmod2\}}q_j,\qquad
  q_j=\Pr(H+B_k=j),\quad B_k\sim{\rm Bin}(k,1/2),
```
where $H$ has any law $`\nu`$ on $`\{0,\ldots,n-k\}`$, independently of $`B_k`$. The same $`\nu`$ governs both parities. Within each count layer all error positions are uniform.

To see this, simulate any sampler on a random permutation of the signs masked by a uniformly random **even** edge vector. Undo the permutation and mask on its output differences, then reconstruct spins with a fair root. Both operations preserve the even difference space, and each simulated query uses one original query. The worst moment can only decrease by convexity and by choosing the target root conditional. The permutations and masks are transitive on signings of each parity and on error positions at each fixed count, with the latter permutations composed with a compensating even mask to fix a given signing.

For a uniform signing of parity $a$, fix the coins and pad the transcript to $n-k$ distinct reads. Its answers are unbiased and have the same law for both values of $a$ because at least one sign remains. The queried-error count $H$ is determined by that transcript and the coins. The unread errors are uniform over words of parity $a-H$ modulo two. Conditional on $H$, this gives twice the fair binomial masses on the required parity, proving the display. Conversely, query a uniformly chosen $(n-k)$-subset. Draw $H$ from $`\nu`$, reverse that many uniformly chosen queried signs, and fill the unread differences uniformly subject to the total output difference parity being even. This works on every fixed signing. Each compatible spin word with $j$ errors has proposal probability $`q_j/\binom nj`$. At fixed rational odds the constructive count laws below are polynomial-time evaluable from the printed signs. The read cap measures sign access for drawing a sample. Scoring an arbitrary supplied word from an oracle can require all signs.

The exact optimal value is therefore
```math
 C^*_{\rm cyc}=\min_\nu\max_{a=0,1}
       C_a(\nu),\qquad C_a(\nu)=\frac1{2z_a^2}
                \sum_{j\equiv a\ ({\rm mod}\ 2)}\frac{P_j^2}{q_j}.
```
With $k=0$, all signs can be read and exact conditioned sampling gives one.

## Comparison with the path including the extreme layers

For the same count law let $`M(\nu)=\sum_j P_j^2/q_j`$ be its path cost. Every term, including the first and last feasible count in each parity class, appears in
```math
       M(\nu)=2\big(z_0^2 C_0(\nu)+z_1^2 C_1(\nu)\big).
```
Since $`2(z_0^2+z_1^2)=1+d^2`$, minimizing gives
```math
       \frac{C^*_{\rm path}}{1+d^2}
           \ \le\ C^*_{\rm cyc}\ \le\space
                    \frac{2C^*_{\rm path}}{(1-d)^2}.
```
The factors stay bounded for fixed $p$. Applying the path theorem gives both thresholds. Its constructive sampler uses $`k'=\max(k,\lceil2pn\rceil)`$ unread signs and gives $H$ a half-mass at zero plus a half-weight uniform distribution on $`\{0,\ldots,n-k'\}`$. Use the parity-constrained unread differences above. The path's whole-cube upper bound and the displayed comparison control every rare cycle layer. [Path theorem and endpoint estimates](thermal-query-threshold-on-a-signed-equality-path.md)

## Exact sampling with one sign always unread

Exactness for every signing requires the unrestricted count law $`q_j^*=P_j/(2z_{j\bmod2})`$. Put $u=1-2p$ and $A(z)=1-p+pz$. Its generating polynomial is
```math
       q^*(z)=\frac{A(z)^n-u^n A(-z)^n}{1-u^{2n}} .
```
Every $k$-unread law has a factor $(1+z)^k$. Here $`q^*(-1)=0`$ and $`(q^*)'(-1)=np(u^{n-1}+u^n)/(1-u^{2n})>0`$. Thus two always-unread signs are impossible, including for adaptive or non-symmetric exact samplers, since symmetrization preserves exactness.

To realize the single fair factor with nonnegative probabilities, write $A=C+D$ and $uA(-z)=C-D$, where $C(z)=(1-p)^2+p^2z$ and $D(z)=p(1-p)(1+z)$. Subtracting the $`n`$th powers keeps precisely the odd powers of $D$. With $`\rho=2p(1-p)`$, $`C(1)=1-\rho`$ and $`D(1)=\rho`$. The coefficients therefore give the following exact sampler. Draw $`L\sim{\rm Bin}(n,\rho)`$ conditioned to be odd. Choose a uniform $L$-subset of edges and leave those signs unread. On the remaining edges query the signs and reverse each independently with probability $`p^2/(1-\rho)`$. Fill the unread differences uniformly subject to the required even total, then draw a fair root. For either fixed input parity the resulting count law is the required restriction $`2q_j^*`$, and the exchangeable error positions give the entire target law. Since $`L\ge1`$, this uses at most $n-1$ reads. At fixed rational $p$ all draws admit exact rational sampling in expected polynomial time. The mean number of unread signs is
```math
       n\rho\,\frac{1+(1-2\rho)^{n-1}}{1-(1-2\rho)^n}.
```

The checker enumerates 8,184 adaptive input traces, 1,264 proposal atoms under a fixed read cap and 720 atoms of the exact sampler, together with 54 simple roots and positive polynomial quotients. At $p=1/4$ on 512 edges, the specified constructive law gives moment $1.94982462$ to eight decimal places in both parities with 256 unread signs. With 384 unread, both moments are about $`2.49\cdot10^{19}`$. These results concern the active signed cycle. [Exact checker](../experiments/signed_cycle_thermal_query_parity.py)

    python3 -B experiments/signed_cycle_thermal_query_parity.py
