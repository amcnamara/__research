# Deterministic relative counts from backward heat-bath histories

Let a positive rational weight $W$ on $n$ binary sites be exactly evaluable in polynomial bit time. Suppose each full one-site conditional is given, or can be computed in polynomial bit time, as a rational table on at most $D$ other sites, where $D$ is fixed. Use a uniform threshold for the conditional at each update. If the resulting Boolean function reads fewer than one site in expectation, uniformly bounded away from one at every site, then the partition sum has a deterministic fully polynomial relative approximation scheme. The same guarantee holds after fixing any subset of these sites. The accuracy is relative even when a fixed word has exponentially small probability.

## Which updates count as reads?

At site $i$, write $`p_i(x)`$ for the exact one-probability given its neighbors. Sort all the values of $`p_i`$ together with zero and one. In each open interval between successive thresholds the output $`1\{U\lt p_i(x)\}`$ is a single Boolean function for all neighbor configurations. Its read set consists of the coordinates on which it actually depends. A coordinate belongs to the set if flipping that coordinate alone changes the output on at least one input. The probability of the function is the total length of its intervals. All these data can be computed exactly with at most $2^D+1$ intervals per site. Zero-length intervals have zero mass. Fixing other sites only restricts these functions and therefore can only delete reads.

Schedule sites cyclically at integer times, with site $i$ written when the time has residue $i$ modulo $n$. To determine a requested bit at the end of a scan, begin with its most recent write. A read of site $j$ at time $s$ refers to its most recent write **strictly before** $s$. Explore a queue of distinct writes. Choose a new threshold function only when visiting a previously unexamined write. Reuse it wherever that same site and time is requested. Terminated histories can be evaluated in increasing order of time. This convention is necessary even for one requested bit. Two of its ancestors can depend on the same earlier choice.

## A tail bound for deterministic enumeration

Let $M$ be the number of distinct writes inspected for one requested bit. Suppose the expected read-set size at every site is at most $`\rho<1`$. With $`D>0`$,

```math
 \Pr(M>L)\le \exp\!\left[-2L(1-\rho)^2/D^2\right].
```

At each inspection the as-yet-unseen function is independent of the history that selected its time. If its read count is $`X_j`$, the number of newly queued writes is at most $`X_j`$. Set $`X_j=0`$ after extinction. Starting with one pending write, survival after $L$ inspections requires $`\sum_{j\le L}X_j\ge L`$. Conditional on the past, $`0\le X_j\le D`$ and $`\mathbb E X_j\le\rho`$, so the bounded-increment Hoeffding estimate gives the display. When $D=0$ the first write suffices. Each individual heat bath preserves the pinned Gibbs law. Starting the chain in that law at an earlier scan and using the same intervening functions therefore gives the required stationary marginal. A finite explored history determines the bit independently of the initial state, and the tail tends to zero as the starting scan recedes.

Now enumerate all function choices through $L$ distinct inspections. Charge a terminated branch to its computed output. Write $`l_0,l_1`$ for the two sums of exact branch probabilities, and $`u=1-l_0-l_1`$. Each true marginal belongs to $`[l_b,l_b+u]`$. The computation may stop when the observed unresolved mass reaches the requested tolerance. The displayed tail guarantees this at $`L=O(\log(1/u_{\rm target}))`$ for fixed $`D,1-\rho`$. There are at most $(2^D+1)^L$ branches. A common denominator of all interval masses has bit length polynomial in the input size, since it can be taken to be the product of all threshold denominators. Every branch of depth at most $L$ has a probability whose denominator divides its $`L`$th power. Rational addition therefore preserves polynomial bit complexity. Site-time indices require only $`O(\log(n(L+1)))`$ bits.

## Sites with more than one expected read

Write $`A_{ij}`$ for the probability that the threshold at $i$ reads $j$. Suppose there are rational site weights $`1\le v_i\le B`$ and a constant $`c>0`$ such that $`v_i-(Av)_i\ge c`$ at every site. Inspect the same queue, counting the sum of the weights of its distinct pending writes. Conditional on inspecting site $i$, the change is at most the total weight of the reads minus $`v_i`$. This upper bound has mean at most $-c$ and lies in an interval of length $DB$. With $a=4c/(DB)^2$, its exponential moment at $a$ is at most $`\exp[-2c^2/(DB)^2]`$. Kill paths when the queue empties. Iterating the exponential moment bound over surviving paths gives

```math
\Pr(M>L)\le \exp\!\left[a(B-1)-2c^2L/(DB)^2\right].
```

The initial queue weighs at most $B$ and a surviving queue weighs at least one. Thus a constant $B,D,1/c$ gives the same deterministic polynomial complexity. If $`\max_i(A^2\mathbf1)_i\le1-\delta`$, take $`v=\mathbf1+A\mathbf1`$ and rescale to minimum one. Before rescaling, $`v-Av=\mathbf1-A^2\mathbf1`$. This tests a system with high-read sites adjacent to low-read sites using only the supplied conditional tables. Pins reduce $A$ entrywise, preserving either certificate with the original weights.

## Turning additive pin estimates into a relative partition interval

For $`0<\varepsilon\le1`$, take the per-step unresolved mass to be at most $`\eta=\varepsilon/(8n)`$. Choose a free bit and fix it to the value with the larger lower endpoint $`l_b`$. Repeat under the resulting pins. Each selected probability is between $`l_b`$ and $`l_b+u`$, with $`l_b\ge(1-u)/2\ge1/4`$. For the completed word $h$, obtain

```math
 \frac{W(h)}{\prod(l_b+u)}
 \ \le\ Z_{\rm initial\ pins}\ \le\space
 \frac{W(h)}{\prod l_b}.
```

The product is over the chosen branches with their own endpoints and unresolved masses. The ratio of the bounds is at most $`\exp(4n\eta)\le1+\varepsilon`$. The assumption on $W$ includes its absolute scalar. Exact conditional tables alone identify a law only up to that scalar. Dividing a supplied exact word weight by the partition interval also gives a relative normalized atom score. The method needs conditional tables compatible with $W$ for the counting conclusion.

## Native Euler clause orders

The private-state representation on interleaved triangles sums the original cold weight $`t^{\rm loss}`$ over all remaining old bits, with $`t=2^{-256}`$. Its two-by-two base matrices have cross odds between $1/2$ and 2. Each triangle permits the zero difference pattern and three two-edge patterns. After dividing out the zero pattern its correction is between 1 and $1+3t$. It involves at most six consecutive-endpoint variables from the three named packets, which need not themselves occur together in cyclic order. A private state lies in at most two such factors. Those factors include both of its immediate cyclic neighbors, giving at most ten other states to read. The scalar restores the planar component orientations, free original spins and scales extracted from the native tables. [Literal native construction](../experiments/budgeted_cuts_on_euler_clause_orders.py)

With the immediate neighboring states fixed, all remaining correction factors change the base log odds by at most $`2\log(1+3t)`$. The logistic function has derivative at most $1/4$, so the true one-probability differs from its base value by at most $3t/2$. The four base values lie in an interval of length at most $1/3$. Indeed the log-odds range is at most $`2\log 2`$, and two logistic values at log-odds distance $s$ differ by at most $`\tanh(s/4)`$. Outside the four bands of radius $3t/2$, only the two immediate neighbors can matter, and a nonconstant function there requires a threshold within the base range. The bands have total length at most $12t$. The expected read count is at most $`2/3+120t<3/4`$, uniformly over signs, cyclic packet order and further private-state pins.

This proves deterministic relative counting for the full original cold partition on the certified triangle inputs of both promises, including orders with growing direct boundary width. All factors are taken in the printed order. A shorter certificate works on the free law and after pinning private states. Project the outgoing base matrix at each pinned site to its prescribed row. If there are $b$ triangles, the exact two-state base trace including its scalar brackets the true partition between $`Z_{\rm base}`$ and $`Z_{\rm base}(1+3t)^b`$. At $m=45b$ printed clauses this already meets the decision allowance of $6m$ bits for every size. The history calculation gives arbitrary relative precision when the trace interval is too wide. The structural condition on the private factors has not been obtained for general gap formulas.

Deterministic counting from coupling independence is established for bounded-degree spin systems. Here the certificate and the executable work directly with rational threshold tables compiled from the printed native packets. [Chen, Feng, Guo, Zhang and Zou, *Deterministic counting from coupling independence*](https://arxiv.org/abs/2410.23225)

## Reproduction

Run the two commands from the repository root with NetworkX available to the native adapter.

~~~sh
python3 -B experiments/check_counting_subcritical_binary_updates.py
python3 -B experiments/counting_native_euler_private_states.py
~~~

The generic check includes a reconverging history with probability $1/24$, 227 exact heat-bath entries, 89 stationary enclosures and six partition intervals. The native comparison sums the printed clauses over their private fillings. It checks 128 uncut private-state masses, 128 after whole-packet deletions, 384 conditional entries, 14 pinned prefixes, two independent full sums and six counts using the history algorithm. On the two 540-row Euler inputs the trace bounds have ratio at most $`1+2^{-128}`$. The YES lower endpoint is at least one and the NO upper endpoint is below $`2^{-12m}`$. [Generic implementation](../experiments/counting_subcritical_binary_updates.py) · [Clause-level checks and Euler counter](../experiments/counting_native_euler_private_states.py) · [Native private-state sampler](../experiments/thermal_triangle_states_on_euler_orders.py)
