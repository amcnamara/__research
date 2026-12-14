# Native wall weights after summing the private defects

On the fully frustrated three-lap inputs with private preference $(0,1)$ at every link, write $W(b)$ for the native mass of a feasible geometric word after summing *all* private spins, helpers, free core spins and pads. Write $L=3n$, take the alternating feasible word $`b_0`$, and let $w$ count adjacent equal bits of $b$, including the seam. For $`0\lt t\le1`$ and $c=2/(1+t)$,

```math
 c^{-2w}t^{w/2}\ \le\ \frac{W(b)}{W(b_0)}
 \ \le\ c^{4w}t^{w/2}.
```

The comparison costs a constant per wall, even on arbitrarily long alternating runs. At the original fixed $`t=2^{-256}`$ this gives an exponential full-law obstruction to editing at most $pL/2$ private sites of any polynomial menu of centers, even with fair fallbacks, where $p=t/(4+t)$. The four planted phase words are one such menu. The exact four-word heat bath already crosses the one-site conductance cut. The present bound concerns the additional thermal fluctuations required for a full draw. [Exact wall energy and four-word move](a-wall-barrier-for-the-all-frustrated-triangle-heat-bath.md)

## Cut the same edges in both private sums

Put $`z_i=b_i\oplus(i\bmod 2)`$. Its number of switches is $w$. The literal energy identity leaves a factor $`t^{w/2}`$ and a one-dimensional sum on the private bits $h$. At a wall site both private choices have unary weight one. At every other site the preferred value $`1-b_i`$ has weight one and the other has weight $t$. A neighboring private pair has factor $H(0,0)=1+t$ and $H(0,1)=H(1,0)=H(1,1)=2$. The common orientation and core factors cancel in the ratio.

For $`w>0`$, remove every private edge incident to a wall site, from the sum for $b$ and from that for $`b_0`$. There are at most $2w$ distinct removed edges. Reinstating them changes the ratio by a factor between $`c^{-2w}`$ and $`c^{2w}`$, since each edge factor always lies between $1+t$ and 2. In the two cut sums each isolated wall site contributes ratio $2/(1+t)=c$ exactly.

All other sites form at most $w$ open runs. Their preferred values alternate in both sums. If a run has even length, its partition is the same in both initial orientations by reversing the order and using symmetry of $H$. If it has odd length greater than one, remove one endpoint from each of the two sums. The remaining even-run partitions agree. Given the adjoining spin, the sum over the removed endpoint is between $(1+t)^2$ and $2(1+t)$ whichever value it prefers. Thus each odd-run ratio is in $`[1/c,c]`$, also true at length one. Combining the runs with the exact factor $c^w$ and the removed edges gives the display. The $w=0$ case follows directly since the alternate preference words are cyclic shifts. Adjacent wall sites are included by deleting the edge between them only once.

## A signed phase list with too few private defects

For any complete $b$ and private exterior, flipping a single private bit changes the unary exponent by at most one and affects at most two $H$ factors. The conditional chance of either value is therefore at least $`t/(c^2+t)\ge p`$. The same lower bound holds after summing $b$ or leaving only a prefix pinned. Consequently the distance of the true private word from any prescribed center stochastically dominates a binomial random variable with $L$ trials and success probability $p$. The union of radius-$`pL/2`$ balls about $R$ prescribed centers has stationary mass at most $`R\exp(-pL/8)`$. The centers may depend on the entire printed instance.

The equilibrium private word also has few adjacent equal bits. Indeed, at most $`2\binom{L}{s}`$ geometric words have $s$ walls. The mass ratio and $`Z\ge W(b_0)`$ show that at $`t=2^{-256}`$ the probability of $`w\ge L/32`$ is exponentially small in $L$. For $`s\ge L/32`$, $`\binom{L}{s}\le(32e)^s`$ and $`c^4\sqrt t\le 2^{-124}`$. Conditional on $b$, at any nonwall site the probability of choosing the nonpreferred value is at most $`c^2t\le4t`$, uniformly over the other private sites. The probability of $`k\ge L/32`$ such errors is at most $`2^L(4t)^{L/32}`$. There are at most $w+k$ discrepancies between $z$ and $`(1-h_i)\oplus(i\bmod2)`$. Each changes at most two switches. The number of equal private pairs thus does not exceed $3w+2k$, and with probability $`1-\exp[-\Omega(L)]`$ it is at most $L/4$.

Use the event that the private word is outside the $R$ balls and has at most $L/4$ equal adjacent pairs. Its target probability tends to one for polynomial $R$ at this fixed temperature. A center with at most $pL/2$ edits cannot reach it. A uniformly fair private word with the same edit allowance must start with at most $`L/4+pL\lt L/3`$ equal pairs. In a fair circular word of even length the equality indicators are uniform subject to one even parity, so this probability is at most $`2\exp(-L/18)`$. Reporting any of $T$ such attempts, with arbitrary adaptive choices of the edited coordinates and arbitrary native completion, gives for all sufficiently large $n$

```math
 C_{\rm native}\ \ge\ \frac{\pi(E)^2}{Q(E)}
 \ \ge\ \frac{\exp(L/18)}{8T}.
```

Only the fair fallbacks need fair marginals before editing. The centers are an input-dependent fixed list and the attempts may be dependent. The allowed edit fraction $p/2$ is very small at the registered temperature. An algorithm generating an extensive collection of correlated defects around a phase remains outside this obstruction.

## Reproduction

With NetworkX available, run the checker from the repository root.

~~~sh
python3 -B experiments/cold_wall_weight_comparison.py
~~~

It checks even and odd open runs at four rational activities, including 224 cyclic cases with adjacent walls. On the 204-row input, it evaluates all 256 feasible geometric masses from the native clauses and compares their sum with the independent sum over 4,096 private words. All 49,152 directed single-bit conditional inequalities passed. [Exact rational checks](../experiments/cold_wall_weight_comparison.py)
