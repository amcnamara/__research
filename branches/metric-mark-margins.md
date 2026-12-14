# Rounding an approximate distance representation to a marked NAE word

At the supplied seed write each NAE triple with its minority site $i$ between the two majority sites $j,k$. A Boolean flip violates the triple precisely when $i$ is on the opposite side from both $j,k$. A marked flip separates two named sites $s,t$. The following sufficient criteria give an actual word with deterministic postprocessing even when the distance data have inverse-polynomial errors. [Rebasing and the exact metric construction](marked-geodesic-splits.md)

## A single projection in Hilbert space

Suppose points $`X_v`$ in a real Hilbert space have Euclidean distances $`d_{uv}`$ and $`D=d_{st}>0`$. Their coordinates along the direction from $s$ to $t$, normalized so that those sites have scores zero and one, can be recovered from the squared distances:
```math
             p_i=\frac{d_{si}^2+D^2-d_{ti}^2}{2D^2}.
```
In fact only the two columns through the marked sites are needed for rounding. At a uniformly chosen threshold $`h\in(0,1)`$ take flips $`[p_i>h]`$. For one row the failing thresholds form the interval from $`p_i`$ to its nearest point in $`[\min(p_j,p_k),\max(p_j,p_k)]`$, clipped to $(0,1)$. Its length is zero when $`p_i`$ is between the endpoints. Thus sorting the scores and trying one threshold in each nonempty gap deterministically realizes at most the average number of failed rows.

For this row write $`a=d_{ij}, b=d_{ik}, c=d_{jk}`$ and let $e=a+b-c$ be its **ordinary distance** triangle slack. The length of the failing interval is at most
```math
                   \frac{\sqrt{(a+b+c)e}}{2D}.
```
When $`a+b>0`$, the point $`Y=(bX_j+aX_k)/(a+b)`$ lies on the segment between the tails. The variance identity for the squared norm gives
```math
  \|X_i-Y\|^2=ab\left(1-\frac{c^2}{(a+b)^2}\right)
                  \le ((a+b)^2-c^2)/4.
```
Projection onto the marked direction is $1/D$-Lipschitz. If $a+b=0$ the scores already agree. This proof also covers repeated locations. In particular, if the sum of the displayed interval bounds is less than one, some threshold satisfies every clause and preserves the mark. One can use the actual interval lengths in place of these upper bounds. For a loss budget $B$, a sum strictly below $B$ returns a word below $B$ by the same deterministic scan. Row multiplicities or nonnegative weights may be included throughout.

If the supplied scores have additive error at most $`\eta`$, set the two marked entries to their known exact scores. Each length can increase by at most $`2\eta`$ because the interval endpoints and the projected point each move by at most $`\eta`$. In particular a margin $`\delta`$ below one tolerates $`2m\eta<\delta`$ on $m$ clauses. Squared distances accurate to sufficiently small inverse-polynomial error give these scores when $D$ is inverse-polynomially bounded below and distances are polynomially bounded above. No Hilbert coordinates need be reconstructed. A uniform quantum procedure producing these entry estimates on every marked YES with inverse-polynomial success and margin would put SAT in BQP after repetition and direct word verification. Under the external premise P=BQP this would give P=NP. The proof does not construct those estimates on all YES. Squaring distances *inside the tight-triangle hypothesis* changes collinearity of three Hilbert points to orthogonality of two increments.

## Aggregate error under coherent metric splits

For a finite semimetric $d$ write its canonical split decomposition as $`d=d_0+\sum_C\beta_C c_C`$ with semimetric remainder and positive isolation indices. Here $`c_C`$ is the zero-one distance of a cut. Collapse zero-distance sites for computing the decomposition and lift the resulting splits. Let $W$ be the sum of the weights of splits separating the marks, and let $E$ be the sum over the prescribed NAE triples of their ordinary triangle slacks in $d$. A cut contributes two units of slack exactly on a violated row. Nonnegativity of all remainder slacks therefore yields
```math
        \sum_{C\text{ separating}}\beta_C\,\#\mathrm{violations}(C)
        \ \le E/2 .
```
If $`W>E/2`$, the weight of separating, fully satisfying splits is at least $W-E/2$. All positive coherent splits are computable in polynomial time from a rational distance matrix, so testing each returns a marked word in this regime. For a gap budget $B$, the corresponding condition is $`BW>E/2`$. [Bandelt and Dress](https://doi.org/10.1016/0001-8708%2892%2990061-O)

There is also a finite-precision guarantee for recovering a *particular* good coherent split. The isolation index of a fixed cut changes by at most $`2\xi`$ under entrywise distance error $`\xi`$. This follows directly from its four-point minimum formula, since each difference of two pair sums changes by at most $`4\xi`$ before division by two. A table of estimated distances within $`\epsilon`$ in maximum norm can first be made a semimetric by minimizing that norm of the change by rational linear programming. The repaired table is within $`2\epsilon`$ of the original. Any good split with weight greater than $`4\epsilon`$ persists and can be verified from the original Boolean clauses.

For completeness the mass-margin criterion gives such a split at polynomial weight when $W-E/2$ is inverse polynomial. Orient each positive split by its side avoiding one fixed site. These sides cannot shatter three of the remaining labels, since together with the fixed site that would realize all three two-against-two splits of one quadruple, forbidden by weak compatibility in the split decomposition. The elementary subset bound at VC dimension two gives at most $`1+(n-1)+\binom{n-1}{2}`$ such sides on $n$ labels. It follows by induction on ground-set size: excluding a last label preserves dimension, and the family of projections realized both with and without it has dimension at most one. Applying the same count one dimension lower gives the binomial recurrence. Some fully valid separating split therefore has weight at least $`(W-E/2)/(1+(n-1)+\binom{n-1}{2})`$. A checked inverse-polynomial margin suffices with inverse-polynomial entry accuracy. The ordinary subtractable splits in a Hamming cube can all have zero coherent weight; this test has an additional geometric hypothesis. [Cube and bipartite recovery](marked-geodesic-splits.md#two-controls-on-the-meaning-of-a-split)

The control used exact rational arithmetic on 2,205 projected triangle tests and 1,984 perturbation–split pairs. All 320 initially positive isolation indices in the perturbation comparisons survived. [Reproducer](../experiments/metric_mark_margins.py)
