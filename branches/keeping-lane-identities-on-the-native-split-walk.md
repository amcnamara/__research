# Keeping both core identities on the native split-expander walk

On the original four-lane paired expander, consider a lower Markov comparison that records at each occurrence position how many of the two old core bits are one. Even the largest such comparison valid below every microscopic coloring loses all activity in $`O(\log k)`$ expected native clock time from every start. Revealing all lane identities on $r$ fixed sites lets a universally valid comparison retain activity on at most $3r$ sites after two reset windows. The honest native walk has two specific ways of sustaining activity that these comparisons lose. A trajectory staying dense must use them on a linear number of distinct sites in each sufficiently long window. [Printed walk and actual initialization](active-core-sets-in-the-resplit-paired-expander.md) · [Matched reset certificates](clearing-and-reseeding-matched-sites-in-the-native-split-walk.md)

## The extremal lower rates

Use the planted coordinates and time scale of one attempted update per effective row per unit time. The three literal marks have rates $1/3$, including the genuine pad hold at a failed consistency row. A site has core fibers of equal length $d=7$ on $P$, $d=6$ on $Q$. Write $`n_j=x^0_j+x^1_j`$ at each position. A count of one leaves a choice between the two old core identities. A count of two will be called a double. Every upper or lower comparison below concerns these *individual counts*, with their coordinatewise order.

The sharp lower bound on the upward rate and upper bound on the downward rate, both multiplied by three, have neutral contributions
```math
             (n_{j-1}-n_j)_+,\qquad \min(n_j,\,2-n_{j+1}).
```
Indeed the true labelled numerators count the live lanes at the predecessor missing at $j$, and the live lanes at $j$ missing at its successor. For the work contributions use the following table.

| Occurrence role at $j$ | Additional lower birth numerator | Additional upper death numerator |
| --- | ---: | ---: |
| Positive inlet receiving one named donor lane from outlet count $h$ | $`2{\bf1}_{n_j=0,\ h=2}`$ | $0$ |
| Outlet with $u$ empty pairs among its two addressed inlets | $0$ | $`\min(n_j,u)`$ |
| The pin position at a $P$ site | $0$ | $`n_j`$ |

In the first row the work clause with a live tail and an empty inlet chooses either head. If the donor count is one, its live lane can belong to the other work row. For the second row, align as many live tail lanes as possible with empty receivers. Both guards of a core pin can be zero in the last row. The neutral extremum can be attained at the same time as the relevant work extremum because the other positions of the same fiber are distinct and the arc crosses sites. These extrema hold with the *entire* array of counts supplied and the guards hidden. On a singly occupied donor and two empty inlet pairs the aggregate birth numerator is always two. The two actual rate vectors are $(2,0)$ and $(0,2)$. A lower rate valid at each coordinate for both colorings loses both births.

Define $`Y^*`$ to be the continuous-time single-coordinate chain with the displayed rates. Its birth rate at a fixed coordinate value increases with the other counts, and its death rate decreases. At a tie between $`Y^*`$ and an honest array above it, the true birth rate dominates and the true death rate is smaller. Coupling the common part of the rates at ties therefore preserves order. When an honest count jumps, choose its microscopic lane according to the original marked rates. This supplies the correct native marginal, including its local guard transitions and registered holds.

For maximality, start any proposed time-homogeneous lower Markov chain at exactly the visible array of a supplied microscopic word. A coupling valid from every such word bounds its birth rate by the actual birth rate and its death rate below by the actual death rate, by comparing the two one-coordinate tail events at an infinitesimal time. Taking respectively the minimum and maximum over colorings forces the displayed inequalities. The same tie coupling bounds this chain above by $`Y^*`$. The conclusion also covers time-dependent lower rules satisfying these rate bounds conditional on their own histories. Comparisons using the conditional distribution of hidden lanes along one particular history have a different hypothesis.

## Extinction of the lower comparison

Once every count at a site in $`Y^*`$ is at most one, none can increase to two. A neutral birth into a singleton would require a predecessor with count two, and an inlet work birth must start from zero. Once every count in the entire graph is at most one, no work birth occurs anywhere. From that point an empty site stays empty.

Match each $Q$ site to its receiver in the third printed lane. In each aligned two-unit block the honest process has independent certificates across matched cells with probability at least $`p_*=2^{-307}`$, uniformly in the initial word. A certificate clears both sites' cores inside the block. This uses real pin, guard, dummy and incoming clocks and permits arbitrary outside traffic. Whenever it occurs, every lower count on both sites must also be zero at the clearing time. In the first $m$ blocks, a reset in every cell permanently removes all doubles from $`Y^*`$. Another $m$ blocks with a reset in every cell then remove all its remaining ones. Hence
```math
             \Pr\{\tau_{\rm empty}(Y^*)>4m\}\le2k(1-p_*)^m .
```
In particular the mean is $`O(p_*^{-1}\log k)`$ and the same order of time suffices at any prescribed polynomial confidence. Uniformization at total rate $64k$ bounds the number of actual registered steps by that time. The theorem applies in a coupling from the true passive initializer. It does not depend on a product approximation to the initial law. [Proof of the honest uniform reset](clearing-and-reseeding-matched-sites-in-the-native-split-walk.md)

One can grant more information. On a designated set $B$ let the comparison use arbitrary labelled core information. Permit observation of the guard and dummy bits everywhere. Outside $B$ require its lower birth intensities to be valid uniformly over the current unlabelled core assignments, and require a joint coupling below the honest counts. Only two resulting restrictions are needed. An unlabelled site with no double cannot produce its first new double. An empty unlabelled site cannot receive a work birth from a singly occupied **unlabelled** donor outlet. The first follows by aligning the two singleton lanes at the local neutral edge, the second by placing the only live donor in the unused lane. Both constructions allow the same complete guard and dummy word. After the first reset window, possible double donors are confined to $B$. After the second, all activity is confined to $`B\cup N^+(B)`$, of size at most $`3|B|`$, permanently for fixed $B$. The same $`2k(1-p_*)^m`$ error bound applies. This argument requires the two uniform restrictions outside the revealed sites even if a policy uses other recorded history.

For a fixed $`0<\eta<1`$, choose $m$ with $`(1-p_*)^m\le\eta/2`$. Except with probability $`e^{-\Omega_\eta(k)}`$, at most $`\eta k`$ matched cells miss their certificate in any one $m$-block window. A union bound covers all aligned windows through a polynomial horizon. A policy may select its observation time and its revealed sites adaptively. Charge to $B$ the union of all sites revealed in the preceding two windows and the last partial two-unit block. After the first window, exceptional possible double donors add at most $`2\eta k`$ sites. After the second, missed clearings add at most $`2\eta k`$ more. Thus its current active count is at most $`3|B|+8\eta k`$. This prices the number of *distinct* sites whose orientations are used in a fixed duration.

## Events required on the honest trajectory

Let $`J_\sigma`$ count distinct sites on shore $`\sigma`$ that acquire their first current double after having no doubles, during the two windows including the final partial block. Such a birth necessarily uses the neutral add-right mark on consecutive singleton positions with opposite live lanes. Let $`I_\sigma`$ count distinct sites of that shore that are reactivated from complete core emptiness by a singly occupied donor outlet during the second window or its final partial block. For arbitrary true trajectories, if at most $`e_1,e_2`$ matched cells miss a clearing in the respective windows, the active counts satisfy
```math
       R_P\le e_2+2(e_1+J_Q)+I_P,\qquad
       R_Q\le e_2+2(e_1+J_P)+I_Q .
```
After the first window every possible double donor on a given shore is either among its missed cells or among its sites counted by $J$. A site cleared in the second window and active at observation must have received an external head flip after that clearing. Either the sending outlet was single, or it was double at one of those possible donors, each having only two receivers. This proof uses the actual causes of births and retains arbitrary repeated arrivals and guard shielding.

In particular choose $`6\eta<\delta_\beta/2`$, where $`\delta_\beta`$ is the published fixed sparse-density tolerance for native cutoff $`\beta k`$. If $`2(J_P+J_Q)+I_P+I_Q\le\delta_\beta k/2`$ at a window endpoint, the original process is in the sparse set apart from the exponentially small simultaneous exceptions. From that set the native verifier passes within another fixed $`T_\beta`$ with probability $`1-e^{-\Omega_\beta(k)}`$. This applies at the first eligible stopping time and at polynomially many predetermined endpoints. The initial full passive law is allowed. Whether its honest trajectories suppress these lane-dependent events enough to reach the sparse set in polynomial time remains open. [Native sparse passage bound](clearing-and-reseeding-matched-sites-in-the-native-split-walk.md) · [Printed extrema and two-window checks](../experiments/check_paired_core_counts_in_the_split_walk.py)
