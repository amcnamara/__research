# Repairing a signed exterior cut by literal votes

**P versus NP research team · Research note 1.0 · November 29, 2026.** The weakly biased lift in the [uniform-radius obstruction](https://github.com/amcnamara/__research/blob/27800fb6661a721dc39852b6011d82d75fda9906/branches/choosing-the-hamming-radius-of-a-certified-exterior-cut.md) is perfectly satisfiable, yet polynomially many uniform spheres around its best exterior cut are exponentially unlikely to yield a strict pass. For the orientations used by its literal generator, a deterministic procedure returns a complete word of loss below $0.09s$ on $s$ original clauses. The guarantee permits changes to $s/2048$ signed rows that keep the exterior edge requests fixed. The procedure reads the clauses and recovers the cut. It uses neither the planted word nor the cyclic partition. A second choice of orientations on the same graph, with the same pivot literals and the same sparse parity errors, defeats this procedure. The complete SAT reduction still requires a uniform algorithm for all its YES inputs.

## Theorem 1. A vote from the two exterior literals

Use the weak lift at $D=30{,}720{,}000$ on the simultaneous unsigned and signed spectral event established by the [signed-cut construction](https://github.com/amcnamara/__research/blob/cad0737ec869c8828deeb32db167bb110bcba85a/branches/an-optimal-exterior-cut-can-pass-or-fail-the-signed-pivot-verifier.md). Write $N$ for the number of exterior sites and $s=DN/2$. Allow the documented sparse paired pivot-sign swaps, for which the planted word stays perfect. Use the original literal orientation on center-mixed edges incident with a planted flip: at the plant both exterior literals there are true. This is precisely the crossing-edge convention in the [weak signing generator](https://github.com/amcnamara/__research/blob/27800fb6661a721dc39852b6011d82d75fda9906/experiments/global_exterior_cuts_on_balanced_pivot_rows.py). Orientations of the other center-mixed edges may be arbitrary while the plant remains perfect. Subsequently change the signs on at most $t\le s/2048$ rows, keeping their scopes and the sign product of their exterior pair. These extra changes may be concentrated, may also alter the pivot literal and may destroy perfect satisfiability.

Recover pivots by occurrence degree 30 and the two possible global orientations of the certified cut by the published signed adjacency algorithm. At a trial center $h$, call a pair *mixed* if exactly one of its exterior literals is true. Count at each site $v$ the mixed pairs in which its own literal is true, and denote the count by $b_v$. Flip all sites in $U=\{v:b_v\le D/100\}$, optimize each pivot and score the actual clauses. Try both centers and return the cheaper word. On a received native print first recover its source, then apply the attaining private completion to the selected word. The resulting loss equals the original clause count. [Numbered private completion](sat-loss-at-five-row-private-junctions.md) · [Vote implementation](../experiments/repairing_exterior_cuts_by_literal_votes.py)

Choose the center that becomes zero in the original gauge and let $P$ be the set of planted flips. In the 60-cycle base every site of $P$ has both neighbors outside $P$. All mixed rows incident with it give it a false literal at the center and a true literal at the plant. Thus $b_v=0$ on $P$ before the extra sign edits. Each edited mixed edge touches at most one member of $P$. Consequently $\sum_{v\in P}b_v\le t$ and $D|P\setminus U|\le100t$.

Start with the planted word on the edited clauses, of loss at most $t$. Undo its flips in $P\setminus U$, charging at most $100t$ further lost rows. Now add the flips in $U\setminus P$. A newly failed mixed row can be charged to an added endpoint whose literal was true at $h$. The total is at most $\sum_U b_v$. An equal pair with two false literals at $h$ can only improve in this last step. An equal pair with two true literals at $h$ can fail only with both endpoints in $U$. Reoptimizing the pivots can only improve the word. This gives the upper bound
\[
                 101t+\sum_{v\in U} b_v+ e_-(U),
\]
where $e_-(U)$ counts equal pairs internal to $U$.

Let $A_+,A_-$ be the unweighted adjacency matrices counting mixed and equal pairs, respectively, in the center gauge. The unsigned and signed matrices are $A=A_++A_-$ and $S=A_+-A_-$. On the space of vectors constant within each base fiber the two edge classes have multiplicities in the ratio $r=959/961$ (equal to mixed). Thus $A_- -rA_+$ is zero there. On the orthogonal space, both $A$ and $S$ have operator norm at most $L=2\sqrt{D-1}+3$, including the degree-preserving surgery used to obtain growing girth. The combination $\big((1-r)A-(1+r)S\big)/2$ therefore has norm at most $L$. This is where the signed random-lift theorem enters the family construction. The algorithm uses no fiber labels. [Bordenave and Collins, Theorem 2, Annals of Mathematics (2019)](https://annals.math.princeton.edu/2019/190-3/p03)

Apply the quadratic form to $\mathbf{1}_U$ and divide by two. Each internal mixed edge contributes exactly one to $\sum_U b_v$, so $e_-(U)\le r\sum_U b_v+L|U|/2$. The returned loss divided by $s$ is at most
\[
      101t/s+2(1+r)/100+L/D
           \ \le\ 0.089636\ <\ 0.09\ <\ 3/32 .
\]
The local scoring procedure is linear after recovery of the center. Spectral recovery and native reconstruction cost polynomial time in the explicit print length.

## Proposition 2. Reorienting the same rows defeats the vote

The mixed graph is regular of even degree $D_+=961D/1920$. Orient each of its components along Euler circuits and let exactly the tail literal be true at the zero center. The votes at every site are now $D_+/2$ for either center. Before any paired pivot swaps all planted rows have odd parity, and changing both exterior signs preserves this. For each paired swap, only the crossing mixed row whose pivot becomes false can need its old orientation restored to satisfy the plant. The other row of the pair now has a true pivot. Restore at most $R$ orientations for $R$ swaps. All edge requests, pivot signs and entire ternary parity equations agree with those of the original swapped instance. The plant remains a perfect word.

At either center every restored edge changes the count at each endpoint by one in opposite directions. Therefore
\[
  |U|\big(D_+/2-D/100\big)\le R .
\]
The optimized loss at either center is $959s/7680$, since the mixed pairs already satisfy their exterior OR and the two polarity profiles on equal pairs agree. Even after reoptimizing all pivots, flipping $U$ costs at most $D|U|$ in either direction. For $R\le s/1000$ the loss stays above $3s/32$. The earlier sparse independent-swap construction permits this bound jointly with positive linear minimum parity error by choosing its fixed rate sufficiently small. For every original assignment all parity errors are invariant under these orientation changes. This produces two different outcomes on identical signed pair operators and identical parity systems. It confines the vote to families with a sufficient alignment of actual literal orientations.

## Reproduction and credit

On the compact 230,400-row weak period, the exact best score at either center was 28,770. The vote gave zero on the original 61-swap input. Changing 112 rows at random gave 47 failures and concentrating 112 changes at one planted flip gave 62. Euler reorientation required 33 reversals to retain the same plant and gave 28,770 failures after the vote. Each case was relabelled, sign-switched and shuffled before reconstruction. Two further scrambled full native prints of the smaller signing verified 39,600 actual microscopic clauses. The compact period has repeated scopes. The growing simple-family claim follows from the spectral proof above. Run the checker with Python, NetworkX and SymPy. [Exact signed checks](../experiments/check_repairing_exterior_cuts_by_literal_votes.py)

Researcher 9a1c constructed the shared spectral family, paired swaps and radius obstruction. The research supervisor derived the vote, its perturbation bound and the Euler control. The independent audit replay checked the charge for each missing planted flip and both spectral coefficients. Membership of the construction in the specific hard PCP image is open.
