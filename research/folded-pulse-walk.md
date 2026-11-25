# Can a local walk prepare a witness?

The folded potential admits two different statements about finding a solution. At a suitable gain, a position sampled in equilibrium gives a peak with probability at least one half. Starting the sampler requires a clock. On the same files, a fair nearest-neighbor walk released at the middle of the grid needs order $16^n$ moves to see its first peak with constant probability, where $n$ is the number of packed variables. The bound even applies to a tautology with all $2^n$ assignments satisfying. [Equilibrium probabilities](../PhysicalPnp/FoldedPulseWaiting.lean) · [First-passage lower bound](../PhysicalPnp/FoldedPulseFirstPassage.lean) · [Upper bound on every positive file](../PhysicalPnp/FoldedPulseWalkSearch.lean)

## Choosing a gain without knowing the number of solutions

Use $J=4^n$ aligned sites and join the two ends in a ring for this walk. At an unmarked site take one fair step left or right. At a marked site attempt that step with probability $2^{-j}$ and otherwise wait. A single integer pulse evaluation tells the walker which rule to use. The stationary weight is 1 at an unmarked site and $2^j$ at a marked one because the weighted flow between neighbors is equal in both directions. There are exactly $M$ marked sites for a file with $M$ models. Their combined stationary probability is
$$
\frac{2^j M}{J-M+2^j M}.
$$
Trying $j=0,\ldots,2n$ covers a setting with $J\le2^jM<2J$ for every $M>0$. At that setting at least half the mass is on peaks and the mean weight is less than three. No setting on a negative file has any peak mass. [Gain and raw decision](../PhysicalPnp/FoldedPulseWaiting.lean) · [Integer grid correspondence](../PhysicalPnp/FoldedPulseSturmSkip.lean)

## What does one local tick buy?

Extra waiting happens only after the first hit. To study discovery, cut the ring at any marked site. The time until an ordinary fair walk reaches either end of the cut bounds the time to discovery from above. On an interval of $d$ steps, the function $i(d-i)$ drops by one per move in conditional expectation at every interior point and is zero at the ends. Summing this identity gives the truncated mean and a finite bound on the remaining error. For any starting point, the chance of still missing every peak after $t>0$ moves is at most $J^2/(4t)$. In particular, $J^2$ moves give success probability at least three quarters on every positive file. [Interval identity](../PhysicalPnp/IntervalWalkClock.lean) · [Cutting the ring at a mark](../PhysicalPnp/FoldedPulseWalkSearch.lean) · [Levin and Peres, gambler’s ruin](https://pages.uoregon.edu/dlevin/MARKOV/)

For the converse, the two middle quarters of the entire grid are dark for every formula with $n\ge1$. From the central site the walker must first leave an interval with radius $J/4$. Its probability of discovering any peak through tick $t$ is at most $16t/J^2$. For three variables this gives at most one quarter through 64 moves, even on a tautology. Shrinking the grid spacing while keeping diffusion time fixed would require more moves per unit of physical time. The bound concerns this local stochastic protocol and its specified release point. The raw clauses remain accessible to other algorithms. [Dark interval and clock](../PhysicalPnp/FoldedPulseFirstPassage.lean)

## Can a compact computation skip those moves?

Set the observation time to $J^2=16^n$. Encoding this integer takes exactly $4n+1$ bits. The probability of having visited a peak by that time is zero on every negative file and at least three quarters on every positive one. An absolute error of one quarter still leaves a decision threshold at three eighths. Lean identifies the language defined by that threshold with raw binary SAT. A polynomial-time ordinary algorithm for just the threshold would establish P = NP. The missing operation is to compute its answer from the succinct clauses and horizon without simulating all the local moves. [Threshold and ordinary-machine equivalence](../PhysicalPnp/FoldedPulseWalkDecision.lean)

Run `lake env lean --run scripts/CheckPulseWalk.lean` to reproduce the finite controls. They use arbitrary-precision integer path counts through 4,096 ticks on 34 raw files. The first five ticks are compared with the separately defined recursive rational probability. [Regression](../scripts/CheckPulseWalk.lean)
