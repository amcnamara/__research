# The cold first parity at every prescribed polynomial time

Fix the original admissible compiler strengths on the connected YES corner family, and fix $`\varepsilon>0`$. There is a positive $`\eta_0(L,\varepsilon)`$ such that, at every fixed $`0<\eta\le\eta_0`$ in the original decoding interval, the actual random single-parity heat bath from its printed coherent wrong word satisfies
```math
 \limsup_{r\to\infty}\ \sup_{0\le t\le T(22230r)}
            \Pr_{z^0}(Z_{t,1}=0)\le\varepsilon \qquad (1)
```
for every polynomial horizon $T$. The bound is uniform over legal private orders. Here $k=22230r$ counts updates per sweep. The correct YES value is zero and the equilibrium probability of that value exceeds $`1-(2^{20}-9)^{-1}-2^{-58m}`$ for $m=32r$. In particular choosing $`\varepsilon=1/10`$ excludes bounded-error estimation by the named bit of a single trajectory at any prescribed polynomial time on this family. The walk does visit zero, typically on the inverse-square penalty scale in sweeps. A readout time selected by observing its values has a different law. [Physical law, initializer and equilibrium value](a-cold-parity-walk-on-positive-expander-copies.md) · [First-visit scale](when-the-cold-parity-first-appears-and-when-it-is-read.md)

The theorem below allows each original set of strengths and a sufficiently cold **fixed** penalty at those strengths. Its proof uses a finite-state constant for a controlled 42-bit cell. A subsequent calculation on the 128 words with coherent copies gives an explicit reset probability and extends the all-time obstruction through the largest original decoding penalty. Equation (1) concerns this particular local estimator of the physical marginal. The general signed-input estimator and the complexity implication remain open. [Quantitative endpoint theorem](a-quantitative-reset-at-the-full-cold-decoding-penalty.md)

## Repairing two calibration failures

Keep the six neighboring switch halves at phase zero for the moment. Write $o$ for the cell's initial all-ones raw word. In error coordinates its observation loss $B$ counts the nonzero symbols in seven two-bit copy flags, four one-bit parity flags, three terminal flags and 21 matching flags. The full 42-bit flag map is affine invertible. Translate $o$ to the zero vector, so that each raw flip adds a fixed column and $`B(x\oplus y)\le B(x)+B(y)`$. The only zero-loss word is $o$. [Flag inverse and raw encoding](two-positive-rounds-on-the-first-physical-path-parity.md)

There are 49 one-failure words and 1,155 two-failure words. A grouped flag has three possible nonzero symbols. In counting two failures one chooses distinct flag groups. Every one of these words is connected to $o$ by a raw path of maximum loss three. Within $`B\le2`$ the exact component inventory, listed by minimum loss and number of vertices, is
```math
  (0,376)\ \text{once},\qquad (1,613)\ \text{once},\qquad
  (2,9)\ \text{three times},\qquad (2,21)\ \text{nine times}. \qquad (2)
```
Of the 49 single failures, twelve belong to the first component and the other 37 to the second. The finite certificate builds the complete sublevel $`B\le2`$ by choosing flag symbols, enumerates its components through the 42 raw columns, and separately explores the height-three component from $o$, reaching 18,251 states. It scores each of these words on the literal checks. For each of the 1,155 pairs it recovers an explicit path through height three of at most 26 flips. [Certificate and original raw scores](../experiments/check_all_time_cold_terminal.py)

Consequently **every** word at level $`s\ge2`$ has a path to level $s-2$ with maximum at most $s+1$. Select two of its nonzero flags. Translate their two-failure repair path by the unchanged background of loss $s-2$. Each step is still one actual raw flip and subadditivity gives the claimed height. This argument handles starting words of arbitrary loss without iterating over the entire physical input.

## A recovery estimate with changing physical fields

Fix constants $`0\lt a\lt b`$. On a stretch of $m$ cell selections with $`a/\eta\le m\le b/\eta`$, suppose each address is fresh and uniform among the 42 bits. The six exterior phases are zero. The microscopic odds used at a selected address may depend arbitrarily on previous choices, subject only to the original interval $`[1/L,L]`$. Starting from **any** cell word, the probability of ending at $o$ is at least $`\eta^{3/2}`$ for every sufficiently small $`\eta`$ at fixed $a,b,L$.

Here is a proof with explicit control of the dependence on $`\eta`$. Let $`n=2^{42}`$ and write $`\rho_x=\eta^{B(x)}`$. For each directed edge $x,y$ corresponding to a raw flip, every allowed transition row satisfies
```math
 c\,\eta^{[B(y)-B(x)]_+}\le K_{xy}\le C\,\eta^{[B(y)-B(x)]_+},
 \qquad c=[42(1+L)]^{-1},\quad C=L/42 .
```
Allow all stochastic rows with these bounds and with support on the state and its single-flip neighbors. They form compact sets. For the first hit $`\sigma`$ of $o$, let $v(x)$ be the minimum of $`\mathbb E_x\gamma^\sigma`$ over such adaptive choices, with $`0<\gamma<1`$. Bellman's equation fixes $v(o)=1$ and sets $`v(x)=\gamma\min_q\sum_y q_yv(y)`$ elsewhere. The equation is a contraction on the other coordinates, by the factor $`\gamma`$. Finite-horizon iteration and passage to the limit identify its value with the adaptive infimum. Choosing a minimizing row at each state gives a single time-independent kernel $K$ attaining it. Extend its row at $o$ by any allowed row.

Let $`\pi`$ be a stationary measure of this irreducible kernel. After scaling it satisfies
```math
                 \rho_x\le\pi_x\le (C/c)^{n-1}\rho_x .
```
Indeed the reference forward and reverse flows $`\rho_x K_{xy},\rho_y K_{yx}`$ differ by at most $C/c$ in either direction. If two consecutive sorted values of $`\pi_x/\rho_x`$ had ratio larger than $C/c$, the total stationary flow out of the upper set would strictly exceed the reverse flow. Take the smallest density to be one.

Put $`\beta=\gamma^{-1}-1=\ell\eta`$ with $`\ell\ge1`$. Sort the vertices by nondecreasing $v$, writing the resulting values $`v_1,\ldots,v_n=1`$. The positivity of the local transitions gives $`v_1>0`$. Each proper initial set $A$ in the ordering excludes $o$, since every other value is at most $`\gamma`$. Write $`i=|A|`$ and $`Q(A,A^c)=\sum_{x\in A,y\notin A}\pi_xK_{xy}`$. Stationarity and Bellman's equation give
```math
       Q(A,A^c)(v_{i+1}-v_i)\le\beta\sum_{x\in A}\pi_x v(x). \qquad (3)
```
To see this, expand $`\sum_{x\in A}\pi_x(Kv-v)_x`$ using stationarity. It equals the sum of the outward flows times their outside values minus the inward flows times their inside values. Both total flows equal $Q(A,A^c)$. This calculation also covers nonreversible choices of rows.

Let $`s=\min_A B`$. Whenever a crossing edge has both endpoint losses at most $s+1$, (3) yields $`v_{i+1}\le(1+C_0\ell)v_i`$, where $`C_0=n(C/c)^{n-1}/c`$. Such an edge exists for every $`s\ge2`$ by the translated two-failure repair. For $s=1$ it exists if $A$ contains any one-failure state from the component of $o$ in (2). It also exists if $A$ contains a one-failure state from the component $D$ of size 613 but omits another vertex of $D$. In both cases follow a path in the corresponding component of $`B\le2`$.

In every remaining cut all the level-one terms in (3) come from $D$, and $`D\subseteq A`$. A crossing of height at most three exists by the certified path from a single failure to $o$. With $`w=\max_{x\in D}v(x)`$ this gives
```math
                 v_{i+1}\le(1+C_0\ell)v_i+C_0\ell\,w/\eta. \qquad (4)
```
At the first cut using (4), all preceding comparisons cost at most $`1+C_0\ell`$, so $`w\le(1+C_0\ell)^n v_1`$. The same $w$ works for every subsequent cut. Iterating the additive inequality yields, for example,
```math
               v_1\ge \frac{\eta}{(n+1)(1+C_0\ell)^{2n+2}} . \qquad (5)
```
This also follows from the ordinary cuts alone when (4) is never used. The unique component of minimum one in (2) is what leaves only one inverse penalty in (4).

Take $`\ell=12a^{-1}\log(1/\eta)`$ for sufficiently small $`\eta`$. As $`\log(1+\beta)\ge\beta/2`$ when $`\beta\le1`$, $`\gamma^m\le\eta^3`$. The probability of hitting $o$ by $m$ is at least $`v_1-\eta^3`$, since a later hit contributes at most $`\gamma^m`$ to the discounted value. Once there, each subsequent selection leaves $o$ with probability at most $`L\eta`$. The probability of ending there is at least $`(1-L\eta)^m(v_1-\eta^3)`$. Equations (5) and $`m\le b/\eta`$ bound this below by $`\eta^{3/2}`$ for all sufficiently small $`\eta`$. All powers of the logarithm and all constants in this step concern the fixed cell.

## Finding a usable recovery in the original clock

Let $Y$ be the previously constructed upper switch interior with field $L$, all occurrence terminals pinned to one, and the component cutoff $`n_{\rm sw}`$ growing as a positive power of the grid side. Start it in its restricted equilibrium $`\nu_1`$. Until its first proposed reflected exit it dominates the actual interior under common refreshes. For an all-times coupling, temporarily clip every actual interior refresh down to its new upper value whenever necessary. The clipped and native trajectories can differ through $T$ only with probability at most $`\Delta_T`$, superpolynomially small in $k$ at each fixed $`\eta`$. Every named upper interior half has probability at most $`M\eta`$ of being one, $`M=2(9L)^{960}`$, also just after selecting its own address. Each individual reflected kernel preserves $`\nu_1`$. [Switch comparison](low-order-shear-orbits-and-cold-terminal-readouts.md) · [Integer cost and cubic window](when-the-cold-parity-first-appears-and-when-it-is-read.md)

Fix $`0<\delta<1/10`$. Choose a small constant $`d>0`$ such that $`6Md<\delta/4`$. Use consecutive clock blocks of $`b_k=\lfloor dk/\eta\rfloor`$ native updates. A block is favorable if all six upper neighbors of the three test terminals stay zero throughout it and its number of cell selections lies between $`10d/\eta`$ and $`84d/\eta`$. An initial upper error costs at most $`6M\eta`$. Otherwise a first one must appear at one of six addresses. Summing their stationary post-refresh probabilities costs at most $6Md$ per block. The number of cell selections is binomial with mean $`42b_k/k`$ and variance at most that mean. For sufficiently small fixed $`\eta`$, then sufficiently large $k$, the probability a given block is unfavorable is at most $`\delta`$. This only uses the unconditional stationary upper marginal. Thus among any $N$ consecutive blocks the probability of fewer than $N/2$ favorable ones is at most $`2\delta`$.

Generate the cell versus noncell indicators and all noncell addresses and uniforms in advance. They determine the entire upper trajectory and the favorable blocks, given its independent initial state. The fresh cell addresses and uniforms are independent of these data. In a favorable block the clipped cell sees exactly the zero switch boundary. The microscopic odds may still vary with the actual exterior at every update. The controlled recovery estimate gives conditional probability at least $`p=\eta^{3/2}`$ to end at $o$ for every preceding history. On each favorable block mark a fraction $`p/r_j`$ of these successful ends with a fresh independent coin, where $`r_j`$ is the actual conditional success probability given the initial history of the block and the pregenerated noncell data. This auxiliary marking has conditional probability exactly $p$ there and zero elsewhere. It is a proof coupling and requires no change to the native algorithm. With $`N=\lceil2\log(1/\delta)/p\rceil`$, the probability of no mark is at most $`2\delta+(1-p)^{N/2}\le3\delta`$.

## Restarting the cubic comparison without a conditioning loss

At each deterministic block end $`s_j`$ prepare a new upper interior $Y^j$ with the three test terminals pinned to zero and all other occurrence terminals pinned to one. Its initial restricted equilibrium $`\nu_0`$ can be coupled to $`\nu_1`$ to give $`Y^j_{s_j}=Y_{s_j}`$ on **every** draw where the six tested halves of $`Y_{s_j}`$ are zero. In fact, writing $S$ for their sum, $`\nu_0(x)/\nu_1(x)=\eta^{S(x)}/\mathbb E_{\nu_1}\eta^S`$. Thus on $S=0$ the full mass at each state in $`\nu_0`$ covers its mass in $`\nu_1`$. Place the smaller of the two masses at each state on the diagonal and couple the remainders. Use independent seeds for these initial couplings and use the same noncell refreshes thereafter. Marginally every $Y^j$ is stationary under its reflected kernels. Its future clocks are independent of its initial draw.

At a marked end the clipped actual cell equals $o$ and its switch interior is below $Y^j$. Start a reflected two-failure comparison cell at $o$ at that deterministic end, also on the unmarked draws. On its subsequent cell selections it uses the same fresh addresses and uniforms. Let $`D_2`$ and $G$ be the explicit strength constants in the cubic-window proof. The probability that end $j$ is marked **and** the clipped read at a specified later $t$ is correct is at most
```math
       p\,[D_2\eta^2+G((t-s_j)/k)\eta^3+\Delta_T]. \qquad (6)
```
For detail, condition on all noncell randomness, including the initial coupling seeds, and the cell history through $`s_j`$. The comparison cell still has probabilities at most $`D_1\eta`$ off $o$ and $`D_2\eta^2`$ at level two at every subsequent step. Its conditional bounds hold for arbitrary adaptive microscopic fields. They price every cell factor in the three coupling errors. After these estimates the remaining upper-neighbor indicators, exterior update uniforms and proposed upper exit depend only on the pregenerated noncell data. The chance of the past mark conditional on those data is at most $p$. Integrating them therefore costs $p$ times exactly their original stationary estimates. For a cell address still to be selected, its individual choice remains uniform independent of the history. Clipping a true interior bit down can only help the order comparison. This proves (6) using the same three hazards, including the possible influence of a temporarily changed terminal on its interior neighbors. [Three hazards and conditioned cell estimates](when-the-cold-parity-first-appears-and-when-it-is-read.md#joint-comparison-up-to-a-prescribed-time)

If $`t\ge Nb_k`$, use the $N$ disjoint blocks ending at $t$, starting at $`t-Nb_k`$. Apart from the original upper exit and the absence of a mark, sum (6) over those ends. This bounds the probability of a correct native read by
```math
        \Delta_T+3\delta+
        Np\,[D_2\eta^2+GNd\,\eta^2+\Delta_T]. \qquad (7)
```
If $`t\lt Nb_k`$, the original cubic comparison from the known initializer directly gives $`D_2\eta^2+GNd\,\eta^2+\Delta_T`$. Since $`Np\le 2\log(1/\delta)+1`$ and $`N\eta^2=O_\delta(\sqrt{\eta})`$, first choose $`3\delta<\varepsilon`$, then take $`\eta_0`$ sufficiently small, and finally grow the graph at each fixed penalty. This proves (1) uniformly through each polynomial horizon. The existence of a usable block does not presume independence between the future switch path and an observed native success. The thinning in (6) supplies the factor $p$ before summing the possible restarts.

The archive also solves 192 directed finite policies exactly, checks 1,152 ordered stationary currents and their adaptive Bellman optima, and verifies 1,215 conditional restart probabilities with history-dependent success rates. The literal two-flag controls include 15,990 translated raw flips on backgrounds of varying loss. [Reproduction](../experiments/check_all_time_cold_terminal.py)
