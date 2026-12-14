# The first visit and a later read of the same cold parity

In the original one-parity heat bath on the connected YES corner family, a typical first visit to the correct bit takes order $`\eta^{-2}`$ sweeps in the cold penalty. Even after many such visits are possible, a prescribed readout through order $`\eta^{-3}`$ sweeps still favors the initial wrong bit. Both statements concern the actual physical parity kernel from the specified coherent word, for every original compiler strength and every allowed private layout. One sweep is $k=22230r$ updates. The estimates below keep the strength-dependent constants and the order of limits explicit. [Family, target and initializer](a-cold-parity-walk-on-positive-expander-copies.md)

Write $`\tau`$ for the first time the named raw bit is zero, its correct YES value. Let $`L\ge2^{88}`$ bound both ratios of adjacent positive microscopic masses, and $`0<\eta\le(2^{-20}L^{-24})^{1563}`$. Use
```math
 \begin{split}
 M&=2(9L)^{960},\qquad h=42(1+L),\\[0pt]
 D_1&=10h^{10}L,\qquad D_2=8h^8L(1+D_1),\\[0pt]
 G&=42L(D_1+D_2)+3M[2(L+D_1)+1]+6D_2(L+2M).
 \end{split}
```
At every fixed penalty in this interval, every polynomial horizon $T$, and every deterministic $`t\le T`$, for all sufficiently large grids,
```math
 \begin{aligned}
 \Pr(Z_{t,1}=0)&\le D_2\eta^2+G(t/k)\eta^3+\Delta_T,\\[0pt]
 1-(1-u/k)^t\ \le\ \Pr(\tau\le t)
   &\le (t/k)[(L+D_2)\eta^2+G\eta^3]+\Delta_T,\qquad
             u=(1+L\eta^{-2})^{-1}. \qquad (1)
 \end{aligned}
```
Here $`\Delta_T`$ tends to zero faster than every inverse polynomial in $k$ at fixed strengths and penalty. It is the exit bound for the reflected switch comparison below. In particular at $`t=\lfloor k\eta^{-5/2}\rfloor`$ the probability of having seen the correct bit is at least $`1-\exp[-\eta^{-1/2}/(2L)+u/k]`$, and the probability of reading it at that precise time is at most $`D_2\eta^2+G\sqrt{\eta}+\Delta_T`$. The latter is below $1/1000+o(1)$. Through $`k/(100G\eta^3)`$ updates it remains below $`1/100+ D_2\eta^2+o(1)`$. The powers can be read by first growing the grid at fixed $`\eta`$, then decreasing the fixed penalty with $L$ held fixed. For a fixed $`\eta`$ these are fixed multiples of $k$. The late result for $`t\ge k^{5/2+\epsilon}`$ uses a different estimate. [Late fixed times and communication heights](transient-calibration-errors-and-the-cold-readout-time.md)

## A physical cell with a reflecting boundary at two failures

Use phase one for a change to the initial raw bit. The first 42-bit cell has seven ternary copy tables, four odd checks, 21 matches, and three terminal tables, each with two exterior switch halves. Write $B(x)$ for its number of failed observations when all six exterior phases are zero. Let $`\mathcal C`$ be the connected component of its initial word $o$ under single flips restricted to $`B\le2`$. Its exact levels are
```math
 \begin{array}{c|r|r}
 B & \text{all three terminals initial} & \text{one terminal changed}\\ \hline
 0&1&0\\[0pt]
 1&12&0\\[0pt]
 2&336&27 .
 \end{array}
```
At levels zero and one all three terminal mates are initial as well. The first level consists of six arms. On each arm either an unused check-side copy alone changes or both it and its matching partner change. From every member of $`\mathcal C`$ there is a nonincreasing-loss path of length at most ten to $o$, and one of length at most eight to $`B\le1`$. These are statements about a fixed printed cell. To verify them, start the breadth-first search at $o$, keeping precisely neighbors with literal loss at most two. From either target set run a second breadth-first search on the resulting graph, traversing each edge in order of nondecreasing loss. All 376 states are reached by both searches. The executable independently scores all 15,792 neighboring flips on the original 42 raw bits. [Basin, downhill paths and literal checks](../experiments/check_cold_terminal_visit_window.py)

Construct a comparison cell $X$ with the same cell addresses and uniforms as the true run. It starts at $o$, uses the zero exterior phases for its three terminal likelihood tables, and rejects each proposed exit from $`\mathcal C`$. For its single-site physical odds use the original integrated mass $W$ at its own cell word and the actual exterior raw word. Only the three likelihood tables have their neighbors fixed in this calculation. The physical odds lie in $`[1/L,L]`$ even if they depend on the previous trajectory.

Generate in advance the cell versus noncell clock indicators, and the addresses and uniforms for all noncell updates. Conditional on these data and on an independent initial auxiliary configuration, the cell addresses are still independent uniform choices among 42 sites and their uniforms are fresh. Every specified downhill or equal-loss flip has probability at least $1/h$ per cell selection, even given this exterior randomness. At any number of cell selections the conditional probabilities satisfy
```math
                 \Pr(X\ne o)\le D_1\eta,\qquad
                 \Pr(B(X)=2)\le D_2\eta^2. \qquad (2)
```
Indeed each departure from $o$ has conditional probability at most $`L\eta`$ per selection. Its probability of surviving a further $j$ selections without returning is at most $`(1-h^{-10})^{\lfloor j/10\rfloor}`$, by the downhill paths. Sum over the last departure. Similarly a transition to level two from $o$ costs at most $`L\eta^2`$, and one from level one costs at most $`L\eta`$. Apply the first bound, then sum the return tail with eight in place of ten. This proves (2) for the comparison cell even after the two trajectories separate.

## Pinning the three tested terminals in the switch comparison

On the switch interior use the earlier ferromagnetic upper law with field $L$ toward error at each half. Pin all occurrence terminals to one except the three in the test cell, which are pinned to zero. Restrict to the same configurations with interior component sizes at most $n$, and start this comparison $Y$ in its restricted Gibbs law. It uses only the pregenerated noncell randomness. For the two interior neighbors of a tested terminal let $`s\in\{0,1,2\}`$ count the ones. Changing that terminal's pin from one to zero increases the table's *excess over the empty interior* by exactly $s$. If both halves are one they belong to the same component. Erasing a size-$`j`$ component containing $b$ of the six tested halves thus saves at least $`\max(1,j/960)+b`$ observations. This follows by adding the new pin contributions to the all-grid bound with every pin one. Summing the at most $`9^{j-1}`$ rooted sets gives the following bounds in restricted equilibrium.

- Any named interior half is one with probability at most $`M\eta`$.
- A specified tested neighbor is one with probability at most $`M\eta^2`$.
- Both neighbors of a specified tested terminal are one with probability at most $`M\eta^3`$.

Each deterministic single-site reflected kernel preserves this law. In particular these estimates hold at each step conditional on its address. The probability of any proposed update that would merge components beyond the cutoff is at most
```math
 \Delta_T=(T+1)H\sum_{j=\lfloor n/3\rfloor}^n9^{j-1}(L\eta^{1/960})^j ,
```
where $`H\le k`$. The all-grid construction takes $n$ growing as a fixed positive power of the grid side. [Interior comparison, component size and all-modulus erasure](low-order-shear-orbits-and-cold-terminal-readouts.md)

## Joint comparison up to a prescribed time

Initially the actual cell equals $X$ and the actual switch interior lies below $Y$. Share the binary thresholds in phase coordinates. Stop this comparison at a cell mismatch, an interior order violation, or a proposed reflected switch exit. Until then the cell's physical odds agree in the two updates, and every interior update away from the six tested halves preserves order by ferromagnetic monotonicity and the field bound. Three calculations price the remaining possibilities per sweep.

1. A proposed cell exit under the zero-halo calculation costs at most $`L(D_1+D_2)\eta^3`$ per cell selection. From level zero one flip raises loss by at most two. From level one an exit costs at least two more failures, and from level two it costs at least one more. Apply (2) and count 42 addresses.
2. At one tested terminal, suppose its mate has its initial value. With zero, one or two changed exterior neighbors the exact change in loss toward error is $2,1,0$, respectively. For one changed neighbor the discrepancy of the two thresholds is at most $`L\eta`$, and for two it is at most one. With a changed mate use the bound one whenever $Y$ shows either neighbor changed. Conditional on the pregenerated noncell data the probability of a changed mate is at most $`D_1\eta`$. Hence the discrepancy per selection of this terminal is at most $`M[2(L+D_1)+1]\eta^3`$. There are three such addresses.
3. An interior order violation requires a tested terminal to be one in $X$. This costs $`D_2\eta^2`$ conditional even on the switch uniform used for the current update. If the other half in the terminal table and the selected half's match are both zero in $Y$, an actual one has probability at most $`L\eta`$ even with a hostile terminal. The table then stays mixed under either interior value at that hostile pin, and a one breaks the match. Otherwise charge the probability of either neighboring $Y$ error, at most $`2M\eta`$. The unconditional bound per selection of one of these six interior addresses is $`D_2(L+2M)\eta^3`$.

The conditional form of (2) justifies the products in the second and third calculations even though the actual cell and switch affect each other. Summing the hazards gives separation probability at most $`G(t/k)\eta^3+\Delta_T`$. A comparison-cell terminal error requires level two, proving the first line of (1). Before the first named visit in $X$, its zero-halo update writes an error with probability at most $`L\eta^2`$ when its mate is initial. A changed mate requires level two and costs at most $`D_2\eta^2`$ at the selected time. Counting the one named address and adding the separation probability proves the upper visit bound. For the lower bound every true conditional permits the correct value with probability at least $u$ at its named refresh. [Native update and the first-visit lower bound](a-cold-parity-walk-on-positive-expander-copies.md#the-named-first-parity)

For the numerical comparisons, $`h\le L^2`$ and $`9L\le L^2`$ imply $`D_1\lt L^{22}`$, $`D_2\lt L^{41}`$, $`M\lt L^{1921}`$ and $`G\lt L^{1965}`$, while $`\eta\lt L^{-37512}`$. For example, after $`\lceil 3k/u\rceil`$ updates the named bit has been seen with probability at least $`1-e^{-3}`$, and its probability at this or any earlier prescribed read is below $1/1000+o(1)$. The estimates concern a single read at a fixed time. The placement of every possible exceptional time beyond the cubic-in-inverse-penalty window still depends on the subsequent dynamics of the cell.
