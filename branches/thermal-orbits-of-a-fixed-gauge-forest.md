# The thermal cost of unresolved component orientations

Let a hidden vertex word set all edge signs of a connected equality graph by endpoint parity. The sampler learns the signs on one fixed spanning forest with $h$ components, including isolated vertices. For any completion of that transcript to a consistent signing, draw its exact homogeneous active equilibrium, then flip the forest components independently and fairly, fixing one root component to remove the redundant global flip. Write $`Q_F`$ for the resulting source law and $P$ for the true active equilibrium. In coordinates relative to the true gauge, $`P(x)=t^{|\partial x|}/Z`$ at fixed $`0\lt t<1`$. The proposal can use an ideal equilibrium draw at the chosen representative. [Signed-edge information model](adaptive-edge-queries-on-a-hidden-gauge.md)

**Theorem.** Put $`M=2^{h-1}`$ and $r=(1-t)/(1+t)$. On every connected graph and every such fixed forest,
```math
             (1+r^2)^{h-1}\ \le\ C_{\rm minmax}\ \le\ C(P,Q_F)\ \le\ M .
```
Here $`C_{\rm minmax}`$ optimizes over all source proposals based only on this fixed forest transcript, in the worst compatible signing. Thus logarithmically many unqueried relative component orientations are necessary and sufficient for polynomial active cost. An underlying tree attains the lower bound exactly. On the $`s\times s`$ Margulis expander at the original active odds $`t\le2^{-95}`$, a forest with one component per horizontal row gives $`C_{\rm minmax}=(1-o(1))2^{s-1}`$, as does $`Q_F`$. This is a statement about the whole active source distribution. Randomizing the queried forest on each draw and completing the physical ring change the proposal class or target.

## Exact moments on the orbits

Let $`\mathcal G`$ be the group of flips off the root component. Its orbits $O$ have size $M$. Compatible equilibria are translates of one another under $`\mathcal G`$, since the true gauge and any completion differ by a constant on each component and a common global flip preserves equilibrium. The proposal has the same mass $P(O)$ on every orbit as the target and spreads it uniformly inside the orbit. Define $`s_O=\sum_{x\in O}P(x\mid O)^2`$. Then
```math
 C(P,Q_F)=M\sum_O P(O)s_O,\qquad
 C_{\rm minmax}=M\left(\sum_O P(O)\sqrt{s_O}\right)^2 .
```
For the second identity, group-average any proposed output law. Convexity in its denominator shows that this cannot increase the worst-case moment over the compatible targets. An invariant law with orbit masses $`v_O`$ has moment $`M\sum_O P(O)^2s_O/v_O`$ for every target translate. Cauchy–Schwarz gives the minimum, attained at $`v_O\propto P(O)\sqrt{s_O}`$. All information needed for this reweighting belongs to the representative Gibbs model, though evaluating its orbit sums may be expensive.

## A uniform lower bound from the crossing edges

Contract the queried components and select one graph edge for every edge of a spanning tree of the quotient. Let $Y$ be the $h-1$ disagreements on these selected edges, in the true gauge. They are independent fair bits under every invariant law. Indeed within each orbit the root-anchored component orientations map bijectively to the edge differences on the quotient tree. Under the target $Y$ has Fourier coefficients $`\widehat P(S)=\mathbb E_P[(-1)^{\sum_{e\in S}Y_e}]`$.

Use the spin–bond coupling in which agreeing edges are retained with probability $1-t$ and retained components have independent fair spin labels. Summing the spins makes the bond weight proportional to $`(1-t)^{|A|}t^{|E|-|A|}2^{c(A)}`$, where $c(A)$ counts all components. Conditional on all other bonds, an edge is retained with probability $1-t$ if its endpoints are already connected and with probability $r$ otherwise. Conditioning on fewer bonds preserves the lower bound $r$. Given the retained graph, the conditional expectation of the parity observable is zero or one according as some component contains an odd number of the parity's spin factors or all have even multiplicity. It equals one whenever all edges of $S$ are retained. Hence $`\widehat P(S)\ge r^{|S|}`$. [Edwards–Sokal representation](https://doi.org/10.1103/PhysRevD.38.2009)

Projection and Parseval on the Boolean cube give, for any invariant $Q$,
```math
      C(P,Q)\ \ge\ M\sum_yP(Y=y)^2
           =\sum_{S}\widehat P(S)^2
           \ \ge\ (1+r^2)^{h-1}.
```
The previous minimax identity extends this lower bound to worst-case proposals using the fixed transcript. On an underlying tree, the edge errors of the target are independent with odds $t$ and the root spin is fair. The queried edges keep this distribution under $`Q_F`$, while all $h-1$ crossing errors become independently fair. Each contributes the exact moment $1+r^2$.

## Bounded boundaries and large rows

Let $`d_i=|\partial V_i|`$ count edges leaving component $i$. At fixed orbit and all other orientations, flipping $`V_i`$ changes the cut energy by at most $`d_i`$. Each of its two orientation probabilities is therefore at least $`t^{d_i}/(1+t^{d_i})`$. The same floor holds under any partial orientation history by averaging over the remaining values. Summing squared conditional probabilities backwards bounds the orbit collision probability and gives
```math
        C(P,Q_F)\ \le\ 2^{h-1}
           \prod_{i\ne{\rm root}}\frac{1+t^{2d_i}}{(1+t^{d_i})^2}.
```
Consequently a linear number of bounded-boundary components gives an exponential factor of improvement over the orbit-size upper bound, even though the moment is still exponential in $h$ at fixed $t$.

For the low-temperature row example, let $D(x)$ be the globally minority spin set under $P$ in the true gauge, with ties broken deterministically. Every connected component $C$ of $D(x)$ has size at most half of $n=s^2$. The square expander gives $`|\partial C|\ge\beta |C|`$ for $`\beta=9/20`$ and degree $`\Delta\le8`$. For any prescribed family of distinct minority components, flipping their union gives an injection into all source words, multiplying the original probability weight relative to its image by at most $`\prod_C t^{\beta|C|}`$. An incompatible family has probability zero. [Graph and expansion](sampler-counterexamples.md#local-clause-access-on-signed-expanders)

For any region $U$, expand $`2^{|U\cap D|}`$ by writing each present component's factor as $`1+(2^{|U\cap C|}-1)`$. Apply the injection to each term. For a prescribed root, at most $`\Delta^{2(j-1)}`$ connected $j$-sets contain it, by a depth-first traversal of a spanning tree. Summing over roots in $U$ and using $`1+z\le e^z`$ yields
```math
  \mathbb E_P 2^{|U\cap D|}
       \ \le\ \exp\!\left(|U|
          \frac{2t^\beta}{1-2\Delta^2t^\beta}\right).
```
At $`t\le2^{-95}`$ the coefficient is below $`(\log_e2)/4`$ because $`t^\beta\le2^{-42}`$. Markov's inequality gives $`\Pr(|U\cap D|\ge |U|/2)\le2^{-|U|/4}`$. [Component expansion for local counts](frustrated-spin-charts.md#several-independently-oriented-source-regions)

Let $F$ be the event that all forest components have a strict majority of the same spin in the true gauge. Its target mass is at least $`(1-\sum_i2^{-|V_i|/4})_+`$. Within any orbit at most one choice of the $h-1$ orientations satisfies $F$, so every invariant proposal gives $F$ probability at most $1/M$. Cauchy–Schwarz gives $`C_{\rm minmax}\ge M(1-\sum_i2^{-|V_i|/4})_+^2`$.

Rows at fixed $y$ in the Margulis graph are connected by the translations $`x\mapsto x+2y`$ and $`x\mapsto x+2y+1`$ modulo $s$. The two consecutive generators span the cyclic group. Take a spanning tree of each row. There are $s$ components, each of size $s$ and boundary at least $`\beta s`$. Thus $`M(1-s2^{-s/4})_+^2\le C_{\rm minmax}\le C(P,Q_F)\le M`$. This determines the asymptotic ratio to $`2^{s-1}`$.

On nine vertices with three row components and $t=1/3$, the fair flips give moment $3.97657402$ and the minimax orbit weights give $3.97426105$. The checker verifies 27 orbit, Fourier and boundary comparisons and 256 minority-component deletion bounds. It constructs the stated row forests at sides 16, 32 and 64 with minimum row boundaries 60, 124 and 252. [Exact checker](../experiments/expander_thermal_gauge_orbits.py)

    python3 -B experiments/expander_thermal_gauge_orbits.py
