# When the current flag retains the distant spin pair

The [two-boundary current circuit](coherent-current-sectors-for-the-terminal-sign.md) can prepare its two normalized flag sectors separately at polynomial cost on the original named-pair SAT reduction, including after [summing the private clause cycles](removing-private-frustration-from-the-terminal-circuit.md). There is also a bounded-degree, explicitly extendible SAT reduction with the same physical correlation gap on which the entire ideal state has exponentially small amplitude in the odd flag. On this family even an arbitrary measurement of the edge register, accepted with inverse-polynomial probability, leaves the flag exponentially close to zero. The distinction is visible in an auxiliary ferromagnet that can be defined before any virtual signs are measured.

## An observable of the squared activities

Write the normalized state before the edge Hadamards as a superposition of a flag and currents on the graph. Its amplitude at a current $F$ of boundary $bD$, $`D=\{u,v\}`$, has magnitude proportional to $`\prod_{e\in F}a_e`$ for $`0\lt a_e<1`$. This includes the three-prong version with its local pair phases. Let $`E_B(z)`$ be the sum of products of $`z_e`$ over currents of boundary $B$. Directly squaring the amplitudes gives
```math
 R=\frac{E_D(a^2)}{E_0(a^2)},\qquad p=\Pr[b=1]=\frac{R}{1+R}.
```
Expanding the spin product $`\prod_{ij}(1+a_{ij}^2s_i s_j)`$ shows that $R$ is exactly the terminal correlation in the positive zero-field ferromagnet of edge transmissions $`a_e^2`$. In particular $`0\le R\le1`$. This calculation holds under every phase assignment. The even-subgraph/random-cluster coupling supplies the positive preparation used by the circuit. [Grimmett and Janson, Random Even Graphs](https://arxiv.org/abs/0709.3039)

Write $`A_y,B_y`$ for the even and odd amplitudes after the Walsh transform of the edges, rescaling them by a common constant if desired. The virtual-sign law proportional to $`A_y^2`$ has $`\mathbb E[(B_y/A_y)^2]=R`$ whenever $`A_y\ne0`$ on all outcomes, as for the original positive spin tables. Parseval proves the identity. Under the actual joint circuit the sign has weight proportional to $`A_y^2+B_y^2`$. Even an arbitrary event with probability $`q>0`$ from a quantum measurement on the edge register alone leaves a conditional flag state $`\rho`$ with
```math
       \langle1|\rho|1\rangle\le p/q,\qquad
       \tfrac12\|\rho-|0\rangle\langle0|\|_1\le\sqrt{p/q}.
```
Indeed the accepted and rejected odd masses sum to $p$. For a qubit with odd population $w$, positivity bounds its off-diagonal magnitude by $`\sqrt{w(1-w)}`$, giving the trace bound. Consequently any classical sign correction of an $X$-flag readout, depending on the measured edges, has absolute conditional bias at most $`2\sqrt{p/q}`$, by averaging over corrections and applying Cauchy–Schwarz. Before any measurement the whole state already lies within trace distance $`\sqrt p`$ of its normalized even component tensor $`|0\rangle`$. An edge register processed as a separate source of information can retain input dependence.

## A constructive operation on the original compiled graphs

On any $u,v$ path $P$, toggling $P$ bijects the two boundary spaces. Each even-current squared weight changes by a factor at least $`\prod_{e\in P}a_e^2`$, so $R$ is at least this product. In the [original single-pair compiler](one-distant-spin-pair-for-sat.md) at least one centering leaf is a public two-edge path for all sufficiently large inputs, since the fixed midpoint $H$ is strictly negative. This leaf has only a constant-length even attenuation path. From the two root terminals one can follow the connectors to the two endpoints of the chosen leaf. A weak level uses one edge on each side. A strong level uses two on each side by choosing one of the private length-two paths per connector. There are $`O(\log m)`$ levels for $m$ original triples. All edges on this route have the same fixed magnitude $`\theta>0`$. The route survives the three-prong compression because it uses no clause gadget. Therefore $`R\ge1/\mathop{\mathrm{poly}}\nolimits(m)`$, with an explicit lower estimate from the printed route. Bounded small inputs can be handled directly.

In particular, projecting the prepared state on either flag (with the edge register left coherent) produces that normalized sector with inverse-polynomial or better success. A coherently fair flag can also be produced: use amplitude estimation of $p$ to relative polynomial precision and attenuate the even sector by $`\sqrt{p/(1-p)}`$, heralding success with probability $2p$ at the exact angle. Preparation precision and the slack in that angle can be chosen for any requested inverse-polynomial output error. This yields both states at **squared** current activities, the scale at which the virtual sign qubit is formed. Rebalancing increases the ideal probability of any sign set by at most $1/(2p)$, so the proven exponential suppression of the particular physical gauge class persists. The sign from a more probable set of virtual outcomes is open.

## A complete family with negligible bias on every likely event

Take the [expander-layer wire](how-far-a-thermal-pair-can-transmit.md), whose $L+1$ layers have width $`W=\Theta(\log(L+2))`$ and whose supergraph has fixed maximum degree $`\Delta`$. Its end sites have positive correlation exceeding $.98$ whenever each superedge has fixed ferromagnetic transmission sufficiently near one. The wire proof uses a lower bound on each effective transmission and counts independent bond failures. For a uniform physical antiferromagnetic edge of transmission $`-\theta`$, implement each superedge by $s$ distinct paths of one even length $k$. Put $`t=\theta^k`$, take a constant $K$ sufficiently large for $`\tanh K`$ to exceed the required threshold, and set $`s=\lceil K/t\rceil`$. The physical transmission is
```math
 r=\tanh(s\mathop{\mathrm{atanh}}\nolimits t)\ge\tanh K .
```
In the squared-activity graph the very same physical paths produce
```math
 r_2=\tanh(s\mathop{\mathrm{atanh}}\nolimits(t^2))
 \le \frac{(K/t+1)t^2}{1-t^4}.
```
Here squaring occurs on the individual physical edges, before contracting the paths. Fix even $k$ sufficiently large that $`(\Delta-1)r_2\le1/2`$. Both $k$ and $s$ are constants independent of $L$. The resulting graph is simple and has bounded degree. Transfer on the $W$-site layer still gives a polynomial algorithm for the physical wire itself.

For positive transmission $`r_2`$, any current of odd boundary $D$ on the supergraph contains a simple terminal path. Removing a chosen such path leaves an even current of weight multiplied by $`r_2^{-|P|}`$. Summing over paths and bounding by the full even partition yields $`R_{\rm wire}\le\sum_{P}r_2^{|P|}`$. With degree $`\Delta`$ there are at most $`\Delta(\Delta-1)^{j-1}`$ paths of length $j$, including on the bounded-degree multigraph of superedges. Every end-to-end path has length at least $L$, giving
```math
 R_{\rm wire}\le\frac{\Delta}{\Delta-1}
       \frac{((\Delta-1)r_2)^L}{1-(\Delta-1)r_2}.
```
The true wire transmission exceeds $.98$ while the squared-activity positive transmission is $`O(2^{-L})`$.

Take one additional strong amplifier level on the named-pair SAT graph so the original correlation's magnitude exceeds $.9$. Append the wire in series at one terminal and move the readout to its far endpoint. The physical sign is unchanged and the magnitude exceeds $3/4$. In both the uncompressed and clause-compressed current circuits the squared-activity correlation also multiplies at the articulation. Its old factor is at most one, so the new $p$ is $`O(2^{-L})`$ on both sides. Choose $L$ comparable to the old size. In the final size $`N=O(L\log(L+2))`$, this bounds $p$ by $`\exp[-\Omega(N/\log N)]`$. All data words have explicit perfect NAE extensions at physical violation weight zero, just as on the input graph. Thus a guaranteed polynomial-probability selection with appreciable corrected flag bias fails even if it can select many different virtual sign classes and can process the edges collectively. This concerns the current circuit at the indicated physical resolution. The known wire can be contracted or removed before preparing a different circuit. The SAT sign on the remaining coupled graph still needs an estimator. [Exact circuit and transfer checks](../experiments/when_the_current_flag_loses_the_terminal.py)
