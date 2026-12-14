# Exact passive sampling on the packet-ordered complete incidence image

Every source in the bounded-occurrence incidence reduction admits an exact expected-polynomial initializer for the **full physical law conditioned on passive selector majority**, at every originally permitted fixed compiler triple. Use the directed-copy occurrence reduction before making the incidence image, so each original variable has at most three occurrences. A center then belongs to at most six implication clauses, and a port to at most three clauses. The same conclusion holds for any width-three source in which each raw site belongs to at most six distinct printed source clauses. One may prescribe any subset of raw values. The algorithm returns the remaining raw bits, selectors, private gates, rewards and ternary spins. It also gives a deterministic relative approximation scheme for the passive mass of every such pinning. [Incidence reduction](two-conditional-updates-on-the-full-spin-reduction.md) · [Original physical compiler](interior-selector-marginal.md)

The physical order groups each source clause's private five-clause gate and all its repetitions into a single packet. Each pair of selector implications including its repetitions forms another packet. Each raw pin, each reward and the named probe have their own packets. The packets can be permuted, retaining the original shifted demand and the original numbers of copies and spacers. The earlier passive initializer accepts arbitrary legal physical layouts at sufficiently strong fixed constants. The grouping here makes its conclusion uniform over all the original strengths on this layout. [Arbitrary-layout theorem](preparing-the-passive-physical-source.md)

A subsequent right-endpoint elimination covers arbitrary orders of the individual private labels, including separated gate repetitions, at the same original strengths. [Dispersed passive sampler and full NO correction](passive-and-no-sampling-at-every-private-edge-order.md)

## The raw cost after summing the gate

Let $N$ be the selector count, $`\lambda=(2559/2560)^a`$, $`\kappa=3/(1024^K-1)`$, and $`\rho=1+\kappa`$. Write $x^0$ for the word agreeing with supplied pins and zero on every free site. At homogeneous passive selectors and with physical bridges deleted, the work table for ordered literals $u,v,w$, summed over its one private bit, is
```math
 h(v,w)=
 \begin{cases}
 1+\lambda^2 & v=w=0,\\[0pt]
 1+\lambda & v\lor w=1 .
 \end{cases}
```
Indeed, at selector zero the gate value zero satisfies all five rows. Gate value one fails one truth-table row and fails the trailing row exactly when both tails vanish. Each free raw one additionally costs $`\lambda`$ for its pin. Flipping a set $D$ of free sites changes at most $`6|D|`$ clause factors, even with repeated literals or arbitrary signs and overlaps. Relative to $x^0$, the isolated weight ratio is at most
```math
 \left[\lambda\left(\frac{1+\lambda}{1+\lambda^2}\right)^6\right]^{|D|}.
```

Now restore every packet's internal bridges, keeping the boundaries between packets closed with the constant all-ones connector. The scalar of a packet of length $l$, divided by its isolated scalar, lies between the same control-independent lower and upper internal bridge factors whose ratio is $`\rho^{l-1}`$. This follows termwise before summing the private gate and ternary pairs. Only the changed packets contribute this correction to a ratio. Each flipped raw site touches at most six gates of length $5a$ and one length-$`a`$ pin. The resulting per-site bound is
```math
 p=\rho^{31a}\lambda\left(\frac{1+\lambda}{1+\lambda^2}\right)^6<4\lambda .
```
Here $`\rho^{2D_1}\le2`$ for $`D_1=a(5+16J)+1`$, $`J\ge1`$, and $`\lambda\le2^{-96}`$. Pinned ones change the reference weight, which is computed at the actual reference by transfer. All inequalities are uniform over their placement and number.

## The selector correction and the sampler

With the actual raw word held fixed, change selectors on a minority set $S$. Summing a clause gate at selector one instead of zero leaves the isolated table unchanged unless the clause fails, in which case its ratio is $`2\lambda/(1+\lambda^2)`$. A switched raw pin can gain a factor $`1/\lambda`$. A site reads at most one work packet or pin, its reward gains at most two, and the isolated probe is neutral. Selector edges contribute $`\lambda^{J|\partial S|}`$. Each changed selector reads at most eight length-$`2Ja`$ equality packets, one length-$`5a`$ work packet or pin, and a length-$`a`$ reward. The probe has no internal bridges. By the same termwise comparison their internal bridge cost is at most $`\rho^{(16J+6)a|S|}\le2^{|S|}`$. The original condition $`Jh\ge6`$ on the selector expansion gives the net factor $`(4\lambda^5)^{|S|}`$ for $`|S|\le N/2`$.

Expand each interpacket boundary as a constant connector plus $`\kappa`$ times its demand permutation, after dropping the common scalar. Take one host site per free raw bit, selector and boundary. Make a clique of every packet's controls and its two boundaries. Its largest clique has six vertices. A raw site has degree at most $`3+5\cdot6=33`$, a selector at most $`8\cdot3+5+2+2=33`$, and a boundary at most ten. Pinned raw sites can equivalently be retained as disabled sites. A marked boundary set $T$ costs at most $`\kappa^{|T|}`$, since its permutation is entrywise bounded by the closed connector. With $`F_*`$ the all-closed reference mass, the occupied-support ratio to $`F_*`$ factors over connected components. Indeed, each touched packet can meet only one component, and closed boundaries separate the independent endpoint transfers. Each component weight is a single rational three-state trace divided by $`F_*`$, computable in polynomial bit time even for a component of linear size. Set the weight to zero if its selector count exceeds $N/2$, or if it marks a pinned raw bit. All other weights satisfy
```math
    0\le w(C)\le p^{|D_C|}(4\lambda^5)^{|S_C|}\kappa^{|T_C|}\le(2^{-28})^{|C|}.
```
The original bounds force $`K\ge3`$, hence $`\kappa<2^{-28}`$. [Derivation at the original strengths and component factorization](three-chart-sampling-at-original-expander-strengths.md)

Draw this gas exactly by the coupled birth and deletion maps. Reject if the union of its components has selector majority assigned to active. The discarded gas weight in units of $`F_*`$ is at most
```math
 (1+p)^{n_{\rm free}}2^N(4\lambda^5)^{N/2}(1+\kappa)^H\le2^{-N},
```
where $`H\le6N+1\le7N`$ is the number of packets and $`n_{\rm free}\le N`$. This covers either predetermined tie convention. The empty configuration has weight one. Each retained raw, selector and open-boundary word is represented once with its exact weight. Discard the boundary marks and draw all hidden bits and physical colors at the selected controls by full cyclic transfer. All stages take expected polynomial bit time at fixed strengths. [Exact gas maps and physical completion](perfect-passive-sampling-on-the-signed-expander.md#an-exact-draw-without-a-partition-estimate)

For relative precision $`\eta`$, count the enlarged gas deterministically by bounded insertion-ratio recursion and multiply by the known reference and common scales. Whenever $`2^{-N}\le\eta/8`$, the discarded mass is within this tolerance in units of the canonical mass. Otherwise enumerate the $O(N)$ raw and selector bits and sum the physical completions by transfer. This costs polynomial time in the instance length and $`1/\eta`$. Applying the same calculation after further compatible raw pins gives relative prefix probabilities, even at unlikely prefixes. Reversibly computing the two child counts per bit, rotating and uncomputing yields the square-root raw passive state to inverse-polynomial error by the pinned-prefix construction. The unrestricted active word search remains open. [Count recursion](exact-chart-choice-from-small-insertion-ratios.md) · [Coherent preparation](preparing-the-passive-physical-source.md#counting-rejection-and-coherent-preparation)

## Reproduction

Use `PacketRing.from_clauses(n, clauses, a, J, K).sample(raw_pins=pins)`. Clauses use signed one-based site numbers. Short clauses are padded by repeating their last literal. Raw pins map zero-based indices to bits. Omitting the pins draws every raw bit. The default assigns selector ties to passive. The output lists private gate bits in clause order, then rewards in selector order.

Run `python3 -B experiments/passive_clause_packet_controls.py`. Short-repetition controls check 160 literal gate words, all 64 compatible pin/word pairs on a mixed-sign ternary source, 192 mixed raw/selector/boundary configurations including 150 disconnected supports, and 32 exact physical completion atoms. A supplied gas collection tests the pinned entry point. The all-strength decay and runtime bounds use the inequalities above. [Sampler](../experiments/passive_packet_perfect_sample.py) · [Independent finite controls](../experiments/passive_clause_packet_controls.py)
