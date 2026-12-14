# What independent path parities reveal about the thermal pair

On a graph with equal-spin edge weight $c$ and unequal-spin weight one, let $`q_+`$ and $`q_-`$ be the probabilities of an even and an odd **simple** path between the named terminals under independent edge retention with $p=1-c$. Both events can occur on one draw. For the signed thermal correlation $C$,

```math
\sigma C\le \frac{q_\sigma}{2-q_\sigma},\qquad \sigma\in\{+1,-1\}.
```

Draw a thermal word, independently expose the percolation graph, and discard its edges whose endpoints have the same spin. This gives the [positive bond representation](bipartite-bonds-for-the-named-spin-pair.md). Write $O$ for the word's terminal product. In the retained graph $C$ is the probability of a positive connection minus that of a negative connection, because disconnected components have independent orientations. A connection of parity $`\sigma`$ requires both $`O=\sigma`$ and availability of that parity in the independent graph. The latter graph is independent of $O$, giving $`\sigma C\le q_\sigma(1+\sigma C)/2`$. On a single edge the inequality is an equality for the negative sign for every $`0\lt c<1`$.

## A computable sign certificate

At promised magnitude $`|C|\ge\tau`$, a sign whose $`q_\sigma`$ is below $`2\tau/(1+\tau)`$ is impossible. The threshold is $6/7$ on the [original compilation](one-distant-spin-pair-for-sat.md). For each independent draw, find the block-cut path between the terminals. A bipartite block fixes the parity between its two attachment sites. Every biconnected nonbipartite block admits both parities between any distinct sites: two internally disjoint paths from those sites reach an odd cycle at distinct vertices, by the two-path form of Menger's theorem, allowing an empty path at a cycle site. Follow either cycle arc between the first hits. Blocks off the terminal path play no role. This decides both simple-path events in polynomial time, including disconnected graphs and bridges. Sampling estimates either probability to additive $`\epsilon`$ with $`O(\epsilon^{-2}\log(1/\delta))`$ draws at confidence $`1-\delta`$. A threshold separation of inverse-polynomial size therefore gives a polynomial randomized sign test.

There is a deterministic certificate as well. If closing a set $S$ of edges removes every path of the given parity, then $`q_\sigma\le1-c^{|S|}`$. For a fixed cardinality bound all candidate sets can be enumerated and verified by the same block-cut test. Products of these bounds apply to pairwise edge-disjoint blockers of the same parity. For $c=1/2$, even a two-edge parity blocker gives $`q_\sigma\le3/4<6/7`$. The graph may still admit paths of both parities when all edges are present.

## A strong wire that obscures the percolation parity

Modify the [bounded-degree expanding-layer wire](how-far-a-thermal-pair-can-transmit.md). In place of each superedge use $s$ internally disjoint paths of length two **and one private path of length three**. Here $s$ is a sufficiently large fixed integer. With $`\theta=(1-c)/(1+c)`$ the effective coupling has positive transmission

```math
r=\tanh\big(s\mathop{\mathrm{atanh}}\nolimits(\theta^2)-\mathop{\mathrm{atanh}}\nolimits(\theta^3)\big).
```

It can be made arbitrarily close to one, so the wire proof applies with its previous layer constants chosen for this $r$. Its true terminal transmission exceeds $.98$. Its $L+1$ layers have width $`\Theta(\log(L+2))`$ and at least $L$ superedges on every path between the ends.

Under independent physical percolation, a superedge is connected if at least one of its paths opens in full. Conditional on connection, the probability of representatives of **both** parities is the fixed number

```math
b_* = \frac{[1-(1-p^2)^s]p^3}{1-(1-p^2)^s(1-p^3)}>0.
```

Given the entire set of connected superedges, these internal choices remain independent across superedges. If the wire ends connect, select a simple superedge path deterministically using only that set. With conditional probability at least $`1-(1-b_*)^L`$, one superedge on this path supplies both parities. Its private representatives then give **two simple paths** of opposite parities between the wire ends. This conclusion holds conditional on any configuration of an external network in series.

Put the wire in series with a compiled pair after one extra [strong level](one-distant-spin-pair-for-sat.md). That level takes magnitude at least $3/4$ to at least $`1.35/(1+9/16)>.86`$. The new magnitude exceeds $.84$, with its original sign. Write $`q_{\rm con}`$ for the unsigned independent connection probability. Each $`q_\sigma`$ lies between $`q_{\rm con}-(1-b_*)^L`$ and $`q_{\rm con}`$, so $`|q_+-q_-|\le(1-b_*)^L`$. The sign certificate forces $`q_{\rm con}\ge2(.84)/(1+.84)>0.91`$. Both parities exceed $6/7$ on every sufficiently large output. Taking $L$ equal to the old edge count gives the established distance order $`\Theta(M/\log M)`$ for $M$ final edges, and an exponentially small parity difference in that distance. This gives a complete fixed-convention SAT reduction at every fixed physical weight of the original construction. It leaves open use of the scalar $`q_{\rm con}`$ or other graph information on that convention.

## Identical unsigned reliability with opposite thermal transmissions

At $c=p=1/2$, the edge and the five-edge Wheatstone bridge have the same independent terminal connection probability, $1/2$. The bridge terminals are the nonadjacent vertices of $`K_4`$ minus one edge. With its middle edge closed the connection probability is $7/16$; with the edge open it is $9/16$. Their thermal correlations have opposite signs. The edge gives $-1/3$. In the bridge the conditional means at both terminals vanish when the two middle spins differ. When they agree the conditional terminal means both have magnitude $3/5$ and the terminal spins are conditionally independent. The middle spins agree with probability $25/57$, giving $C=3/19$. The probability follows by summing out the two terminals, which gives middle equal and unequal weights in ratio $`200:256`$.

Follow either network in series with a private path of length two. The new branches have identical independent connection probability $1/8$ and respective thermal transmissions $-1/27$ and $1/57$. Parallel composition of 200 fresh branches gives two simple bounded-degree networks of **exactly** the same independent connection probability $`1-(7/8)^{200}`$. Their thermal transmissions are of opposite signs and both have magnitude above $.99$, since $`\tanh(200\mathop{\mathrm{atanh}}\nolimits(1/57))>.99`$.

Append either switch in series to the same amplified SAT pair and the same modified wire. The two resulting thermal products have opposite signs and magnitude greater than $.83$. Their independent connection probabilities coincide exactly, by independence of series parts. For either network the joint two-bit observation of even and odd path availability differs from $`(I_{\rm con},I_{\rm con})`$ with probability at most $`(1-b_*)^L`$. Indeed on a connection the simultaneous parity guarantee in the wire applies, and on a disconnection both bits vanish. Thus the two joint observation laws differ in total variation by at most $`2(1-b_*)^L`$. Polynomially many independent observations retain vanishing distinguishing advantage by coupling. This last lower bound concerns an estimator supplied only those two bits per draw on the paired sign conventions. A graph-aware algorithm sees the switch, and the theorem does not compare the unsigned connection probabilities of two arbitrary source formulas. [Finite certificates and paired-switch checks](../experiments/independent_path_parities_for_the_thermal_pair.py)
