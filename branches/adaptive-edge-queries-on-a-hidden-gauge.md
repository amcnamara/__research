# The query rank needed to find a phase of a signed expander

Let $G$ be a known connected graph on $n$ sites. A hidden word $h$ sets the sign of edge $uv$ to $`h_u\oplus h_v`$. A proposal knows the entire unsigned graph and may share randomness across all sites. It may adaptively query signed edges before producing any source word. Its rank budget $r$ counts independent edge signs on each run, so a redundant cycle query is free. The sign information reaching the proposed source word must come through this transcript. For $`0\le d\lt n/2`$, let $`E_h`$ mean that the output is within distance $d$ of $h$ or its complement. Write $`P^*_G(r,d)`$ for the largest worst-signing hit probability and $`F_k(d)=\Pr\{\mathop{\mathrm{Bin}}\nolimits(k,1/2)\le d\}`$, with $`F_k(d)=0`$ for $`d<0`$.

**Theorem.** For $`0\le r\le n-1`$ and $k=n-r$,

```math
 F_{k-1}(d)+F_{k-1}(d-r-1)
 \ \le\ P^*_G(r,d)\ \le\ \min(1,2F_k(d)).
```

The bounds differ by at most a factor of two. There is also an exact formula for each graph. Take the maximum over all rank-$`r`$ spanning forests on the full vertex set, counting isolated sites as components. If the component sizes are $`m_1,\ldots,m_k`$, its contribution to the maximum is

```math
 2^{1-k}\max_{0\le a_i\le\lfloor m_i/2\rfloor}
 \sum_{j=0}^d [z^j]\prod_{i=1}^k(z^{a_i}+z^{m_i-a_i}),
```

where the $`a_i`$ are integers. Here a spanning forest of rank $r$ means any acyclic choice of $r$ edges. A fixed choice of queried edges attains the adaptive minimax optimum. The formula characterizes the value even when optimizing over forests would be expensive.

**Proof.** Temporarily draw $h$ uniformly and fix the algorithm's coins. A consistent adaptive transcript imposes precisely the observed edge equations. On every word satisfying them the algorithm follows exactly the same path. The graph of queried edges therefore leaves an independent fair flip on each connected component. We may extend a shorter transcript to rank $r$ by adding previously unknown comparisons and ignoring their answers.

For a given output word, in component $i$ the two possible contributions to the distance from $h$ are $`a_i,m_i-a_i`$. The generating polynomial counts all choices of component flips, including multiplicity when these exponents agree. The two radius-$`d`$ events about opposite global phases are disjoint, equiprobable, and have total probability as in the formula before maximization. This proves the upper bound by the best fixed forest on the uniform prior, hence also in the worst case. Conversely query a maximizing forest. In each component propagate its observed parities, choose an independent fair orientation and flip any $`a_i`$ particular sites from that orientation. For every fixed $h$ this realizes the same polynomial law. As a small example, in two components of size two with $d=1$, introducing one deliberate discrepancy in one pair and aligning the other hits a phase with probability one.

For the explicit upper estimate choose one representative vertex from every component. Its mismatch with the proposed word is a fair bit, independently across components given the transcript. A radius-$`d`$ hit requires at most $d$ representative mismatches with one of the global orientations, giving at most $`2F_k(d)`$. For the lower estimate query $r$ tree edges on a connected set of $r+1$ sites, propagate its signs and fill the other $k-1$ sites independently and fairly. Relative to the global orientation agreeing on the connected set, the error count is $`\mathop{\mathrm{Bin}}\nolimits(k-1,1/2)`$. Its complementary distance supplies the second term displayed above. Finally $`2F_k(d)=F_{k-1}(d)+F_{k-1}(d-1)\le2F_{k-1}(d)`$.

### Full physical lower bound and the rank threshold

Use the degree-eight Margulis–Gabber–Galil graph at $n=s^2$, $`s\ge4`$, with the two sign-dependent padded clauses per edge and the original fixed-strength physical ring. For $`d=\lfloor n/64\rfloor`$ the established physical bound is $`\pi_h(E_h)>1/2`$ for every signing. The source is connected, satisfiable and has bounded occurrence. Any completion of the proposed source word to private variables, selectors and spins is allowed. Averaging over gauges as above gives some signing with $`Q_h(E_h)\le2F_k(d)`$. Cauchy–Schwarz on this event yields

```math
 C(\pi_h,Q_h)\ \ge\ \frac{1}{8F_k(d)}
 \ \ge\ \frac18\exp\!\left(\frac{(k-2d)^2}{2k}\right)
 \quad\text{when }k>2d .
```

The last inequality follows from the fair binomial Chernoff bound. A zero proposal probability on a positive target atom gives infinite moment. Allowing all signs to choose or mix among $L$ separately query-limited rules divides the first lower bound by at most $L$, by summing their hit probabilities before fixing the signing. [Fixed-strength physical phase mass and input family](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

In particular $`r\le(31/32-\epsilon)n`$ for fixed $`\epsilon>0`$ gives exponential physical cost on some signing. More precisely, $`(k-2d)_+`$ must be $`O(\sqrt{n\log n})`$ for an inverse-polynomial hit probability on every signing, and this suffices for the event. For sufficiency take the connected-tree proposal. If $`k-1\le2d`$, its first binomial tail is at least $1/2$. Otherwise $`k-1=\Theta(n)`$ in the stated window, and with $v=d/(k-1)$ the point probability at $d$ is at least

```math
 \frac1k\,2^{-(k-1)(1-H_2(v))}.
```

Indeed $d$ is a mode of the binomial with parameter $v$, so its mass there is at least $1/k$. Reweighting to parameter $1/2$ gives the displayed expression. Here $`1-H_2(v)=O((1/2-v)^2)`$, proving the claimed polynomial bound. If $`k-2d=\omega(\sqrt{n\log n})`$, the physical lower bound is superpolynomial. At radius zero the value is exactly $`2^{1-k}`$, and $n-1$ tree queries recover both global solutions. The full physical second moment of a proposal passing the positive-radius event requires a separate bound.

At $n=4096$, rank 3840 already forces $`C>2^{48}`$ on a signing, whereas 3967 connected-tree queries hit the phase on every signing with probability $`0.535193046\ldots`$. An independent finite checker optimizes the entire binary decision tree on explicit gauge sets and compares the answer with the forest formula in 144 graph, rank and radius cases. [Exact checker](../experiments/adaptive_gauge_queries.py)

    python3 -B experiments/adaptive_gauge_queries.py
