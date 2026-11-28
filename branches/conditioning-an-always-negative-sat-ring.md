# Conditioning an always-negative SAT ring on positive raw bits

Consider the unaugmented physical compiler on width-three sources of bounded occurrence, with at most 8,900 source clauses incident to any raw site. Let \(m\) be the clause count and \(\gamma m\) the guaranteed minimum loss on gap-NO. At every original fixed strength and every legal private-edge order, the **full** physical law on a gap-NO source admits exact expected-polynomial sampling after fixing any number of raw zeros and at most \(3\gamma m/4\) raw ones. Its unnormalized pinned mass has a deterministic fully polynomial relative approximation. There is a computable sufficient test that can certify other pins, including on inputs outside the NO promise.

There is also a fixed gap \(\Gamma>0\) and a connected bounded-occurrence family on which every unpinned input is gap-NO, with an exact full sampler. Fixing exactly \(\Gamma m\) raw sites to one makes the conditional computationally powerful. A classical polynomial-time sampler within \(1/4\) total variation of the pinned law on this family puts SAT in RP. A quantum polynomial-time sampler gives SAT in BQP. A deterministic factor-two approximation to the unnormalized pinned mass gives SAT in P. These are implications from the respective algorithms. The construction uses general width-three sources for the original physical compiler. [All-order passive and unpinned gap-NO sampling](passive-and-no-sampling-at-every-private-edge-order.md) · [Earlier pinned rare-sector comparison](exact-completion-at-a-cold-port-anchor.md)

## An explicit sufficient condition for pinned sampling

Write \(p\) for the raw site count and \(N=\lceil\sqrt{p+m}\rceil^2\) for the selector count. Let \(r\) sites be pinned and \(j\) of the pinned values be one. Suppose every compatible raw word violates at least \(v\) clauses. The promised gap, the number already made false by the pins, or the larger of those two valid lower bounds may be used. Common physical scales are independent of the Boolean word; let \(b_-^P\) denote the lower bridge factor for \(P\) private labels after removing those scales. For the zero filling of the free raw sites, all-zero selectors, gates and rewards cost exactly \(j\) unary violations. Thus \(Z_{\rm pass}\ge b_-^P\lambda^j\). With homogeneous active selectors there are \(2^{p+m+N-r}\) compatible nonselector Boolean words, each with at least \(v\) violations. The published bridge and minority bounds give, with \(c=51/50>1.01(1+\zeta)\),
\[
         Z_{\rm act}/Z_{\rm pass}
              \le c^N 2^{p+m+N-r}\lambda^{v-j}.
\]
The actual enumeration has only \(H'=p+m+2N-r\) free named Boolean bits. At each setting its weight is a polynomial-time three-state cyclic transfer. Comparing the last display with \(2^{-H'}\) yields the sufficient test
\[
              c^N 2^{2(p+m-r)+3N}\lambda^{v-j}\le1.                 \tag{1}
\]
Each pin saves one bit in both the active count and the rare enumeration. At original fixed strengths all quantities in (1) are rational with polynomial bit lengths. Use \(\lceil\gamma m\rceil\) for the integral gap bound if the guarantee is available. [Physical phase comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Let \(w\) be the true pinned active probability. On a \(2^{-H'}\) coin enumerate both sectors, keeping an active word by weighted reservoir sampling. Use it with probability \(\min(1,2^{H'}w)\); on every other branch draw the exact pinned passive law. The resulting active probability is \(\min(w,2^{-H'})\) and the two conditional laws are exact. The enumeration costs polynomial expected time on every input, and (1) makes the clipped law exact. A passive mass enclosure also encloses the full mass after inflating its upper endpoint by \(1/(1-2^{-H'})\) under the same cap. If the cap or the passive truncation exceeds one eighth of the requested tolerance, exact enumeration costs polynomial time in inverse tolerance since \(H'\le 3N\). The executable exposes the clipped proposal and the certificate separately. Its existing unpinned full-sampling entry point retains its contract. [Pinned sampler and counter](../experiments/dispersed_passive_sat.py) · [Literal phase and clipping checks](../experiments/check_pinned_dispersed_sector_clipping.py)

For the complete gap inputs \(p\le3m\) and \(m\ge16\). Hence \(N\le(2\sqrt m+1)^2\le81m/16\). The original strength gives \(\lambda\le2^{-96/\gamma}\), and \(c<2^{1/16}\). With \(j\le3\gamma m/4\) the penalty in (1) is at most \(2^{-24m}\), while its other base-two exponent is at most
\[
            8m+(3+1/16)(81/16)m=24m-127m/256.
\]
This proves the claimed all-order guarantee uniformly over the choices of positive and negative pin locations. The proof uses the supplied gap to certify the sampler's output on NO; the clipping routine does not decide whether its input belongs to that promise.

## When a conditional becomes active

Conversely suppose there exists a compatible raw word with \(f\) failures. Set the selectors active, use the correct private gate values, and let every reward vary. These words give \(Z_{\rm act}\ge b_-^P 2^N\lambda^f\). At homogeneous passive selectors each free raw one costs a unary pin, each summed gate costs at most \(1+\lambda\), and the summed rewards contribute \((1+\lambda)^N\). Restoring bridges and passive fluctuations gives
\[
        \frac{Z_{\rm pass}}{b_-^P 2^N\lambda^f}
         \le \frac{c^N(1+\lambda)^{p-r+m+N}}{2^N}\lambda^{j-f}
         \le (0.52)^N\lambda^{j-f}.
\]
Here \(p+m\le N\) and \(\lambda\le2^{-96}\). If \(f\le j\), the active probability is at least \(1-0.52^N\). The pinned clipped sampler then has relative second moment at least \(2^{H'}(1-0.52^N)^2\) by testing the active sector. This conclusion concerns that proposal.

For example, take \(n\ge3\) contradictory unit pairs and join their sites by a directed implication cycle. Append fresh sites by a path of clauses \(x_{\rm prev}\lor\neg x_{\rm new}\). Every word fails at least \(n\) clauses. Pin just the \(n\) original sites to one; filling the path with zeros attains \(f=j=n\). The source is connected with at most five incident clauses per site. This gives a pinned active phase on a negative input even with an arbitrarily long free path. [Source and homogeneous-weight checks](../experiments/check_pins_switching_a_gap_no_source.py)

## Hard conditional sampling on inputs with an easy unconditioned law

Start with \(M\ge16\) nonempty clauses from the bounded-degree gap-SAT reduction, removing unused variables. The old source is satisfiable on old YES and has minimum loss at least \(gM\) on old NO. Use the standard degree-three conversion if needed, incorporating its constant gap loss in \(g\). Fix a rational \(0<\Gamma\le\min(g,1/12)\). Set \(B=3\Gamma M/(1-3\Gamma)\), repeating the old instance in a fixed number of disjoint copies to make \(B\) integral. Thus \(1\le B\le M/3\). [Bounded-degree gap source and occurrence conversion](half-conditionals-at-original-packet-strengths.md)

- Retain the old clauses. For each clause \(i\) choose a literal \(a_i\) in it, create a backbone bit \(h_i\), and add \(\neg h_i\lor a_i\). Join the \(h_i\) by a cycle of \(M\) directed binary implications.
- Add \(B\) fresh bits \(z_i\), both unit clauses \(z_i,\neg z_i\) at each site, the \(B-1\) forward path implications on them and the joining clause \(\neg h_1\lor z_1\).

There are \(m=3(M+B)\) clauses and \(p\le4M+B\) raw sites. No raw bit occurs in more than \(\max(4,2d)\) distinct clauses when the old occurrence is \(d\). The primal graph is connected. The contradictory units force \(B=\Gamma m\) failures on **every word of every enlarged instance**, including old YES. The unconditioned full sampler is therefore exact on this entire reduction at all original strengths for gap \(\Gamma\) and every legal order. Pin only the \(B\) bits \(z_i\) to one. Every compatible word incurs at least \(B\) plus its old loss, and setting \(h=0\) realizes equality for each old assignment. In particular \(r=j=B\), \(p+m-B\le8M\), and \(N\le(3\sqrt M+1)^2<11M\).

Work in the same units as above and put \(S=b_-^P 2^N\lambda^B\). On old YES a compatible witness gives full pinned mass at least \(S\), and the passive mass divided by \(S\) is at most \(0.52^N\) on **both** promises. For every compatible raw word having old loss at least \(gM/2\), every homogeneous active completion pays at least \(B+gM/2\) violations. Summing all compatible nonselector words and restoring selector fluctuations bounds the active mass of these words, in units of \(S\), by
\[
            c^N2^{p+m-B}\lambda^{gM/2}
               \le 2^{11M/16+8M-48M}<2^{-39M}.
\]
This uses \(\lambda\le2^{-96/\Gamma}\) and \(g\ge\Gamma\). On old YES the true pinned law therefore returns a raw word with old loss strictly below \(gM/2\) with probability at least \(1-0.52^N-2^{-39M}\). On old NO every old word fails the test. A sampler within total variation \(1/4\) thus gives a one-sided decision procedure by checking the old rows. Expected polynomial classical running time suffices by a fixed multiple of the mean as a timeout and constant repetition. On old NO condition (1) also certifies exact pinned clipping using \(v=B+\lceil gM\rceil\), since the entropy exponent is less than \(50M\) and \(\lambda^{gM}\le2^{-96M}\).

For counting, on old NO the same mass upper bounds cover all pinned words, so \(Z_{\rm pinned}/S\le0.52^N+2^{-39M}\). On old YES \(Z_{\rm pinned}/S\ge1\). The removed common scales and \(S\) are known rational products of polynomial bit length. Comparing a deterministic factor-two estimate with these separated bounds decides the old promise. This targets the unnormalized pinned partition. The easy unconditioned NO count would also convert a relative estimate of the probability of the whole pin event into a pinned-mass estimate. [Finite controls for the connected reduction](../experiments/check_pins_switching_a_gap_no_source.py)

The sufficient fraction \(3/4\) and the hardness example at fraction one both measure positive pins in units of the guaranteed gap loss. These bounds leave a gap between the uniform sampling guarantee and the hardness construction. The hardness implication needs an efficient sampler or estimator on the indicated pinned inputs; the unconditioned sampler alone supplies neither.
