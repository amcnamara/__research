# A uniform parity marginal on satisfiable parallel SAT stars

Four parallel pivots and four contacts to a pinned group admit a zero-loss word in every prescribed pair of free parities. Even allowing arbitrary dependence on the signed input and on both groups, the smallest expected optimized loss of a proposal whose first group is uniform on its parity is above the strict threshold. Removing one pinned contact puts the attainable mean below the threshold. The four original clause files cover both changes and both native encodings. The previous derandomized reader also returned zero on all four. [Received price and word](../experiments/uniform_parity_prices_on_planted_parallel_sat_stars.py) · [Literal replay](../experiments/check_uniform_parity_prices_on_planted_parallel_sat_stars.py)

## Exact price on the received four patterns

A pivot has two banks of fifteen ternaries and a private pivot bit. Given both thirty-site exterior groups, its least loss is the smaller of the two counts of rows with both exterior literals false. Its private physical completion attains that loss on either numbered printer. Every row of a star pairs different sites, and all thirty pairs form a bijection between groups. The input supplies the measurement addresses, greedy center count and initial physical word. These determine the pinned bits and each required group parity. [Native completion theorem](lean-pointwise-loss-for-both-five-row-printers.md) · [Buffered interface](coupling-disjoint-signed-sat-stars-at-their-measured-parities.md)

Use the same pairing, bank split and signed first-group literals on four parallel stars. Relative to any fixed array of second-group literals, toggle the two complete second-group banks in all four ways. Given a first word \(x\), let \(k,l\) count its vulnerable sites in the two banks. A second word \(y\) splits these into \((a_0,a_1)\) and \((b_0,b_1)\) by its literal values. The exact four-pivot cost obeys
\[
     \sum_{s,t\in\{0,1\}}\min(a_s,b_t)\ \ge\ \min(k,l).
\]
Indeed \(\min(c,d)+\min(c,e)\ge\min(c,d+e)\). Apply this first to the two values of \(t\), then to the two values of \(s\). This is a pointwise inequality after optimizing each individual pivot. Integrating it permits any joint law over \(x,y\), including nonlinear assignments chosen from all the printed signs. A pointwise lower bound depending on one marginal alone also supplies a feasible potential for the ordinary finite transport problem. [Finite coupling formulation, §3.1](https://optimaltransport.github.io/slides-peyre/CourseOT.pdf)

Equality is attainable simultaneously at every \(x\). On each received pair set the second bit equal to the first plus the XOR of their vulnerable bits. All vulnerable first sites now see the same right literal truth in a given bank. Toggling every output in one fifteen-site bank preserves this property and reverses the second parity. This signed coordinate bijection carries the uniform first parity word to a uniform second word at either specified parity.

Add \(r\) pivots between the first group and a pinned group. Every pinned literal is false at the supplied word. Each new pivot uses the same signed first group and bank split, so all \(r\) together contribute exactly \(r\min(k,l)\). Three pivots between three pinned groups distinguish their incidence columns and cost zero at the supplied bits. The first greedy site pins exactly these ninety sites. Each free group has thirty sites and the incidences of the new contacts distinguish the two free columns. The receiver validates all four right patterns, both bank partitions, all signs on the first group, every site pairing, every pinned price and the actual requested parities.

Write \(p\) for the parity of the vulnerable first-site indicators after the recovered literal signs are applied. The sharp total mean is
\[
 (1+r)R_p,\qquad R_p=2^{-29}\!\!\sum_{i+j\equiv p\pmod 2}
                 {15\choose i}{15\choose j}\min(i,j).
\]
The values are \(R_0=216556215/33554432\) and \(R_1=428097855/67108864\). Allowing an unrestricted law for the second group gives the same optimum as insisting on both complete uniform marginals. A single first-group word can satisfy every occurrence of its own pure literals. If its parity requires a change, changing one site leaves at most one vulnerable row per star, which the freely chosen pivot can protect. The reader obtains these signs from decoded clauses, preserves all pins and bundle parities, and completes every private physical bit.

| Contacts \(r\) | Pivots | Sharp mean at even / odd vulnerable parity | Strict cutoff | Received signed cover / previous single / previous double |
|---|---:|---:|---:|---:|
| 3 | 10 | 25.81551 / 25.51662 | 28.125 | 0 / 0 / 0 |
| 4 | 11 | 32.26939 / 31.89578 | 30.9375 | 0 / 0 / 0 |

The bare and decorated sizes were 5,700 and 7,500 clauses for three contacts, then 6,270 and 8,250 for four. The signed tests included both values of each free parity, 18,496 conditional partitions, actual samples from the attaining signed bijection and a one-sign corruption on each printer. Every completed word met its original literal score. At three contacts the previous independent starting mean already exceeded the cutoff; the sharp four-pattern coupling certifies passage there. At four contacts no such uniform-marginal mean certifies passage. A word chosen by conditional minimization can still pass, as both earlier candidates demonstrate. [Earlier two-star construction](two-parallel-signed-sat-stars-at-fixed-bundle-parities.md)

## An all-free obstruction without unary costs

Keep one pair of thirty-site groups, one bank split, a consistent sign at every first site, and every one of the \(2^{30}\) second-side sign arrays. For fixed \(x,y\), averaging the optimized loss over this inventory is independent of \(y\). On the \(k,l\) vulnerable first sites the second signs now give independent fair bits, so the exact mean over stars equals
\[
     f(k,l)=\mathbb E\min\{\mathrm{Bin}(k,1/2),\mathrm{Bin}(l,1/2)\},
\]
with independent binomials. This equality holds before averaging over the first marginal. For any joint law with uniform \(x\) at parity \(p\), the resulting exact price per free pivot is
\[
  2^{-29}\sum_{i+j\equiv p}{15\choose i}{15\choose j} f(i,j)
   = \frac{405989817103029675}{2^{57}}+
      (-1)^p\frac{{28\choose14}}{4^{30}}
   >45/16+0.00462.
\]
The finite binomial sum is evaluated over integers in the checker. It also follows by projecting the independent two-bank law on the one fixed parity. [Parent full-parity coefficient](coupling-disjoint-signed-sat-stars-at-their-measured-parities.md)

One always-true pinned bridge to the first group and three zero-loss pinned frame pivots give a connected, distinguished two-column input. The \(2^{30}\) free stars pay more than the expanded cutoff \(45(2^{30}+4)/16\). The first group's pure-sign section again costs zero, at either parity and every second-group parity. Repeating the free inventory at new pivots gives arbitrarily large signed matched-group inputs with the same retained measurement interface. The full-sign size here is analytical. The smaller four-pattern files above received literal end-to-end checks.

The earlier impossibility example used random signs for which every word failed. The earlier planted companion bound restricted which signs a constructor could read. Here the complete signing is available, passing physical words exist, and the constraint is the uniform first marginal of the proposed joint law. The pointwise inequality also determines single-cell passage and permits a separate sharp limiting probability when different cells can coordinate their outputs. The complete hard SAT reduction has further incidence and sign requirements. Both project objectives remain open. [Sharp probabilities and coordinated word sampler](passage-probabilities-for-correlated-uniform-parity-sat-words.md) · [Earlier planted companion result](optimizing-every-pivot-after-a-parity-only-exterior-proposal.md) · [Project goal](../GOAL.md)
