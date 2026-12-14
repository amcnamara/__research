# Passage probabilities for correlated uniform parity words on the same SAT clauses

With four pinned contacts the best single-cell passage probability is 0.50666 at even vulnerable parity and 0.52345 at odd parity. Every proposal with a uniform first group therefore misses a two-thirds guarantee on this satisfiable print. Three cells with the same signs and shared pins can already achieve two-thirds by coordinating their sampled costs. Six cells can achieve three-quarters. In this construction each first and second group retains its complete uniform parity marginal. [Original four-pattern price](uniform-parity-marginals-on-satisfiable-parallel-sat-stars.md) · [Sampler from the received clauses](../experiments/stratifying_uniform_parity_words_on_parallel_sat_stars.py)

## The sharp single-cell verdict

Use the four parallel sign patterns in the preceding theorem and $r$ unary contacts. The three pinned pivots cost zero. For a first-group word let $Z$ be the smaller number of its vulnerable sites in the two banks. The optimized physical loss of any completion is at least $(1+r)Z$, and one signed coordinate bijection attains it for every first word at either second-group parity. With a uniform first group of normalized parity $p$, the exact distribution is
```math
 w_z=2^{-29}\sum_{\min(i,j)=z,\ i+j\equiv p\pmod2}{15\choose i}{15\choose j}.
```
Consequently the best one-draw success probability is exactly $`\sum_{(1+r)z<45(7+r)/16}w_z`$. This evaluates the strict threshold after the pivot is reoptimized in each of the four actual bank sign patterns. The relevant pointwise inequality for arbitrary integer partitions and its attaining concentrated case have been verified in Lean 4.19.0 with dependencies $`\texttt{propext}`$ and $`\texttt{Quot.sound}`$. [Lean declarations](../lean/ParallelBankSignCosts.lean)

| Contacts | Even vulnerable parity | Odd vulnerable parity |
|---|---:|---:|
| 3 | 12398871/16777216 $`\approx 0.73903`$ | 12766953/16777216 $`\approx 0.76097`$ |
| 4 | 272008527/536870912 $`\approx 0.50666`$ | 35128317/67108864 $`\approx 0.52345`$ |

The input-derived signed cover and the two earlier derandomized words scored zero at all four settings. The probability bound applies when the final emitted first group must itself have the uniform marginal. Selecting the best of several independent proposals by its literal score generally changes that marginal.

## Independent and coordinated cells

Make $n$ copies with distinct free site names. All contacts meet the same pinned group; the three edges of the pinned triangle occur $n$ times. This is one connected numbered input with one greedy center, ninety pinned sites and $11n$ pivots when $r=4$. Verify the same vulnerable parity $p$ on the constrained group of each cell. The opposite parities may vary. Write $t=99/16$. Every joint output obeys $`\mathop{\mathrm{loss}}\nolimits\ge5\sum_i Z_i`$, with equality under the cellwise signed bijections. Strict passage means $`\sum_i Z_i\lt nt`$ for those bijections.

If the first groups in different cells are independent, $`Z_i`$ are independent copies of $w$ with mean $`R_p>t`$. Since $`0\le Z_i\le15`$, Hoeffding's inequality bounds passage above by $`\exp[-2n(R_p-t)^2/225]`$, even if all other outputs depend on every first group. Taking the attaining bijections and requiring every cell to be individually cheap gives a positive exponential lower bound on the best probability. Hence the sharp exponential *order* is $`\exp[-\Theta(n)]`$ under this additional independence.

For arbitrary dependence between the first groups, let $Q$ be the quantile function for $w$. Define $`L(h)=\int_0^h Q(s)\,ds`$ and $`h_*=\max\{h:L(h)\le ht\}`$. On an event of probability $h$, each cell contributes at least $L(h)$ to its unconditional expected cost restricted to that event. This follows by putting its available mass into the cheapest shells first. A positive-probability passing event therefore requires $`L(h)\lt ht`$. The asymptotically optimal probability equals $`h_*`$. For the four-contact input it is
```math
 h_*(0)=153754767/167772160=0.9164498269\ldots,\qquad
 h_*(1)=39409959/41943040=0.9396066427\ldots.
```
In both cases the fractional last shell is $z=9$. With three contacts $t=225/32$ exceeds the full mean, and the limiting value is one. Bounds on sums with fixed marginals are also studied in risk aggregation. The following discrete construction supplies the full signed site words and a finite bound for this input. [Wang, Peng and Yang, *Bounds for the Sum of Dependent Risks*](https://sas.uwaterloo.ca/~wang/papers/2013Wang-Peng-Yang-FS.pdf)

Choose any rational $`0\lt h\lt h_*`$ with $`L(h)\lt ht`$. Split $w$ into its bottom mass $h$ and the remainder, splitting the last atom if necessary. Choose one common branch with those two probabilities. In each branch let $w'$ be its normalized shell law. Use one uniform phase and take its shifts $i/n$ around the unit circle, then look up their $w'$-quantiles. Each cell has the intended conditional marginal. For every $`a=1,\ldots,15`$, at most $`\lceil n\Pr_{w'}(Z\ge a)\rceil`$ cells reach that level. Summing these integers gives an explicit bound on $`\sum_i Z_i`$, at most $`n\mathbb E_{w'}Z+15`$. The inexpensive branch therefore passes for all sufficiently large $n$. Mixing the branches restores exactly $w$ in each cell. Taking $h$ up to $`h_*`$ proves the limiting lower bound. When the full mean is strictly below $t$, stratifying the entire law suffices.

To recover the site bits given shell $z$, choose $i,j$ with the indicated parity and minimum, in proportion to $`{15\choose i}{15\choose j}`$. Select uniform subsets of the two banks of these sizes, and toggle their sites in the received pure-sign section. This fills each first word uniformly conditional on its shell. Map it across its own signed pairing, after the bank-wide parity adjustment. All edges, phases and the good bound are derived from the received prints, requested addresses and supplied incoming word. An integer uniform phase on a common multiple of $n$ and the rational denominators gives exact marginals. The physical work and expected number of fair random bits are polynomial in the displayed input; the two banks have fixed width fifteen. [Exact receiver](../experiments/stratifying_uniform_parity_words_on_parallel_sat_stars.py)

## Full clause checks

| Connected cells | Common inexpensive branch | Worst inexpensive loss, even / odd | Strict cutoff | Bare / decorated clauses |
|---:|---:|---:|---:|---:|
| 3 | 2/3 | 90 / 90 | 92.8125 | 18,810 / 24,750 |
| 6 | 3/4 | 185 / 180 | 185.625 | 37,620 / 49,500 |

On both three-cell streams the eight declared seeds gave inexpensive scores from 75 through 90, and other scores of 115 and 120. On both six-cell streams the inexpensive scores ranged from 165 through 185 and the other scores were 250 and 255. The complete-word scans verified the original literal costs, all measured parities and all pinned sites. The earlier deterministic comparison and the direct signed section again scored zero. Exact arithmetic also certifies a common branch of mass $9/10$ at both parities for $n=292$. The results concern the displayed matched-group SAT inputs. Their unrestricted reduction-image incidence remains open. [Probability checks and input hashes](../experiments/check_stratified_parity_word_passage_on_parallel_sat_stars.py)
