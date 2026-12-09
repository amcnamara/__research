# Signed majority on one shore of a bipartite SAT exterior

A deterministic polynomial-time reader returns a strict native word at voted-shore degree up to **349,651**, including on connected exterior graphs with four-cycles. The input is either numbered native clause list. Each recovered pivot must have two banks of fifteen rows on sixty distinct exterior sites. The exterior graph must be simple and bipartite. In each connected component choose a shore to receive votes. The neighbor sets of its voted endpoints from different rows of the same pivot must be disjoint. Both the choice of shore and the neighborhood test use the received clauses. The other shore can have arbitrarily large degree.

The earlier compact-component reader supplies the signed majority coefficient and conditional binomial arithmetic. It prescribes opposite correlation signs in the two banks and requires distinct exterior components at a pivot. Here every edge uses the sign that helps its own disjunction. Disjoint sets of seeds give the full law at a pivot even if all thirty rows use one connected component. The one-shore Gaussian with the same independence hypothesis has its uniform mean guarantee through degree **222,594**. Growing-girth Gaussian constructions reach higher degrees under their respective geometric hypotheses. The registered degree 3,571,320 exceeds the present bound. [Earlier signed majority and edge-margin optimality](how-much-critical-row-bias-passes-the-compact-pivot-verifier.md) · [Gaussian edge criterion](rounding-the-exterior-pairs-before-optimizing-thirty-pivot-rows.md) · [Cross-row Gaussian construction](gaussian-waves-between-different-rows-of-the-balanced-pivot.md)

## The two counts at a pivot

Draw independent fair bits on the root shore. For exterior literals \(a,b\) at sites \(u,v\), the requested difference is \(d_{uv}=1\oplus[a<0]\oplus[b<0]\). Output at \(v\) the majority of the votes \(x_u\oplus d_{uv}\), with a separate fair tie bit. Changing every seed to its complement changes every output to its complement. At a voted site of degree \(d\), the votes are independent fair spins. The sum of their products with the output spin equals the absolute value of their sum, also at a tie. Exchangeability gives the same correlation with each. The binomial coefficient follows by summing the centered binomial distribution, or by comparing the two majority responses at the chosen port. Thus the probability of both exterior literals being false is
\[
 r_d=\frac{\mathbb E|\sum_{i=1}^d X_i|}{d}
 =4^{-\lfloor d/2\rfloor}\binom{2\lfloor d/2\rfloor}{\lfloor d/2\rfloor},
 \qquad p_d=(1-r_d)/4.
\]
The two possible failure corners of the edge-parity request have equal probability by complement symmetry. The \(r_d\) decrease weakly with \(d\).

At each pivot the thirty row indicators are independent because their root sets are disjoint and their tie bits are private. This remains true after any fixed partial seed assignment. Given the exterior word, minimizing over the pivot costs the smaller of the two critical-row counts. With voted degrees at most \(D\), monotone coupling of each row's Bernoulli trial gives expected loss per pivot at most
\[
 M(p_D)=\sum_{j=1}^{15}\Pr[\operatorname{Bin}(15,p_D)\ge j]^2 .
\]
Equality holds if all voted degrees are \(D\). For the Gaussian comparison, take orthogonal unit vectors at the roots and their signed normalized sum at each voted site. Hyperplane rounding gives \(p_G=1/4-\arcsin(1/\sqrt D)/(2\pi)\) in the regular case, with the same within-pivot independence. [Goemans and Williamson, random hyperplane rounding](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

Here are floors of \(10^{13}(M-45/16)\). The two rational endpoints of each outward enclosure have the same floor. The checker reuses the binomial tails and rational square-root, arctangent and arcsine bounds. It rounds the critical probability out to multiples of \(10^{-18}\) before evaluating the fifteen tails.

| Degree | Signed majority | One-shore Gaussian |
| ---: | ---: | ---: |
| 222,594 | | −83,862 |
| 222,595 | | 19,912 |
| 262,144 | −7,156,367,857 | 3,627,387,607 |
| 349,650 and 349,651 | −5,507 | |
| 349,652 | 126,620 | |

A shared neighbor can change the answer. Two opposite edges in a positive \(K_{2,2}\) have disjoint endpoints. When each right site votes to be opposite its incident roots, either row's critical probability is \(1/8\), but they never both fail. The four joint counts over roots and tie bits are \(12,2,2,0\). The reader rejects this collision when it occurs in both orientations. A second control with a collision on only one shore is accepted.

## Fixing the seeds and scoring the named word

Independently in each component, test both orientations and choose the valid one with the smaller maximum voted degree. Ties use received names. For a row in a partly fixed star, first condition its own root to have the false literal value. The remaining unknown votes at its endpoint have a fair binomial sum. Count its strict majority and add the relevant probability mass at a tie. Multiply by the probability of the root condition. Convolving these row probabilities in each bank gives the exact conditional optimized loss in either orientation. At the next seed choose the bit minimizing the sum of the two conditional means. At least one resulting orientation has cost at most the initial mean. The original native completion independently optimizes the pivot and assigns every named private bit at that cost. The reader tests both physical returns. These computations have polynomial bit complexity, including on a failed structural test. [Received-clause implementation](../experiments/one_shore_majorities_on_numbered_sat_stars.py) · [Native score identity](local-degree-transfer-for-five-row-source-loss.md)

There is also a deterministic simultaneous bound. Let \(m\) be the common initial mean and let \(I_z\) count the pivots reached by seed \(z\). A seed can change the optimized cost by at most one at each such pivot, since the neighborhood test gives it at most one row there. The two successors' conditional means in either orientation differ by at most \(I_z\), and their midpoint is the current mean. For \(f(t)=(t-m)_+^2\), the average of \(f(t+h), f(t-h)\) is at most \(f(t)+h^2\). Choose the successor minimizing the sum of these potentials for the two orientations. Its two final losses \(c_i\) obey
\[
 2\sum_{i=0}^1(c_i-m)_+^2\le \sum_z I_z^2.
\]
This ensures two strict words whenever \(m+\sqrt{\sum I_z^2/2}<45P/16\) for \(P\) pivots. At fixed bounded degrees on both shores, \(\sum I_z^2=O_D(P)\). The fixed positive per-pivot margin then gives simultaneous passage for all sufficiently large covered inputs. Similarly a fresh fair draw and its complement have exponentially small probability of beating a fixed linear excess in the regular case, by bounded differences. These statements price the specified law and the displayed discrepancy bound.

## The first two numbered files

A degree-six circulant uses \(X_i,Y_i\) for \(i\) modulo \(30q\), with edges \(X_iY_{i+a}\), \(0\le a<6\). For each \(a,b\) make one star with \(i=b+jq\), \(0\le j<30\), where \(0\le b<q\). Taking \(q\ge12\) separates the six consecutive root neighbors of all thirty voted sites. The exterior graph is connected and has four-cycles. The signed generator uses four positive-positive and four negative-negative exterior pairs in each bank. The growing family has a planted word using the stripe bits \(j\bmod 2\) on the left and \(\lfloor j/2\rfloor\bmod2\) on the right. On a designated bank, sign completion excludes the pair of false values for this word.

At \(q=12\), the strict cutoff is **202.5**. All reported words were rescored on each of the 41,040 bare and 54,000 decorated clauses. The Gaussian and random majority controls use specified single draws. Numerical and reversed independent orders fix their seeds by conditional expectation on these same files.

| Actual return | First loss | Complement loss |
| --- | ---: | ---: |
| Conditional signed majority | 49 | 48 |
| Fresh signed Gaussian | 134 | 150 |
| Fresh signed majority | 128 | 126 |
| Unsigned bipartition | 213 | 214 |
| Independent, numerical order | 61 | 61 |
| Independent, reverse order | 73 | 60 |
| Previous conflict bank | 159 | 139 |
| Full signed-fork reader, constant section | 288 | 288 |

The finite files already admit several passing alternatives. The degree comparison follows from the regular-graph laws for every signing. It uses the original threshold and the checks on shared vote roots. The nontrivial compact folded image separately places less than 1.695 percent of its row mass in wholly bipartite exterior components. General construction of a strict word for that image remains open. [Literal and endpoint checker](../experiments/check_one_shore_majorities_on_numbered_sat_stars.py) · [Unsigned mass on the genuine compact reduction](the-unsigned-exterior-cut-on-the-genuine-compact-sat-image.md)
