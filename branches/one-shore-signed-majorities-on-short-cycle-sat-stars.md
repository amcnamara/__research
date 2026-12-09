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

## A connected signed graph where every common Gaussian edge margin is too small

Fix even \(k\ge4\), put \(D=2^k\), and take any integer \(q\ge D\). There are two groups on each shore, with \(30q\) time coordinates in each group. A shift acts cyclically on the time coordinate. Write \(H=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)\), \(E_h=\operatorname{diag}(1,z^h)\), and use the matrix of real operators
\[
 W=\operatorname{diag}(1,-1)H E_1H E_2H\cdots E_{2^{k-2}}H .
\]
Here \(z\) is the cyclic shift. Each \(E_h\) is orthogonal and \(HH^\top=2I\), hence \(WW^\top=D I\). Expanding an entry gives one signed edge from \((\alpha,i)\) to \((\beta,i+d)\) for every \(\beta\in\{0,1\}\) and \(0\le d<D/2\). The binary digits \(t_1,\ldots,t_{k-1}\) of \(d\), low digit first, select the unique intermediate path. Its sign bit is
\[
 e=\alpha+\alpha t_1+\sum_{j=1}^{k-2}t_jt_{j+1}+t_{k-1}\beta\pmod2 .
\]
Thus \(W\) is the actual signed adjacency between the shores and every site has degree \(D\). The shifts zero and one connect all time coordinates, and the two left and two right groups at a single time already form a four-cycle. Evaluating the polynomial matrix at \(z=1\) gives \(2^{k/2}\operatorname{diag}(1,-1)\). The sum of its entries is zero, so exactly half the directed left-to-right edges of \(W\) have negative sign.

For each \(\alpha,\beta,d\) and \(0\le b<q\), give one pivot the thirty edges at \(i=b+jq\), \(0\le j<30\). The \(P=2Dq\) pivots partition the edges. On either shore the thirty neighbor sets occupy disjoint intervals of \(D/2\) consecutive times, including across the cyclic seam. This verifies the reader's local independence on the actual graph. The same statements hold in the smaller finite control below at \(D=16,q=12\), since \(q\ge D/2\).

For any unit vectors at all signed sites on the two shores, arrange them as the rows of \(U,V\). Their number on each shore is \(m=60q\). The Frobenius inequality gives
\[
 \sum_{xy} W_{xy}\langle U_x,V_y\rangle
 =\langle U,WV\rangle_F
 \le\|U\|_F\sqrt D\,\|V\|_F=m\sqrt D .
\]
A common transported inner-product lower bound on every edge is therefore at most \(D^{-1/2}\). The orthobasis one-shore Gaussian attains it exactly and has independent critical rows within each pivot. At \(D=262,144\) its excess over the strict threshold is more than \(0.0003627P\). Signed majority's advantage below threshold exceeds \(0.0007156P\). With \(q\) growing at this fixed \(D\), bounded differences makes a pass exponentially rare for a fresh orthobasis Gaussian word or its complement. This obstruction also applies to the earlier Gaussian certificate that requires every edge to clear a common correlation threshold and requires independent rows within each star. A Gaussian construction exploiting heterogeneous correlations or correlations between different rows has a separate certification problem. [Earlier direct covariance criterion](rounding-the-exterior-pairs-before-optimizing-thirty-pivot-rows.md) · [Cross-row correlations](gaussian-waves-between-different-rows-of-the-balanced-pivot.md)

### Literal signs and the previous reader

In a row let \(l\) be the false value of its left literal and set the false value on the right to \(1\oplus e\oplus l\). The requested spin product is then exactly the entry of \(W\). Use stripe bit \(j\bmod2\) at left time \(b+jq\) and its complement at right times with the same stripe index. At each pivot let the bank indexed by \(b\bmod2\) be the freely signed bank. In the other bank, if the planted exterior has the requested difference then both literal values of \(l\) are possible. If the difference disagrees, set \(l=1-(j\bmod2)\). This makes the left literal true. The planted left-right bit difference is constant at this pivot since \(b+d\) either crosses the stripe boundary at every one of its thirty edges or never crosses it. Thus the pivot can satisfy all rows of its freely signed bank and its other bank has no critical rows.

In each bank choose \(l=0\) at exactly as many positions as have odd \(j\). There are seven in the positive bank and eight in the negative bank. The only exchange of stripe indices below exchanges two odd indices. The constrained clean-bank choice above already has exactly this count. All other unspecified entries can fill the quota in either order. This matters for the actual comparators. In pivots with \(e=1\), either constant exterior costs exactly seven after optimizing the pivot, while a uniform bipartition costs zero. For \(e=0\) those costs exchange places. Since each pivot is monochromatic in \(e\) and each has thirty rows, both constant exteriors and both bipartitions cost exactly \(7P/2\). Each exceeds the original cutoff \(45P/16\).

Number the first two stars with \(\alpha=1,b=d=0,\beta=0,1\). Give their common left site at \(j=5\) opposite signs. This excludes every longer numbered block in the published signed-fork inverse. Within the single-star quotient the whole exterior is one connected component. It has no triangle marker, isolated pair marker or two-component omission links. Every exterior site cooccurs with at most \(59D\) other sites, out of \(120q\) in the component. Each missing-cooccurrence set therefore has at least \(120q-59D>120q/3\) elements. Three disjoint index classes cannot cover the scope, so the complete signed-domain inverse rejects. This inequality also holds at \(D=16,q=12\). The solitary divisor leaves the measured exterior names unchanged up to a signed relabeling. [Numbered block test](../experiments/numbering_and_sibling_pairs_on_both_native_sat_printers.py) · [Signed index test](../experiments/removing_copy_indices_from_complete_signed_stars.py)

The literal marks exclude the remaining global shortcuts on this same family. For the unique pivot \((\alpha,\beta,d,b)=(0,0,0,0)\) exchange \(j=1\) and \(j=15\) between its banks. Compare the four edges at \(b=d=0\) for each of the stripes \(j=0,1\). Each of the eight original parity equations uses a vertex of a four-cycle. Every exterior variable and every pivot appears evenly in their sum. The exterior sign parity is the same in corresponding rows of the two cycles, while exactly one of their pivot signs changes. This excludes simultaneous odd-literal parity.

The literal constructor contains two more elementary tests. Fix \(\beta=0\) and take a left pair of group names at the same time. For its four assignments \((x,w)=(0,0),(0,1),(1,0),(1,1)\), use shifts \(0,1,3,2\), respectively. Prescribe the left false values \(x,w\) on the two incident edges. Their right false values are opposite, since \(e_0\oplus e_1=1\oplus(d\bmod2)\) and \(d\bmod2=x\oplus w\). The four distinct right sites exclude all four left assignments from the binary clauses. Do this at \(b=0,j=0\) and \(b=1,j=15\) in the freely signed bank. Both choices of a fixed global pivot value now fail.

Even allowing variable pivots, testing the pivot literal together with just the left endpoint of every row gives an inconsistent binary system. Four different pivots at \(\alpha=1,b=3\), with \((\beta,d)\in\{0,1\}\times\{0,2\}\), each touch the same two left sites at \(j=4,16\). Prescribe the four possible pairs of false values there. The two rows at opposite pivot signs force contradictory values of the corresponding pivot for its indicated pair. The right projection has the same obstruction at common right intercept nine and \(j=6,18\), using \(\alpha=1,\beta=0,d=0,2,3,4\) and \(b=9-d\). These eight pivots have \(e=1\) and their edges stay in the same stripe, so the planted bits already have the requested difference at all these marks. The executable lists the 34 fixed literal signs and the constant-size bank completion. Each bank with freely fillable signs has at most four fixed positions, within both available sign quotas.

These exclusions leave the earlier full signed-fork entry returning \(7P/2\) on each orientation, while the majority constructor guarantees a strict word at every \(q\ge D=262,144\) and two at every sufficiently large \(q\). The actual registered reduction has a different exterior geometry and degree. The large-degree result uses the matrix identity and indexed clauses. The executable reads 96 large-degree templates plus all 34 fixed marks, and checks the full signed autocorrelation polynomial through \(D=256\). [Signed compiler and original two-printer comparison](../experiments/check_orthogonal_signed_edges_on_short_cycle_sat_stars.py)

### The degree-sixteen print

The finite control has 384 pivots and an original strict cutoff of **1,080**. The following costs pair each actual returned word with its reoptimized exterior complement. The bare file contains 218,880 named clauses and the decorated file contains 288,000. Their SHA-256 prefixes are 12de024b74c9 and 6844ed119564.

| Acquired exterior | First loss | Complement loss |
| --- | ---: | ---: |
| Conditional signed majority | 313 | 321 |
| Fresh signed Gaussian | 853 | 887 |
| Best pair among 64 signed Gaussian draws across both shores | 828 | 862 |
| Fresh signed majority | 802 | 811 |
| Independent, numerical order | 368 | 491 |
| Independent, reverse order | 430 | 395 |
| Previous conflict bank | 769 | 660 |
| Constant exterior, unsigned bipartition and complete signed-fork reader | 1,344 | 1,344 |

The best-of-64 control selects by the larger original cost and then by the sum. On the degree-six files above it gives 128 and 130. Both independent orders, the conflict bank and the signed Gaussian also pass the degree-sixteen files. The exponentially small fresh Gaussian passage bound concerns the degree-262,144 sequence at growing \(q\). [Scoring loop, prescribed signs and complete named outputs](../experiments/check_orthogonal_signed_edges_on_short_cycle_sat_stars.py)
