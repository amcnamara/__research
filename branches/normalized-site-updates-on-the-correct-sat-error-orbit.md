# Normalized site updates on the correct SAT error orbit

There are connected signed star sources with 60 exterior sites per star and the registered exterior degree 3,571,320 on which local equilibrium checks miss a wrong included-row decision. Apply the actual offline restriction to these sources. With probability tending to one along a growing family, a single altered hot prior on genuine site words gives a temperature-grid mean more than 0.0032 above the true one. At every common temperature even moves of up to a thousandth of the sites have exponentially small normalized forward/reverse discrepancy. Both native printers realize the stars. The construction specifies the source directly. Its probability as an output of the folded SAT compiler remains open. [Included-row decision](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md) · [Correct syndromes and integer hot priors](checking-the-true-syndrome-and-the-hot-weights-of-the-retained-sat-rows.md)

## What the update measures

Write \(L(x)=|Ax+h|\) for the misses of the \(m\) retained rows on \(N\) named bits, \(B=\log 256\), and \(\pi_\beta(x)\propto e^{-\beta L(x)}\). Let \(a(x)\ge0\) have total \(2^N\), and \(\nu_\beta(x)=a(x)e^{-\beta L(x)}/Z_a(\beta)\), where \(Z_a\) is the unnormalized sum. For any marked reversible update with mark \(i\), suppose its genuine flow \(G_i(x,y)=e^{-\beta L(x)}K_i(x,y)\) is symmetric, with \(\sum_{i,y}K_i(x,y)=1\). The mark can specify the selected site or block. Start at \(X\sim\nu_\beta\) and generate the true update. The total variation between the law of \((i,X,Y)\) and that of \((i,Y,X)\) is exactly
\[
 R_\beta=\frac{1}{2Z_a(\beta)}
             \sum_{i,x,y}G_i(x,y)|a(x)-a(y)|.
\]
This follows by subtracting the two probabilities on each outcome. For a uniform single-site Metropolis proposal, an accepted flip contributes \(e^{-\beta\max(L(x),L(y))}/N\) to the unnormalized genuine flow. The decision uses only the retained rows incident to that site. A heat-bath flip gives between half and all of this flow. Stays contribute zero. A known multiplicity function gives an attaining bounded statistic by comparing \(a(X)\) with \(a(Y)\). With only samples, every bounded comparison of the two orientations still has advantage at most \(R_\beta\) in acceptance probability.

## A sparse restriction with two estimates on its Hamming layers

Take \(N\) divisible by 25, \(P=59522N\) stars and \(D=60P/N\) slots per site. Pair all star slots uniformly to all site slots. Select \(M=26N/25\) stars without replacement and delete each selected star touching a site of selected degree above 128. For the moment set \(h=0\). With probability tending to one in the configuration model the following facts hold, where \(d(x)=\min(|x|,N-|x|)\).

1. Fewer than \(10^{-5}N\) selected rows are deleted.
2. The **unnormalized** sum of \(256^{-|Ax|}\) over \(d(x)\ge .001N\) is at most \(e^{-.0205N}\).
3. All words with \(.0089N\le d(x)\le .0111N\) have \(|Ax|\ge .15N\).

To see the first assertion before conditioning on simplicity, charge a selected slot if at least 128 *other* selected slots have its label. The other sample is hypergeometric. Its exponential moment at 2 is at most \(e^{62.5}\), by expanding \(2^H=(1+1)^H\) into subset indicators. The expected charged fraction of rows is at most \(60e^{62.5}2^{-128}<10^{-9}\). Expose the first \(60M\) entries of a uniform permutation of the site slots. Two conditional continuations at one exposure couple by a transposition. The change of at most two affected degrees at the threshold, and of two rows themselves, changes the number deleted by at most 260. The bounded-differences martingale bound gives exponential concentration at the stated fixed excess. On a simple pairing this is the registered pruning rule.

For a fixed word with \(d(x)=\alpha N\), complement it if needed. Its slot indicators have the law of independent Bernoulli \(\alpha\) bits conditioned on their global total in all \(60P\) slots. This total is a binomial mode, with probability at least \(1/(60P+1)\). Before conditioning, the \(M\) selected row errors are independent with probability \(p(\alpha)=[1-(1-2\alpha)^{60}]/2\). For each interval \([l,u]\) in the following table, the expected raw endpoint sum on a single layer, divided by \(2(60P+1)\), is at most the exponential of \(N\) times
\[
 H(u)+1.04\log(1-(255/256)p(l)).
\]
Here \(H\) is binary entropy in nats and the 2 counts the complementary layer. The table uses outward upper bounds. Using the smaller argument \(62l/62.4\) in \(p\) also gives each bound.

| \(l\) | \(u\) | Upper exponent |
|---:|---:|---:|
| .001 | .002 | −.045 |
| .002 | .005 | −.084 |
| .005 | .01 | −.208 |
| .01 | .025 | −.329 |
| .025 | .05 | −.470 |
| .05 | .1 | −.389 |
| .1 | .5 | −.0236 |

Sum over at most \(N+1\) layers and apply Markov at \(e^{-.021N}\). Deletion grows every weight by at most \(256^{.00001N}\), proving item 2. On the collar, the lower-tail binomial exponent at failure fraction .16 is at least \(1.04D_{\rm KL}(.16\Vert p(.0089))>.075\) per site. There are at most \(2(N+1)e^{NH(.0111)}\) words there and \(H(.0111)<.0611\). Thus every such word has more than \(.16M\) raw misses with exponentially high probability. Pruning proves item 3.

The full incidence graph can be simple and connected. For bounded prescribed degrees the probability of a simple bipartite pairing tends to a positive constant, by the sparse binary-matrix enumeration theorem applied to row degrees 60 and column degrees \(D\). Dividing its count by the configuration count gives \(\exp[-59(D-1)/2+o(1)]\). All limits here are at fixed \(D\). Connectedness follows directly. A component with \(s\le N/2\) site vertices must occupy \(t=Ds/60\) entire rows. For fixed site and row sets its probability is \(1/\binom{60P}{Ds}\). Summing over their choices gives at most \((eN/s)^s(eP/t)^t(s/N)^{60t}\), which sums to \(o(1)\) by splitting at \(\sqrt N\). Every disconnected graph has such a component. Also every set of \(j\le N^{4/5}\) full rows meets more than \(57.5j\) distinct sites with high probability. Take \(s=\lfloor57.5j\rfloor\). The union bound is \(\binom Pj\binom Ns(s/N)^{60j}\le[C_D(j/N)^{1.5}]^j\). Its sum tends to zero. In particular rows have distinct scopes and every such set has more than \(55j\) sites used just once. These properties persist on retaining rows. Averaging over configuration-model graphs conditioned on simple connected scopes gives a sequence of fixed full graphs for which the good restriction has probability tending to one. [Greenhill, McKay and Wang, JCTA 113 (2006), Theorem 1.3](https://users.cecs.anu.edu.au/~bdm/papers/irregular.pdf)

## Normalizing inside the surviving phase

Fix a retained matrix satisfying the three assertions. Let \(K=\ker A\). Item 2 places every kernel point at distance less than \(.001N\) from zero or all ones, so \(|K|\le e^{.008N}\) for large \(N\). Put \(U=K+\{x:|x|\le\lfloor .01N\rfloor\}\) and \(O=U^c\). Then \(|U|\le e^{.065N}\). For \(Z_O=\sum_O e^{-\beta L}\) we need a lower bound *on this particular side* at every temperature.

First, the uniform mean of \(L\) on the full cube is \(m/2\). Jensen on \(O\) gives \(Z_O\ge .99\,2^N e^{-.521\beta N}\). Second, the rank \(r\ge N-.008N/\log2>.988N\). On \(r\) independent rows prescribe \(\lfloor .02N\rfloor\) errors. At least \(\binom{r}{\lfloor .02N\rfloor}>e^{.075N}\) distinct words are available, since \(\binom rk\ge(r/k)^k\). Some word lies in \(O\), with total loss at most \(.02N+m-r<.073N\). Hence \(Z_O\ge e^{-.073\beta N}\).

Suppose \(x\in O\) lies within \(\lfloor .001N\rfloor\) flips of \(U\). Some \(k\in K\) then has \(.0089N\le |x+k|\le .0111N\). Its loss equals that of \(x\), at least \(.15N\). The entire collar has size at most \(e^{.070N}\). Under the Gibbs measure restricted to \(O\) its mass is bounded by
\[
 \frac{\exp[(.070-.15\beta)N]}
      {\max(.99\exp[(\log2-.521\beta)N],\exp[-.073\beta N])}
 \ \le\ e^{-.044N}.
\]
Use the first denominator through \(\beta=1.5\) and the second thereafter, for large \(N\). This estimate uses the phase-specific denominator even after the planted words have been removed. A small collar probability in the unrestricted Gibbs law alone would not give the assertion. The earlier ternary XOR barrier used a denominator on the full law for a different sampling question. [Native XOR tempering](tempering-the-signed-native-xor-loss.md)

## Restoring all the hot calibrations

Draw \(k=\lfloor N/100000\rfloor\) independent uniform site words, let \(V\) be their span, and independently draw one more uniform word \(b\). Write \(T=U+V\). With probability tending to one \(T\cap(T+b)=\varnothing\), since \(b\) must otherwise lie in \(K+V\) plus a radius-\(.02N\) ball. Put
\[
 a(x)=1-{\bf1}_T(x)+{\bf1}_{T+b}(x).
\]
The multiplicities belong to \(\{0,1,2\}\), total \(2^N\), and are constant on kernel fibers. Their hot variation distance from uniform is \(|T|/2^N\le e^{-.62N}\). On every jointly specified set of \(t=\lfloor N/10^8\rfloor\) or fewer named sites and errors, each coset of \(K+V\) projects uniformly to the full attainable hot image. Indeed failure requires some nonzero linear combination of at most \(t\) among \(N+m\) forms to vanish on all the draws. The union probability is at most \(2^{-k}\sum_{j\le t}\binom{N+m}j=o(1)\). The prior edits entire cosets, so every such window is exactly calibrated. The signed errors always satisfy every genuine syndrome constraint. Arbitrary heterogeneous tilts on the fixed prior give integer counting polynomials, including exact calibration on faces supported together with their tested observables on at most \(t\) coordinates.

Let \(U^+=K+\{x:|x|\le\lfloor .0111N\rfloor\}\), of size at most \(e^{.070N}\). For a fixed \(\beta\) consider the conditional Gibbs measure on \(O\). Each nonempty formal sum of the \(k\) random words is uniform. The same holds for \(b\) plus any formal sum. The expected measure of the union of all translates of \(U^+\) by these two lists is at most \(2^{k+1}e^{.070N}/2^N\). Thus there is one choice for which this measure is at most \(e^{-.54N}\) **simultaneously for all** \(0\le\beta\le B\). Apply Markov first at a mesh of width \(1/N\), with threshold \(e^{-.55N}\). Changing \(\beta\) by \(1/N\) changes an event probability under this fixed conditioned measure by at most \(e^{2m/N}\). All required high-probability events can be intersected.

On \(O\) these extra translates contain every edit to the baseline weight 1 and all sites within \(\lfloor .001N\rfloor\) flips of such translated holes or doubles. Inside \(U\) the prior is zero. Consequently \(Z_a\ge(1-e^{-.54N})Z_O\). For a reversible marked kernel of this move radius, a directed edge with unequal \(a\) has its higher-weight endpoint in the baseline collar or the extra translates. Sum its outgoing mass at that endpoint in the expression for \(R_\beta\), charging at most twice the corresponding Gibbs weight on \(O\). This gives \(R_\beta\le e^{-.04N}\) for large \(N\), uniformly over all temperatures and kernels in the class. Any bounded sample-only test of the orientation has at most this advantage per record. Independent fresh trials, including adaptive choices of temperature and reversible kernels, need \(e^{\Omega(N)}\) records for a constant distinction between the two orientation experiments, by sequential coupling. The candidate's site words are supplied in this test. Direct use of the entire signed input for SAT decision is a different experiment.

The same bound, up to a size-independent factor, applies to comparing one translated hot prior after cold normalization. Fix a site \(i\), write \(y=x+e_i\), and put \(Q_i(x)=e^{\beta(L(y)-L(x))}\nu_\beta(y)\). Then
\[
 \tfrac12\|Q_i-\nu_\beta\|_1
 =\frac{\sum_x e^{-\beta L(x)}|a(y)-a(x)|}{2Z_a}
 \le 256^{d_i}R_\beta^{(i)},
\]
where \(R_\beta^{(i)}\) uses the genuine Metropolis move at this fixed site. Writing \(q_i=\sum_x Q_i(x)\), both \(|q_i-1|\) and \(\operatorname{TV}(Q_i/q_i,\nu_\beta)\) are at most \(2\cdot256^{d_i}R_\beta^{(i)}\). The triangle inequality gives the latter since normalization changes the \(L^1\) norm by precisely the mass error. A single exponential-work observation lies in \([256^{-d_i},256^{d_i}]\) and uses only incident rows. At degree at most 128 this rescaling preserves the exponential obstruction. Macroscopic translations of an entire supplied hot prior have a separate access model.

At \(\beta=B\), every supported word has \(d(x)\ge .001N\), since both zero and all ones belong to \(K\). Thus \(Z_a(B)\le2e^{-.0205N}<e^{-.020N}\), while the true unnormalized sum is at least one. Since both hot sums are \(2^N\), integration of the mean failure gives
\[
 F_a-F_\pi\ge \frac{.020N}{Bm}>.00346.
\]
The true risk is at most \(N/(8m)\), and the altered risk exceeds .1236. Both hot means are \(1/2\), and both mean risks decrease with \(\beta\). Using the same 4,096 public temperatures costs at most \(1/4096\) in their difference. Changing at most \(10^{-6}m\) signs changes each integrated risk by at most \(10^{-6}\), and multiplies each normalized collar bound by at most \(\exp(2B\,10^{-6}m)\). After such changes the grid gap is still above .0032 and the orientation TV is at most \(e^{-.039N}\). Site gauges translate the whole construction.

## Balanced literal signs on both full native printers

On the connected full incidence graph take an Euler tour. Passing through a site pairs two of its slots. Keep the successive star occurrences, obtaining a directed tour on the stars with indegree and outdegree 30. Each directed edge uses one such site pair. Declare the receiving slot negative and the sending one positive. Every site has exactly \(D/2\) occurrences of each sign.

Mark one occurrence of each star where odd indegree is desired. Use all stars or all except two. Their number is even, since \(P=59522N\). Pair successive marks along the cyclic tour, starting at any mark, and reverse the disjoint intervening stretches. Each marked star now has indegree 29 or 31. Each unmarked star retains 30, and every site stays balanced. Pair as many opposite exterior literals as possible within each star. With odd indegree precisely one equal pair remains. Give fifteen of the thirty resulting ternary clauses each pivot sign. In the all-ones exterior word all opposite pairs already satisfy their clauses. The possible single both-negative pair is covered by its pivot. Thus the original source has a perfect Boolean word, and the named private controls give zero losses on either native printer. In the received all-odd reduction the row target is \(1+(60-2d_-)/2\bmod 2\) when the star has \(d_-\) negative exterior slots. It is zero on the odd stars, one on the even ones. One may choose the two even stars so their target is outside the full exterior image, since the weight-two vectors span the even subspace of dimension \(P-1>N\). This gives genuine frustration with at most two misses on the retained matrix. For large \(N\) the signed robustness above applies at every successful restriction. [Received signed-row convention](one-withheld-cold-parity-on-a-stream-of-signed-sat-equations.md) · [Literal native realization](../experiments/check_short_pair_products_on_signed_star_syndromes.py)

## A sample-only comparison with a verifiable time bound

On any received signed matrix let \(K_\beta\) be lazy uniform-site Metropolis and put \(f=L/m\). A sufficient hypothesis, at one common integer horizon \(t\), is
\[
 \mathbb E_\beta\left|(\nu_\beta K_\beta^t-\pi_\beta)f\right|\le\eta .
\]
Take the temperature law used by the decision. If the candidate's mean risk is wrong by \(\Delta>\eta\), its forward/reverse joint TV averaged over that law is at least \((\Delta-\eta)/t\). This follows from telescoping against the bounded test \(g_\beta=t^{-1}\sum_{j=0}^{t-1}K_\beta^j f\). The forward and reversed expectations of the test on the first endpoint differ by \(\nu_\beta(I-K_\beta)g_\beta\). At least a \((\Delta-\eta)/(2t)\) fraction of the sampled site/temperature pairs therefore have conditional orientation TV at least \((\Delta-\eta)/(2t)\).

To measure the difference, use one supplied candidate word, record its genuine marked update, choose \(j\) uniformly in \(0,\ldots,t-1\), and run \(j\) independent genuine updates from each endpoint. Subtract the two final failure bits on the same uniformly sampled row. This bounded signed score has mean equal to the averaged telescoping difference. On a genuine Gibbs candidate it has mean zero. With \(\eta\le\Delta/2\), \(O(t^2\Delta^{-2}\log(1/\xi))\) independent candidate words and at most \(2t\) updates per trial detect the discrepancy at confidence \(1-\xi\). Each update reads at most 128 incident row signs and their named parity bits. At the dyadic grid weights the acceptance coins are exact rational coins. Alternatively comparing the risk before and after all \(t\) steps costs \(O(\Delta^{-2}\log(1/\xi))\) words and \(t\) moves per word for the accumulated change. A continuous risk separation of .0024 for two fixed priors with calibrated half hot mean gives a grid separation of at least \(.0024-1/4096\).

One sufficient mixing certificate is an ordering in which every prefix cuts at most \(c\) retained scopes into two nonempty parts. It is verified by counting the first and last position in each row. For maximum occurrence \(d\), the spectral gap of the lazy kernel at every \(\beta\in[0,B]\) is at least
\[
 [2N^2\exp(B(2c+d))]^{-1}.
\]
For the path from \(x\) to \(y\), replace differing sites in the proposed order. Given an oriented edge departing from \(z\) and the complementary splice \(v\) across the prefix before this site, one recovers \(x,y\). Scopes outside the cut have the same summed losses on \((z,v)\) and \((x,y)\), and the other \(c\) scopes cost at most two each. Hence \(\sum_{x,y:\,e\text{ used}}\pi(x)\pi(y)\le e^{2Bc}\pi(z)\). The oriented edge has capacity at least \(e^{-Bd}\pi(z)/(2N)\). Expand \(\operatorname{Var}_\pi f=\tfrac12\sum_{x,y}\pi(x)\pi(y)(f(x)-f(y))^2\) along each path and use Cauchy–Schwarz with length at most \(N\). This gives the displayed Poincaré bound. The argument uses the established canonical-path comparison. [Sinclair, Combinatorics, Probability and Computing 1 (1992)](https://people.eecs.berkeley.edu/~sinclair/flow.pdf)

Laziness makes the spectrum nonnegative. The stationary minimum is at least \(2^{-N}256^{-m}\). Applying the gap to the centered initial density in \(L^2(\pi)\) and then Cauchy–Schwarz gives TV at time \(t\) at most \(\tfrac12\pi_{\min}^{-1/2}e^{-\mathrm{gap}\,t}\). For \(c=O(\log N)\) and the registered degree cap this gives a polynomial, input-checkable horizon, including on connected matrices. A fast horizon for the loss alone would also suffice. An ordering or loss-mixing bound of this strength on every genuine folded instance remains open. [Exact-coin site updates, width certificate and sample-only trial](../experiments/auditing_normalized_site_updates_on_signed_sat_rows.py)

## Finite verification

The four-cell example in the parent audit is detectable. On its exact 4,096 quotient words the marked Metropolis orientation TV is \(1327/8192\) at weight 1, \(0.19171036\ldots\) at \(1/2\), and \(0.31213862\ldots\) at \(1/256\). Selecting one of the sixteen cell spins uniformly implements the same marginal as selecting one of its equally sized thirty-bit parity bundles by a uniform named-site update. The checker compares both directions on 196,608 proposals, bounds all seven growing endpoint exponents with rational log intervals, checks 432 block heat-bath comparisons and 72 exact telescoping expectations, and enumerates 13,824 canonical-path splices. A 100-site, 104-star balanced-sign fixture recovers every gauged parity scope and sign from each shuffled printer. Full private completion scores zero on its 59,280 and 78,000 microscopic clauses. The finite printer uses the exact retention density and degree cap. The asymptotic proof uses the full original exterior degree before offline sampling. [Independent checker](../experiments/check_normalized_site_updates_on_the_true_sat_orbit.py)
