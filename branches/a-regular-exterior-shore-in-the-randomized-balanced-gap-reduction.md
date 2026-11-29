# A regular exterior shore in the randomized balanced gap reduction

There is a one-sided randomized polynomial-time reduction from SAT to connected signed ordinary triples with 15 positive and 15 negative rows at each pivot and **exactly 29,236,594 occurrences at every exterior variable**. The incidence girth of the ordinary triples is \(\Omega(\log(s+2))\), where \(s\) is their number. Each pivot has 60 distinct exterior variables. On a YES input every output has a perfect word with fewer than \(2^{-50}s\) even-parity literal triples, all on the inactive pivot sides. On a NO input the minimum loss exceeds \((3/32+1.4980\cdot10^{-12})s\) with probability at least \(13/16\). A simpler version at degree \(2^{27}=134,217,728\) gives a larger margin of \(0.0000047116s\). The reduction also works for the two full native printers with the original \(3s/32\) cutoff. Its large constants are fixed independently of the SAT input.

For NO loss approaching the extremal fraction \(\mu=h_{15}(1/4)\), exterior degree of order \(\epsilon^{-2}\) is necessary and sufficient to reach \(\mu-\epsilon\) on growing-girth families under this randomized reduction. The available leading coefficients range from \(0.0211223\ldots\) in the necessary bound to \(\log 2\) in the sufficient bound. At the fixed verifier threshold the earlier all-signing constructor works through degree 890,378 for sufficiently large girth. These results leave an interval of degrees and the general input-only constructor open. [Exterior Gaussian upper bound on loss](rounding-the-exterior-pairs-before-optimizing-thirty-pivot-rows.md)

## Preserve every coherent word and price every other word

Start with the nonempty pure connected source of \(P_0\) pivots. A star \(e\) has an ordered list of 60 distinct signed exterior names. Its loss \(F_e\) is the smaller of the two counts of critical exterior pairs on its 15-row sides. The expression gives the true old loss minimized over the pivot. Every NO word loses at least \((\mu-77\eta)30P_0\) for \(\eta=2^{-25}\). The relative inner-test weights give the stated honest YES word. Both facts hold with arbitrarily smaller fixed error parameters. The reduction can supply the designation and all construction data. [Complete balanced reduction](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md) · [Connected pure source and reverse decoder](growing-incidence-girth-at-the-hard-repair-shore.md) · [Honest inactive errors](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

Fix an even integer \(D\) and a multiple \(L\) of \(D\). Make \(L\) copies of every whole star, each with a fresh pivot. Write \(P=LP_0\). An exterior name \(v\) with \(d_v\) occurrences receives \(Ld_v/D\) clones, each with \(D\) labeled sockets. Take a uniform bijection from the \(Ld_v\) occurrences to those sockets, independently at each \(v\). There are \(60P/D\) exterior bits. Copying every old bit to its clones and the original pivot to its new copies repeats the entire literal truth vector exactly \(L\) times in labeled copies. This includes every inactive parity error.

For a fixed arbitrary clone word \(x\), write \(p_v\) for the fraction of its \(v\)-clones equal to one. The 60 positions of each star come from different old names, so their bits are independent with those respective means. If \(X_x\) is the sum of the optimized star losses, its mean is
\[
 {\mathbb E}X_x=L\sum_e {\mathbb E}_{z\sim\prod_v{\rm Bern}(p_v)}F_e(z).
\]
This is at least \(30P\) times the original minimum loss fraction. It also gives an effective inverse for this particular \(x\). Conditional expectation, using the two Poisson-binomial tails within each star, produces a base word with loss at most the product mean. The needed rational probabilities have polynomial bit length.

In each cloud reveal the occurrence positions occupied by its minority **bit value** one at a time, in a uniformly random order, breaking a tie in favor of zero. The other positions are determined. There are at most \(30P\) such revelations. Two allowed positions for the next reveal give completions in bijection by a transposition. At most two old rows exchange one exterior bit each. Changing a bit in one row changes its star's optimized loss by at most one. Thus the conditional expectations given the next choice lie in an interval of width at most two, including when signs differ. The conditional Hoeffding bound uses that interval width. At additive normalized error \(a>0\) it gives the simultaneous event
\[
 \Pr\{\exists x:\ X_x<{\mathbb E}X_x-30Pa\}
 \le 2^{60P/D}\exp\!\left(-\frac{2(30Pa)^2}{30P\cdot 2^2}\right)
 =\exp[-P(15a^2-60\log(2)/D)].
\]
The statement includes words selected after seeing the entire signed lift.

The cloning and inverse rounding have a precedent in Aleksa Stanković's published reduction. Theorem 3 gives a randomized approximation transfer for general Max-CSP at regular degree \(O(\log(1/\delta)/\delta^2)\). Here placing sockets without replacement realizes the prescribed exterior degree initially. The minority exposure prices additive optimized old loss. The operations below keep every signed row of each pivot and enforce a girth bound. [Stanković, *Information Processing Letters* (2022)](https://doi.org/10.1016/j.ipl.2022.106244) · [Theorems 3 and 10, arXiv version](https://arxiv.org/pdf/2004.08374)

## Remove short cycles at fixed degree

Use the bipartite graph of lifted stars and exterior clones. Its maximum degree is \(\Delta=\max(60,D)\). It is simple because a base star meets each type at most once. Take \(g=\max(4,\lfloor\log_\Delta(L)/8\rfloor)\). Let \(N\) count its simple cycles of length at most \(g\). Starting at a specified star, a walk is described by its length and the port number chosen at each step. All lengths through \(g\) give at most \(2\Delta^g\) choices. Expose only the pairings along the chosen walk. For a candidate simple cycle the final untraversed port has a uniform partner among at least \(L-g\) sockets or occurrences of its type. At most \(\Delta\) close the walk at its start. Every simple cycle has such a description. For \(L\ge2g\),
\[
 {\mathbb E}N\le\frac{2P\Delta^{g+1}}{L-g}\le4P_0\Delta^{g+1}.
\]

Choose a repair fraction \(\tau>0\). Take \(L\ge(P_0+1)^4\), doubling a multiple of \(D\) until all of the following hold. Write \(M=\min(\lfloor\tau P\rfloor,\lfloor L/(4g)\rfloor)\).

* \(L\ge2g\), \(16\Delta^{g+3}<L\), and \(64P_0\Delta^{g+1}\le M\).
* \(P(15a^2-60\log(2)/D)\ge4\). A rational upper bound for \(\log 2\) suffices.

These tests have a solution polynomial in \(P_0\) at fixed parameters with \(Da^2>4\log2\). Indeed, for large \(L\), \(\Delta^g\le L^{1/8}\) and \(P_0\le L^{1/4}\), so the cycle bound is \(O_\Delta(L^{3/8})\). Markov's inequality gives \(\Pr(N>M)\le1/16\).

For an edge \(ax\) on a short cycle, with star \(a\) and clone \(x\) of type \(v\), choose a second edge \(by\) of the same type. Require both its endpoints to be farther than \(g\) from \(\{a,x\}\), and require \(by\) to belong to no short cycle. At most \(gN\) edges lie on short cycles. Fewer than \(4\Delta^{g+3}\) edges meet the two forbidden balls. There are at least \(L\) edges of this type. The choice exists as long as \(N\le M\). Replace \(ax,by\) by \(ay,bx\). A cycle using just one new edge must traverse an old path between the distant endpoint sets. If it uses both, its two remaining paths either cross those distant sets or include an old path from \(b\) to \(y\) avoiding their removed edge. That path has length at least \(g\). Thus no new short cycle appears, and at least one disappears. Breadth-first searches find a suitable pair or certify that this repair attempt failed. At most \(M\) switches suffice on the good event.

Every vertex has positive even degree. Each edge lies on a cycle in its component. If two components have occurrences of the same base exterior name, switch one such edge from each. Removing them keeps both components connected. Adding the crossed edges merges the components. A cycle through the join uses both new edges and the detours between the endpoints of the two original edges, so it has length greater than \(g\). The graph of components linked by common types is connected. Otherwise the types partition with no link, and every copy of a base star meets all of its old types on the same side, contrary to connectedness of the base. Every component contains at least \(D\) distinct stars at any one of its clones. Fewer than \(P/D\) switches therefore complete the join.

Each switch preserves the degree of every clone, the signs of all ports, and each coherently copied word. It can lower the loss at any other word by at most two. In the expanded ordinary incidence graph, each star is replaced by the tree consisting of its pivot and its 30 clause vertices. A simple incidence cycle uses exterior edges. Contracting the private trees leaves a nonempty closed trail of distinct surviving edges, so the old cycle length exceeds \(g\). Since \(s=30P_0L\) and \(P_0\le L^{1/4}\), this gives logarithmic incidence girth. The native printers have their own internal four-cycles.

## The reduction, its inverse and the degree scale

Use a Fisher–Yates shuffle of the labeled sockets. Cap fair-bit rejection for each of at most \(60P\) range draws after \(\lceil\log_2(16\cdot60P)\rceil+1\) trials. The chance of any failed draw is at most \(1/16\), by coupling to the unrestricted shuffle. On this failure, or on detectable failure of the cycle budget or partner search, return a fixed connected regular YES instance. For an explicit one let \(n\) be the least multiple of 30 at least \(D\), take two shores \(\mathbb Z_n\), and use the \(D\) distinct cyclic matchings with shifts \(0,\ldots,D-1\). Group each matching consecutively into 30-edge stars with balanced pivot signs. Each star meets 60 distinct exterior sites, each exterior has degree \(D\), the shifts 0 and 1 connect the graph, and distinct pairs of old sites share at most one clause. At the all-zero old word take the first exterior literal positive and the other with sign making the literal triple odd. This gives a perfect word. The fallback has fixed size at fixed \(D\), so a smaller positive constant in the logarithmic girth bound includes it. All operations take worst-case polynomial time in the base input at fixed parameters.

With probability at least \(13/16\), the shuffle finishes and the two mathematical good events hold. For every final word with old loss fraction \(b\), the base decoder returns a word of fraction at most
\[
 b+a+\tau/15+1/(15D).
\]
In particular, choose \(D=2^{27}\), \(a=147/10^6\), and \(\tau=\eta=2^{-25}\). Using \(\log 2<0.694\), the uniform tail coefficient exceeds \(1.3892\cdot10^{-8}\). The certified strict NO margin above \(3/32\) is
\[
 \mu-77\eta-a-\tau/15-1/(15D)-3/32
 =0.00000471163580338908\ldots .
\]
The earlier pure-source reverse inequalities give \(h_{15}(\bar c)\le b+a+\tau/15+1/(15D)+10\eta\) for a pass, where \(\bar c\) is the old weighted critical mean. The bound includes selecting a cheapest copy per connected component, two previous product-rounding stages, and the integer weights. At \(b<3/32\) its right side is less than \(h_{15}(1/4-2^{-17})\). Thus \(\bar c/2+32\eta<1/8-4\eta\), enough to pay for the original trimming. The decoder uses the base and construction map as in the predecessor. The exact old-to-native loss comparison extends both the perfect word and the far-NO bound to the complete bare and decorated inputs. [Pure reverse inequalities](growing-incidence-girth-at-the-hard-repair-shore.md#a-passing-word-also-decodes-backwards) · [Native loss transfer](local-degree-transfer-for-five-row-source-loss.md)

For any small fixed \(\epsilon>0\), take the base and repair errors \(O(\epsilon^{3/2})\) with sufficiently small coefficients, \(a=(1-\sqrt\epsilon)\epsilon\), and the next even degree above \(4\log(2)(1+\sqrt\epsilon)/a^2\). Rational choices with smaller-order perturbations give the same limit. The join charge \(1/(15D)\) is \(O(\epsilon^2)\). Thus the minimum obtainable NO fraction is at least \(\mu-\epsilon\) on the good event, with \(\limsup_{\epsilon\downarrow0}\epsilon^2D\le4\log2\). The earlier radial exterior constructor shows every growing-girth family with such a NO fraction must have \(\liminf_{\epsilon\downarrow0}\epsilon^2D\ge(h'_{15}(1/4)/\pi)^2\). The explicit degree \(2^{27}\) is for the verifier threshold and the displayed margin. [Necessary exterior degree](rounding-the-exterior-pairs-before-optimizing-thirty-pivot-rows.md)

If a bounded-error polynomial-time quantum algorithm outputs a strictly passing word on every reduced YES input, amplify its success, then run the original verifier. On SAT inputs completeness can exceed \(2/3\), and on unsatisfiable inputs false acceptance is at most \(3/16\). The supplied reduction randomness is classical and can be used inside BQP. Such a constructor would therefore put SAT in BQP and give \(P=NP\) under the external premise \(P=\mathrm{BQP}\). Constructing it remains open.

The checker exhausts 1,296 four-type placements and all 256 clone words, records all 1,280 conditional exposure ranges on a mixed-sign example, and attains width two. On three regular lifts 21 switches remove every cycle of length at most six. On a connected 7,320-clause output, a coherent word loses zero and an independently chosen exterior loses 681 after optimizing its pivots. The two original five-row printers reproduce these losses in 644,160 microscopic row evaluations after gauge and name changes. These are finite tests of the operations. The stated degree and asymptotic soundness use the inequalities above. [Regular lift and row generator](../experiments/regular_socket_lifts_of_balanced_pivot_rows.py) · [Reproducible checks](../experiments/check_regular_socket_lifts_of_balanced_pivot_rows.py)

## Match positive and negative occurrences separately

Let a type \(v\) have \(K=Ld_v/D\) clones and \(S_+=Ld_v^+\) positive ports. Give each clone \(i\) either \(\lfloor S_+/K\rfloor\) or \(\lceil S_+/K\rceil\) positive sockets, using the larger count on the first \(S_+\bmod K\) clones. Its other sockets are negative. Match the two groups separately. This preserves both total degrees and all coherent literal truth vectors.

For an arbitrary clone word \(x\), the positive and negative occurrences may now have different mean bits. Let \(p\) be the unweighted clone mean, \(p_\sigma\) the socket-weighted mean at sign \(\sigma\), and \(S_\sigma\) the size of that sign group. Omit empty groups. In the positive quota write \(q_i=\lfloor S_+/K\rfloor+h_i\). The two signed discrepancies \(S_\sigma(p_\sigma-p)\) sum to zero and the positive one equals \(K\operatorname{Cov}_i(h_i,x_i)\). The covariance of two zero-one variables under the uniform clone index has magnitude at most \(1/4\). Thus
\[
 \sum_\sigma S_\sigma|p_\sigma-p|\le K/2 .
\]
Independence between different base names within a star is preserved. Replacing every sign-specific bit mean by \(p\) via independent monotone couplings costs at most the sum of the absolute changes, because each coordinate changes optimized loss by at most one. Summing \(K/2\) over types and dividing by \(30P\) charges at most \(1/D\). The original product decoder using the unweighted means still applies.

Now reveal minority positions separately in each **signed** group. Exchanging two placements at the same sign moves one literal from false to true and the other from true to false. At any values of the other ports, optimizing its pivot makes each star cost nonincreasing in the truth of that literal. Its change is zero or one in the appropriate direction. The sum therefore changes by at most one in magnitude. Conditional expectation at the next reveal has range at most one. The \(30P\) exposure bound is unchanged, so the bad-event probability becomes
\[
 \exp[-60P(a^2-\log(2)/D)].
\]
This is an estimate on the original minimized star scores, including the dependence between both critical counts within a pivot.

Use only switches within one signed group. Each nonempty group has at least \(L\) ports. The cycle count, existence of a distant partner, and the zero-new-short-cycles argument all apply. A switch now costs at most one old failure and preserves each clone's positive and negative counts. For a base type having both signs, there is at least one clone with both positive and negative sockets. In fact the positive quotas are consecutive integers, sum strictly between \(0\) and \(KD\), and \(D\ge2\). The component containing such a clone links every component meeting the same type through a common signed group, possibly in two steps. The signed-group graph of components is consequently connected by the previous base connectivity argument.

The join cost can be made arbitrarily small at fixed degree. For \(g\ge4j\), paths from a star through distance \(2j\) do not meet again in the graph with the short cycles removed. Two distinct paths would give a cycle of length at most \(4j\). At depth \(2j\) there are at least \([59(D-1)]^j\) distinct stars. Include the fixed condition \([59(D-1)]^{\lfloor g/4\rfloor}\ge1/\tau\) when choosing \(L\). At most \(\tau P\) switches remove short cycles and fewer than \(\tau P\) join the remaining components. Their combined normalized cost is at most \(\tau/15\). The shuffle cap, logarithmic girth, fallback and \(13/16\) probability still hold. The inverse price above a final fraction \(b\) is now \(b+1/D+a+\tau/15\).

Set \(\delta=\mu-3/32\). In the limit of arbitrarily small fixed base and repair errors, this proof certifies any even degree with
\[
  \delta>1/D+\sqrt{\log(2)/D}.
\]
The first even integer satisfying this specific bound is **29,236,594**. For \(D=29,236,594\) take
\[
 a=153974692877/10^{15},\qquad \tau=\eta=2^{-50}.
\]
Using \(0.69314718056\) as a rational upper bound for \(\log 2\) gives positive tail coefficient \(2.89195\cdot10^{-14}\) and
\[
 \mu-3/32-1/D-a-77\eta-\tau/15
   =1.4980619249\ldots\cdot10^{-12}.
\]
The pure reverse inequality through the original PCP also survives at \(h_{15}(1/4-2^{-39})\). For \(D-2\) the value \((D-2)(\delta-1/(D-2))^2\) is strictly below the first 16 terms of the positive series \(2\sum_{j\ge0}3^{-2j-1}/(2j+1)=\log2\). The right side of the displayed degree condition decreases in \(D\). This locates the boundary of the estimate. The best degree obtainable by any reduction is open.

At a target loss \(\mu-\epsilon\), choose \(a=(1-\sqrt\epsilon)\epsilon\), base and repair errors \(o(\epsilon^{3/2})\), and an even \(D\) just above \((1+\sqrt\epsilon)\log(2)/a^2\). Then \(1/D=O(\epsilon^2)\) and \(\limsup_{\epsilon\downarrow0}\epsilon^2 D\le\log 2\). This improves the sufficient coefficient while retaining the \(\epsilon^{-2}\) scale required by the exterior rounding result.

The signed checker exhausts 117,782 quota words and attains the bias bound 112 times. It tests 576 signed layouts, 36,864 exchanges including 8,320 with unit change, and all 64 product prices of the focal clone words. Eleven joins in a source with mixed and single-sign clones and 183 short-cycle repairs retain all prescribed signed degrees. Both native printers give losses zero and 59 on 720 old clauses in 63,360 microscopic evaluations. The degree endpoint is a rational inequality, separate from these miniature prints. [Signed layout, endpoint, and native checks](../experiments/check_signed_socket_quotas_on_the_balanced_shore.py) · [Full signed row generator](../experiments/regular_socket_lifts_of_balanced_pivot_rows.py)
