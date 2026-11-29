# One cold included row on the genuine signed SAT restriction

At the last of the original 4,096 common weights, a single addressed failure probability still gives bounded-error SAT decision at the original tolerances, \(0.0012\) clean and \(0.0007\) noisy. On typical growing restrictions of a successful YES print, one full cold named draw gives an original passing word with probability \(1-\exp[-\Omega(m)]\), even after independent sign flips of rate \(1/1025\). The earlier clean full-draw transfer used weight \(1/256\). Here the observable is one included row at the actual last grid point, and the joint loss estimate also gives a native word from a noisy full draw. Acquiring the cold row marginal across both SAT promises remains open. [Original temperature experiment](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md) · [Earlier clean transfer](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md#a-cold-distribution-that-does-transfer) · [Native 51% backtrace](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

There is an unconditional reader for the first **2,667** grid weights. It returns \(w/(1+w)\) and has exponentially small error simultaneously at every address and every signing on typical genuine restrictions. At the very next grid weight the clean YES mean already differs by more than \(0.00030\). One weight later the difference exceeds \(0.013\). All grid indices below start at zero.

The same interval admits a bounded-time full site sampler and a uniform preparation of the pure Gibbs state after any deletion of rows. The sampler has a pointwise probability lower bound through cell 2174. Its reverse moment is exponential on genuine clean YES at cell 2666. [Full algorithm and atom prices](one-affine-solve-prepares-the-genuine-hot-sat-state.md)

## The signed matching and the unsigned partition

Write \(n_0\) for the number of base stars, \(L\) for their common replication, \(P=n_0L=59522N\), and \(D=3571320\). There are \(N\) exterior clones. A base exterior type \(v\) occurring \(d_v\) times has \(n_v=Ld_v/D\) clones. The printer matches the two signed socket pools separately and each clone has \(D/2\) sockets of each sign. A base star has sixty distinct exterior types, and its all-odd binary target is fixed by their literal signs. A common site gauge is absorbed by translating the site word. We use the original checked separated-switch constructor, including \(n_0\le L^{1/4}\), its original success events and its explicit fallback. [Signed pools](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Separated repairs](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md#separating-the-places-where-sockets-move)

Choose \(M=\lceil26N/25\rceil\) raw row indices uniformly without replacement. Prune all rows touching a site whose raw degree exceeds 128. The \(m\) remaining masks form \(A\). For signing \(h\), \(L_h(x)=|Ax+h|\), \(Z_h(w)=2^{-N}\sum_x w^{L_h(x)}\), and \(u_i(w)\) is the Gibbs probability of failing included row \(i\). Put \(t=(1-w)/(1+w)\). Expanding the row factors gives
\[
 Z_h(w)=((1+w)/2)^m S_h(t),\qquad
 S_h(t)=\sum_{A^\top b=0}(-1)^{h\cdot b}t^{|b|}.
\]
The positive sum \(S_0(t)\) decreases under deletion of rows. At fixed \(0<t<1\), changing one mask multiplies \(S_0\) by at most \((1+t)/(1-t)\), by comparing each summand of its site representation \(2^{-N}\sum_x\prod_i(1+t(-1)^{A_i x})\). Each repair changes at most two rows. The separated constructor caps the number of switches by \(L/(32D^{g+3})=o(L)\) with \(g=\lfloor\log_D L/16\rfloor\). This is a deterministic cost for every accepted repair choice. On the simultaneous genuine expansion event, every nonempty dependency after pruning has size \(d\ge c_D L\) with a fixed \(c_D>0\). [Distance of the received masks](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md) · [Degree pruning and near-square promise](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md)

For \(c=1.040001\), with probability \(1-o(1)\) each base star contributes at most \(c(60/D)L\) raw indices. Its count is hypergeometric with mean \(M/n_0\), which differs from \(1.04(60/D)L\) by at most one. A fixed relative surplus costs \(\exp[-\Omega_D(L)]\), and there are at most \(L^{1/4}\) stars. The same argument gives the lower bound \((1.04-10^{-6})(60/D)L\). These count events concern index choices alone. Condition on their exact values and indices independently of the original socket matching.

For a fixed site word write \(z_v\in[0,1/2]\) for its minority fraction in cloud \(v\), and \(a_v=1-2z_v\). Replace the placement of its bits in each signed pool by iid bits at their actual cloud density, and condition each pool on the required total. That total is a binomial mode. Dividing a nonnegative first moment by the probability of all modes costs at most \((60P+1)^{2V}\) for \(V\le60n_0\) types. The two sign pools see the same bit density. Before conditioning, a copy of \(e\) has absolute parity mean \(\prod_{v\in e}a_v\), and distinct copies use independent positions. Hölder on the two entries of sixty vectors gives
\[
 1+t\prod_{v\in e}a_v\ \le\ \prod_{v\in e}(1+t a_v^{60})^{1/60}.
\]
The exponent contributed at type \(v\) is at most \(c n_v\) by the raw count bound. There are at most \(2\binom{n_v}{z_v n_v}\) words on its shell. Consequently the expected positive sum on the unrepaired raw sample is bounded by
\[
 (60P+1)^{2V}\prod_v 2(n_v+1)
 \exp\!\left\{N\sup_{0\le z\le1/2}
 [H(z)-\log2+c\log(1+t(1-2z)^{60})]\right\}.
\]
Here \(H\) is binary entropy in natural logs. The prefactor has logarithm \(O(n_0\log(P+1))=o(L^{1/2})\). The original signs of the matched sockets matter for this conditioning even though the displayed upper bound works at every target. [Earlier signed-pool shell estimate for four-site marks](which-initially-correct-marks-are-forced-on-the-actual-signed-sat-lift.md)

## The first grid interval with a bulk effect

Set \(t_0=0.94738\). The shell supremum at \(t_0\) is zero. For \(y=1-2z\le0.98\), \(\log2-H(z)\ge y^2/2\) by integrating its second derivative in \(y\). Also \(2ct_0(0.98)^{58}<1\). For \(z\le0.01\), the derivative of the log term is at most \(-120ct_0(0.98)^{59}/(1+t_0)<-17\). The supremum of \(H(z)-17z\) is \(\log(1+e^{-17})\), below \(\log2-c\log(1+t_0)>2.2394\cdot10^{-6}\). Equality holds at \(y=0\).

Markov's inequality bounds the raw \(\log S_0(t_0)\) by \(L^{1/2}\) outside probability tending to zero. Repairs and deletion give \(\log S_0(t_0)=o(L)\) on the retained matrix. Now use the actual distance. For \(0<t\le t_{2666}=0.9473170511\ldots<t_0\), the total absolute weight of the nonzero signed terms is at most \(S_0(t_0)(t/t_0)^d\). The exact derivative in the addressed row activity gives
\[
 u_i(w)-\frac{w}{1+w}
 =-\frac{1-t^2}{2t S_h(t)}
   \sum_{b:\ A^\top b=0,\ b_i=1}(-1)^{h\cdot b}t^{|b|}.
\]
Thus even the factor \(1/t\) leaves a uniform \(\exp[-\Omega_D(L)]\) error. At \(t=0\) the addressed fair-site answer is exact. A numerical answer or a Bernoulli draw at that rational probability takes polynomial time. No type dictionary, matching, underlying witness or label-noise locations are needed by this reader. Its probability guarantee is over the original random lift and near-square subsample, on the simultaneous parent success event. The distance and maximal site degree alone give weaker information about the positive sum. In particular the preceding Fano-block algorithm and this one apply under different hypotheses. [Local Fano calculation and its genuine large-block obstruction](local-thermal-sums-on-extensively-many-fano-restrictions.md)

The raw degree-pruning fraction has mean below \(10^{-9}\) by the existing hypergeometric calculation. Exchanging one selected index can move at most 120 sites across the cap. Each change affects at most 129 rows at the crossing, in addition to the exchanged rows. Bounded differences for a random ordered sample therefore give \((M-m)/M\le10^{-8}\) with probability \(1-\exp[-\Omega(N)]\) for large \(N\). One can expose the indices successively and couple two possible next choices by swapping them in the remaining permutation. The martingale oscillation is at most \(120\cdot129+2\). A good honest word misses at most \(30\cdot2^{-50}P\) full targets. Hypergeometric concentration gives retained clean loss at most \(10^{-8}m\) with the same asymptotic confidence.

Put \(U(\beta)=m^{-1}\sum_i u_i(e^{-\beta})\) and \(v(\beta)=1/(1+e^\beta)\). At \(a=-\log w_{2666}\) we have \(m^{-1}\log S_h(t_a)=o(1)\). At later \(b=-\log w_j\) the honest term alone gives
\[
 m^{-1}\log S_h(t_b)\ge \log[2/(1+w_j)]-(N/m)\log2-10^{-8}b .
\]
The derivative of this normalized log with respect to \(\beta\) is \(v-U\), and \(U'=-\operatorname{Var}(L_h)/m\le0\). Hence \(v(b)-U(b)\) is at least the increase in normalized log divided by \(b-a\), minus \(v(a)-v(b)\). The bounds exceed \(0.0003162-o(1)\) and \(0.0132503-o(1)\) at \(j=2667,2668\), respectively. The clean numeric control uses \(N/m\le25/[26(1-10^{-8})]\). The first departure agrees with the density threshold \(t=2^{25/26}-1=0.9473854414\ldots\). In particular an exponential all-sign approximation by the independent row already ends at the next supplied cell.

## A cold draw survives observation noise

Use \(w=w_{4095}\) or \(1/256\), \(s=3/2\), and \(q=0\) or \(1/1025\). Write \(h^0\) for the clean signing after a possible site translation and \(h=h^0+e\) for the received target. The upper numerator for the clean loss tail is the tilted sum
\[
 Z_s=2^{-N}\sum_x w^{L_h(x)}s^{L_{h^0}(x)} .
\]
Extend the independent flips to the raw sample. In every base block the raw fraction of flips is within \(10^{-7}\) of \(q\) with probability \(1-o(1)\), by the lower count bound and a union bound. For \(q=0\) this is exact. Condition on these flips before using the socket estimate. First absorb the common gauge. The clean sign is identical across copies of one base star. For a fixed site word, let \(p\) be its clean miss probability on independent socket placements in that star. A correct observation has average factor \(1-p+swp\). A flipped one has average factor \(w(1-p)+sp\). Their ratio lies in \([w,1/w]\), so replacing each block's actual flip fraction by \(q\) costs at most \(10^{-7}M\log(1/w)\) in log mass.

Write \(a=1-2p\), \(A_1=(1-sw)/(1+sw)\), \(B_1=(s-w)/(s+w)\) and \(b_0=((1+sw)/2)^{1-q}((w+s)/2)^q\). The resulting factor is \(b_0 f(a)\) with
\[
 f(a)=(1+A_1a)^{1-q}(1-B_1a)^q,\qquad f(0)=1,\qquad b_0 f(1)=w^q .
\]
The weighted geometric mean of positive affine functions is concave. For both choices of \(w,q\), \(1.97<f(1)<2\) and \(2f'(1)>f'(0)>0\). For verification, \(f'(0)=(1-q)A_1-qB_1\) and \(f'(1)/f(1)=(1-q)A_1/(1+A_1)-qB_1/(1-B_1)\). Raising \(f(1)\) to the denominator of \(q\) gives a rational. Concavity first gives \(f(a)\le f(|a|)\). For \(a>0\), \(2af'(a)\ge af'(0)\ge f(a)-1\). Thus \((f(a)-1)/\sqrt a\) is increasing. Setting \(\tau=f(1)-1\), each independent socket factor is at most \(b_0(1+\tau\sqrt{|a|})\). This square root retains the price of a typical noisy sign on an aligned star. Replacing the noisy factor by its clean maximum loses that price.

Here \(|a|=\prod_{v\in e}a_v\), so Hölder gives the preceding shell bound with exponent 30, activity \(\tau\) and an additional \(M\log b_0\). The shell supremum is at most \(c\log(1+\tau)-\log2+7\cdot10^{-6}\). In fact \(c\log(1+\tau)>\log2\). At \(1-2z\le0.97\) use \(2c(0.97)^{28}<1\) and the entropy deficit. On \(0\le z\le0.015\) the derivative is at most \(-60c\,0.97(0.97)^{29}/2<-12\). Now \(\log(1+e^{-12})<7\cdot10^{-6}\). This controls intermediate cloud words, including different majority signs or densities in adjacent types.

The same mode factors and Markov bound contribute \(o(M)\) to the log on typical raw scopes and observed flips. Every repair costs at most \(2\log(s/w)\) per switch. Deletion costs at most \((M-m)\log(1/w)\) because each removed literal factor was at least \(w\). Since \(cN/M\le1+10^{-6}\), \(\log(1+\tau)<\log2\), and \(\log b_0+\log(1+\tau)=q\log w\), the resulting upper bound is
\[
 \log Z_s\le -N\log2+Mq\log w+
 M[7\cdot10^{-6}+10^{-6}\log2+(10^{-7}+10^{-8})\log256+o(1)] .
\]
Independently the honest word has received loss at most \((q+10^{-7})m\) on the same event, by concentration of its raw losses and flips. Hence \(\log Z_h(w)\ge-N\log2+m(q+10^{-7})\log w\). The rational enclosures give \(m^{-1}\log(Z_s/Z_h)<9\cdot10^{-6}\) for all sufficiently large instances. Exponential Markov on the actual conditional site law gives
\[
  \Pr_w[L_{h^0}(x)\ge m/10000]\le \exp(-0.000030\,m).
\]
This is a bound on the clean loss of a draw using the noisy signing. The restriction theorem turns such a word into a full majority of at least 51% correct parities, except on the parent generalization failure. Undo the sampled gauge, restore pruned site names, set the all-odd colors \(1+2x\), optimize each original pivot and fill the private native clauses. The original strict \(3(30P)/32\) verifier succeeds. All backtrace operations take polynomial time. The existing theorem covers the connected, signed, genuinely folded sources on these success events. [Generalization at \(m/10000\)](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md#removing-high-degree-sites) · [Physical word from the recovered sites](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

## One addressed decision and the cost of sampling hard subsets

With high probability \(|e|/m\le q+10^{-7}\). Thus on good YES the cold included mean is below \(q+0.000101\), using \(L_h\le |e|+L_{h^0}\) and the tail. On good NO every full word has agreement at most \(p_0=0.5035\) before noise. After extending the flips, the lower tail of the raw miss count for any fixed word obeys the binomial Chernoff bound with correct probability \(p_q=q+(1-2q)p_0\le p_0\). Indeed for a positive tilt towards matches, expand the sampling product in nonnegative products of distinct old correctness indicators. Their expectations are bounded by powers of \(p_0\). If a retained word misses at most \(0.00285m\), it misses at most \((0.00285+10^{-8})M\) raw rows. At \(b=0.00285+10^{-8}\), the binary relative entropy \(D(b\Vert1-p_0)-(25/26)\log2>0.0001755\). Summing over \(2^N\) words gives an exponentially small exception. The NO mean therefore exceeds \(0.00285\) at every temperature.

At \(w_{4095}\) use threshold \(0.0015\) clean or \(0.0019\) noisy for a uniform included address. They leave room for the original respective mean absolute errors \(0.0012,0.0007\). Call an accurate bounded reader independently on one typical fixed input and average, or use a guarantee in expectation over restrictions of each typical good print and repeat those restrictions. The joint \(1-o(1)\) matching/subsample estimates give \(1-o(1)\) conditional typicality on all but \(o(1)\) of the parent successful prints by Markov. Independent full reductions amplify their constant success probability. A uniform polynomial-time quantum reader on the promised distribution would put SAT in BQP, hence give \(P=NP\) under the external premise \(P=\mathrm{BQP}\). A classical randomized reader puts SAT in RP by ordinary self-reduction and original-clause verification. The first 2,667 weights have an explicit reader. The single cold reader required for these implications is an additional hypothesis.

For a constructive attempt at that reader, introduce a hard subset \(K\). Its unnormalized mass in \(Z_h(w)\) is
\[
 (1-w)^{|K|}w^{m-|K|}2^{-\operatorname{rank}A_K}
 \mathbf1\{A_K x=h_K\text{ is consistent}\}.
\]
Gaussian elimination evaluates the mass, draws the uniform conditional named word, and reads any conditional addressed probability in polynomial time. Given \(x\), each correct row enters independently with probability \(1-w\), and every missed row stays out. These identities follow by expanding each true weight as \(w+(1-w)\mathbf1_{\rm correct}\). This is the signed binary counterpart of the random-cluster representation. [Earlier complete-source collective update](collective-current-updates-and-signed-subsystem-consistency.md) · [Grimmett and Janson, *Random even graphs*, v3, 2009](https://arxiv.org/abs/0709.3039v3)

On typical genuine noisy YES at either cold weight, the conditional subset law puts probability \(1-\exp[-\Omega(m)]\) on compatible sets of size at least \(0.9948m\), by the proved loss tail and binomial concentration. Their nullity is at least \((0.9948-25/[26(1-10^{-8})])m>0.033m\). Fix the raw clean signing, gauge and scopes before the iid retained flips. A proposal may use these data, arbitrary independent randomness and at most \(b\le0.033m\) adaptive individual sign reads before choosing \(K\). At a fixed transcript, the unread flips are still independent. If the selected large set has nullity \(j\), the equations for compatibility in its noisy labels have rank \(j\). After fixing the queried columns the remaining rank is at least \(j-b\). Fix all but that many pivot noise bits. Each required value has probability at most \(1-q\). The chance of a compatible large proposal, averaged over the true flips, is thus at most \((1-q)^{(0.9948-N/m)m-b}=\exp[-\Omega(m)]\).

Markov yields exponentially small proposal probability for this same event on all but an exponentially small fraction of signings. Intersect with the preceding typicality event. For the normalized true subset law \(P_h\) and proposal \(Q_h\), Cauchy–Schwarz gives \(\sum_K P_h(K)^2/Q_h(K)\ge P_h(E)^2/Q_h(E)=\exp[\Omega(m)]\). A union bound covers a choice among subexponentially many such candidates on the same signing. The rank calculation can sum exponentially many true dependencies inside one set. The obstruction concerns selecting a compatible large set with the stated sign access. Computation using the whole signed input, or direct evaluation of the cold scalar, remains possible.

## Finite controls

The checker uses rational logarithm enclosures for the transition cells and the far tail, integer powers for both noisy factors, and direct site enumeration for 9,360 hard subsets. Four signed socket pools give 8,192 tilted parity comparisons. Sixty-port convolution gives 480 more literal factors, and 648 signed alignment tests and 512 adaptive two-sign transcripts exercise the bounds. On signed socket miniatures with 120 sites, 128 pivots, degree 64 and 125 retained rows, the error rejection law gives twelve exact cold named draws. We invert the shuffled printers and score their complete words. On 72,960 bare rows the losses are 352, 416, 256, 384, 288 and 192. On 96,000 decorated rows they are 352, 320, 416, 352, 352 and 448. Every draw has zero clean retained misses, and four of six words in each printer pass the strict cutoff 360. This records the scope of the native backtrace: arbitrary socket miniatures can have zero clean retained loss and a failing native word. The proof of native passage uses the original folded-source generalization and rounding events. [Readers and hard-set conditionals](../experiments/hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction.py) · [Exact checks](../experiments/check_genuine_hot_sat_rows_and_one_cold_temperature.py)
