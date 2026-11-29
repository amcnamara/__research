# The native witness changes at two adjacent retained SAT temperatures

On the genuine signed 60-site SAT stars, the last accessible hot draw at grid index 2666 has probability \(\exp[-\Omega_D(L)]\) of yielding a strict native word, even after optimizing over **all** preimages of its retained parities. One may change \(10^{-8}m\) of those parities and then edit \(N/200000\) exterior sites. At the very next supplied weight, index 2667, a clean YES draw yields a strict native word with probability \(1-\exp[-8\cdot10^{-10}m]\) on typical successful restrictions. All colder clean weights inherit this guarantee. This locates the clean witness transition to one interval of the original grid. Efficient acquisition of the colder draw remains open. [Hot full-state algorithm](one-affine-solve-prepares-the-genuine-hot-sat-state.md) · [Earlier coldest-weight result, including observation noise](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md)

Use the original replicated, signed, separated-switch lift. It has \(P=n_0L=59522N\) full stars, \(N\) named exterior sites, \(D=3571320\) incidences per site and \(n_0\le L^{1/4}\). Each pivot has 15 positive and 15 negative ordinary clauses on 60 distinct exterior types. A type \(v\) has \(n_v=Ld_v/D\) named sites for \(d_v\) base occurrences. Select \(M=\lceil26N/25\rceil\) full rows uniformly without replacement, then delete every chosen row touching a site of selected degree above 128. Write \(A\) for the \(m\) surviving binary masks and \(h\) for their target signs. The site law is proportional to \(w^{L_h(x)}\), \(L_h(x)=|Ax+h|\). A named site bit \(x_v\) gives the all-odd color \(1+2x_v\) and the exterior Boolean bit \(1-x_v\), with the received gauge undone. Optimizing the ordinary pivots and backtracing either native printer attains its exact minimum loss for these exterior bits. The strict verifier permits fewer than \(3(30P)/32\) failures. [Literal minimum and its private lift](sat-loss-at-five-row-private-junctions.md) · [Native backtrace](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

All claims below hold on a joint \(1-o(1)\) event in the matching and restriction, intersected with the original success and generalization events. The hot obstruction is uniform over all target signs and weights \(w\ge w_{2666}\) up to 1. The positive conclusion uses the clean all-odd signing of a successful YES source. The original success probabilities and explicit fallback convention are the ones in the reduction. [Signed pools and temperature conventions](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md#the-signed-matching-and-the-unsigned-partition) · [Offline generalization event](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md)

## An extensive set of omitted stars has fair site bits

Put \(t=(1-w)/(1+w)\), \(t_*=t_{2666}=0.9473170511\ldots\) and \(T=0.94738\). For any mask matrix \(B\), let \(S_{0,B}(T)=\sum_{B^\top e=0}T^{|e|}\). The signed-pool moment bound gives \(\log S_{0,A}(T)=o(L)\). On the full expansion event there is a cutoff \(b=\Theta_D(L)\) up to which every nonempty \(j\)-row set has more than \(55j\) odd sites. Both statements apply on the same received geometry. [Bulk moment](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md#the-first-grid-interval-with-a-bulk-effect) · [Expansion](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md)

Choose \(\ell\) omitted full stars pairwise at distance at least three in the full row-intersection graph. Let \(U\) be their \(60\ell\) sites. By full girth and separation, every retained star meets \(U\) in at most one site. Every nonempty \(e\) with \(\operatorname{supp}(A^\top e)\subset U\) thus has \(|e|>b\), since its boundary contains at most \(|e|\) sites. In the site representation of \(S_{0,A}(T)\) all summands are positive. Pin \(U\) to zero to obtain
\[
 S_{0,A_{\bar U}}(T)\le 2^{60\ell} S_{0,A}(T).
\]
For any specified bits \(z\) on \(U\), summing over the other sites leaves exactly the terms with boundary in \(U\), each with a sign from \(h,z\). The absolute sum after its constant term is at most \(2^{60\ell}S_{0,A}(T)(t_*/T)^b\) throughout the hot interval. The denominator has constant term one and the same bound even with \(U=\varnothing\).

Write \(\Delta=60(D-1)\), \(K=1+\Delta+\Delta^2\). Take
\[
 \ell=\left\lfloor\min\{P/(10^5K),\, b\log(T/t_*)/(240\log2)\}\right\rfloor .
\]
Then \(\ell=\Theta_D(L)\), and every such \(U,z\) has probability \(2^{-|U|}(1+O(e^{-\Omega_D(L)}))\). This comparison prices the chosen packed sites throughout the hot interval. The earlier small-activity estimate used a connected-set sum that required \(t\) much smaller. [Earlier test on omitted stars](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md#the-observable-lost-by-thinning)

Draw the \(\ell\) omitted stars successively and uniformly outside the forbidden radius-two balls. If the native threshold is attainable after \(N/60000\) site edits, the present optimized loss is at most \(2.8125P+DN/60000=2.8135P\). Each edit changes at most \(D\) ordinary terms. Each selection sees at least \(P-m-\ell K\) choices, so conditional on such a word the expected sample average is below 2.814. With probability at least \(1/2815\) its average is at most 2.815. In the other order, first fix the packed sites. Under the fair law their optimal losses are independent, in \([0,15]\), with mean \(\mathbb E\min\{\operatorname{Bin}(15,1/4),\operatorname{Bin}'(15,1/4)\}=2.8171202669\ldots\), using independent binomials. The lower tail costs \(\exp[-\Omega(\ell)]\) under the fair law and the preceding pointwise bound multiplies that probability. Thus even with the site edits a measured hot word has native success at most \(\exp[-\Omega_D(L)]\). [Hoeffding, JASA 1963](https://www.tandfonline.com/doi/abs/10.1080/01621459.1963.10500830)

## The entire retained fiber and a change of its parities

Let \(C\) be the space of words constant on each of the \(V\le60n_0\) original site types. On a typical matching and restriction, simultaneously for all \(u\),
\[
                  |Au|\le10^{-8}m\quad\Longrightarrow\quad
                  d_{\rm Ham}(u,C)<10^{-5}N .                 \tag{1}
\]
The possibly hidden type dictionary enters this structural assertion only.

First work with the unrepaired raw sample. Its count in each of the \(n_0\) base stars lies between \(c_-(60/D)L\) and \(c_+(60/D)L\), with \(c_-=1.039999\), \(c_+=1.04+10^{-11}\), except on a vanishing event. Each count is hypergeometric with a linear-in-\(L\) mean and a fixed positive relative margin. For a fixed word \(u\) write \(z_v\le1/2\) for its minority proportion, \(y_v=1-2z_v\), \(k=\sum n_vz_v\). In each sign pool first place independent bits with the cloud density and then condition on its required count. Each count is a binomial mode, so for a nonnegative expectation the conditioning costs at most \((60P+1)^{2V}\). Before this conditioning, independent row matches to zero have probability at most \((1+\prod_{v\in e}y_v)/2\) per copy of \(e\). This upper bound is at least \(1/2\). Ignoring any \(j\) specified equations costs at most \(2^j\) relative to the product of those upper bounds. For at most \(aM\) misses, summing choices costs at most \(\exp[M(H(a)+a\log2)]\), where \(H\) is natural binary entropy.

Hölder gives \((1+\prod y_v)/2\le\prod[(1+y_v^{60})/2]^{1/60}\) on each star. These normalized factors are at most one, so the lower count \(c_-\) bounds their product from above. The word counts on each type shell yield the exponent per site
\[
             g(z)=H(z)+c_-\log[(1+(1-2z)^{60})/2]
                       \le-0.05z+10^{-16}.
\]
For \(z\ge0.01\), use \(\log2-H(z)\ge(1-2z)^2/2\), \(2c_-0.98^{58}<1\), and \((c_--1)\log2>0.025\). For \(0.003\le z\le0.01\), insert \(H(0.01)\) and \(1-2z\le0.994\). For \(z\le0.003\) the logarithmic term has derivative below \(-60c_-(0.994)^{59}<-43\). The supremum of \(H(z)-42.95z\) is \(\log(1+e^{-42.95})<10^{-16}\). The factor for all shell choices and majority signs has logarithm \(O(V\log(P+1))=o(L)\).

For later use we sharpen the actual pruning fraction. Given one chosen star and one of its sites, the number \(Y\) of further chosen incidences has hypergeometric mean at most \(\mu=62.400001\) for large inputs. Its falling factorial moments give \(\mathbb E e^{sY}\le\exp[\mu(e^s-1)]\) for \(s\ge0\). Deletion requires \(Y\ge128\) somewhere on its 60 sites. The expected deleted fraction is thus at most \(60\exp[128-\mu-128\log(128/\mu)]<2.14\cdot10^{-10}\). The same bound holds on every repaired full lift, whose site degrees are still \(D\). A transposition of the selected indices affects at most \(120\cdot129+2\) deleted rows. Exposing the random ordered sample and coupling continuations by that transposition gives \((M-m)/M\le2.5\cdot10^{-10}\) with probability \(1-\exp[-\Omega_D(N)]\).

Separated repairs change \(o(L)\) indices. Thus \(|Au|\le10^{-8}m\) permits at most \(aM\) raw misses for \(a=2.05\cdot10^{-8}\) and large \(L\). The extra log volume per site is below \(4.14\cdot10^{-7}\). For \(k\ge10^{-5}N\) the shell takes away \(5\cdot10^{-7}N\). Applying the first moment over all such words proves (1).

The exact retained fiber can itself be exponentially large. With \(a=0\) the shell estimate bounds the expected raw kernel size by \(\exp[10^{-16}N+o(L)]\), so its dimension is at most \(10^{-14}N\) with high probability. Repairs change this by \(o(L)\) and pruning adds at most \(2.5\cdot10^{-10}M\). Hence \(\dim\ker A<3\cdot10^{-10}N\) for large inputs. For a lower bound on the **named** sites before discarding unused names, each is missed by the raw selection with probability \(\binom{P-D}M/\binom P M\to(1-1.04/59522)^D>0\). Exchanging two indices changes the unused count by at most 120. With high probability linearly many names are unused, each supplying its own free kernel bit. Formula (1) directly prices edits even with this extensive number of preimages.

Given the hot sites \(x\), accept any attainable target within \(10^{-8}m\) parities of \(Ax\), and let \(y\) be any preimage. By (1), \(y\) is within \(10^{-5}N\) bits of \(x+c\) for some \(c\in C\). A further \(N/200000\) adaptive site edits keep the total below \(N/60000\). Each fixed \(x+c\) has exactly the hot law for the sign \(h+Ac\). The uniform packed-star bound applies to its actual original native score. The union over \(2^V=\exp[o(L)]\) translates preserves \(\exp[-\Omega_D(L)]\). This is an upper bound even for unbounded choice of a preimage and optimal private completion. The bounded-time affine sampler or measured pure-state preparation adds exponentially small error in this interval. Selecting among polynomially many such trials preserves the bound. [Preparation and error](one-affine-solve-prepares-the-genuine-hot-sat-state.md)

## Native passage for the next clean draw

Let \(w=w_{2667}\), \(s=1.000018\), \(\widehat w=sw\), \(t'=(1-\widehat w)/(1+\widehat w)\). We bound the actual partition at \(\widehat w\) relative to the weight of an honest clean word. For the unrepaired raw rows the signed-pool moment now has shell
\[
 H(z)-\log2+c_+\log(1+t'(1-2z)^{60})
 \ \le\ -\log2+c_+\log(1+t')+10^{-16}.
\]
The right side without its allowance exceeds \(4.60\cdot10^{-8}\). For \(z\ge0.01\) the entropy deficit and \(2c_+t'0.98^{58}<1\) give an upper bound of zero. For \(0.003\le z\le0.01\), \(H(0.01)+c_+\log[(1+t'0.994^{60})/(1+t')]<0\). In the remaining interval the derivative of the logarithmic term is at most \(-120c_+t'0.994^{59}/(1+t')<-40\). Then \(\sup(H(z)-40z)<10^{-16}\). The rational grid enclosure and these inequalities are checked below.

The site partition is normalized by \(2^{-N}\). Its raw expression is \((1+t')^{-M}S_h(t')\), bounded above using \(S_0(t')\). The upper count \(c_+\), the shell estimate, the mode factors and Markov give
\[
 \log Z_{\rm raw}(\widehat w)\le
 -N\log2+(c_+N-M)\log(1+t')+10^{-16}N+o(M).
\]
Changing \(o(L)\) masks costs \(o(M)\) in this log, and deleting a row costs at most \(\log(1/\widehat w)\). The clean honest full word misses at most \(30\cdot2^{-50}P\) targets on the parent success event. Concentration of its selected misses and the pruning bound give a retained loss of at most \(10^{-11}m\). Its one atom lower bounds \(Z_h(w)\) by \(2^{-N}w^{10^{-11}m}\). Consequently
\[
 \frac1m\log\frac{Z_h(sw)}{Z_h(w)}
 \le\frac{2.5\cdot10^{-10}\log(1/(sw))+10^{-11}\log2+10^{-15}}
 {1-2.5\cdot10^{-10}}+10^{-11}\log(1/w)+o(1).
\]
The finite expression is below \(9.459\cdot10^{-10}\). Subtract it from \((\log s)/10000\) to obtain more than \(8.54\cdot10^{-10}\). Exponential Markov proves \(\Pr[L_h(x)\ge m/10000]\le\exp[-8\cdot10^{-10}m]\) for sufficiently large typical inputs. Decreasing \(w\) stochastically decreases the clean loss by the monotone likelihood ratio. Any word below the loss threshold has 51% full agreement on the simultaneous generalization event and yields a verified native word. The two adjacent **clean** Gibbs states consequently have exponentially small overlap on typical good YES, by applying Cauchy–Schwarz to the passing set and its complement in the site basis. A bounded-time classical or quantum sampler with constant total-variation error at this one weight would suffice for the corresponding original SAT reduction. Producing that sampler remains the computational obligation. [Generalization and passing-word theorem](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md#removing-high-degree-sites)

## Finite tests

The checker encloses both shell margins using rational arithmetic and computes 2,208 pinned signed sums independently by enumerating the site bits. A connected 61-site, 68-star control has two retained fibers whose every preimage fails at cutoff \(191.25\) after optimizing all pivots. After independent site renaming and gauge changes, their native minimum losses are 379 on 38,760 bare rows and 406 on 51,000 decorated rows. Optimizing after one changed attainable parity lowers those minima to 366 and 369. On the same two prints another entire fiber contains a perfect word. A draw of the actual hot affine sampler, followed by whole-fiber minimization, returned losses zero and two. This dense control exercises the backtrace and shows why the genuine spread of the signed sockets matters for the asymptotic obstruction. [Exact constants, fiber enumeration and full word scoring](../experiments/check_whole_retained_fibers_at_the_sat_temperature_transition.py)
