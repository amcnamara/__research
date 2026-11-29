# A finite collision penalty on Boolean matching explanations

At the original native temperature \(t=2^{-256}\), an ordinary signed ternary source can have a **supplied globally optimal word and known minimum loss**, while a single named row of its base encodes SAT in a draw from the unconditioned physical law. Both printers work. The row event includes a polynomial-time validity check. A sampler with polynomial reverse second moment on these instances is equivalent to SAT in BQP in the uniform quantum model and to NP = RP in the uniform randomized classical model.

The construction uses the sign-balanced matching compiler. On the base source itself the matching sector has probability below \(2^{-1170G}\), where \(G\) is its number of Boolean gates. We append ordinary ternary clauses to price each intersection of two parity errors. **A linear number of repetitions per interaction suffices, and sublinear repetition can leave the entire designated sector exponentially unlikely.** These bounds are worst-case statements about this particular penalty. They do not give the optimal leading coefficient. [Flat compiler](flat-native-weights-on-boolean-matching-explanations.md) · [Guarded reduction](boolean-gates-in-the-matching-errors-of-four-row-lifts.md)

## The original matching sector

Write \(H_j\) for the private sum of a native clause with \(j\) true literals at fixed anchor, excluding its free closing pad. After integrating private names the raw weight is proportional to \(\prod H_j\); the omitted factor is \(2^{s+1}\) for \(s\) original rows. Set
\[
 E=H_0H_2^3,\qquad O=H_1^3H_3,\qquad r=E/O .
\]
On four rows with the same scope forbidding all corners in one parity class, the product is \(E\) on that forbidden parity and \(O\) on its complement. The flat gate compiler uses four *different* scopes for its crossing copies. In a matching raw word the module equations make those four triples identical at each fixed address. This gives the same orbit identity within the sector. [Native clause sums](sat-loss-at-five-row-private-junctions.md)

For gate polarity \(c\in\{0,1\}\), the histograms of literal truth counts \(j=0,1,2,3\) per gate are
\[
 (4,1332,12,444) \quad\text{on every matching word},\qquad
 (0,1208-4c,152+4c,432) \quad\text{on the public ordinary perfect word}.
\]
For the second formula start with \(1728\) clean rows. The four planted first-shore fibers affect \(128\) clean rows per gate, changing one true literal to two. On the crossing rows, each even-sign address has public counts \(1,2,2,2\), each odd-sign address \(2,1,1,1\). There are \(4+2c\) even-sign addresses among the sixteen. Thus the log base two of the matching/public raw likelihood ratio per gate has floors \((-1184,-1189)\) on the ordinary printer and \((-1181,-1187)\) on the decorated printer, in polarity order. In particular the ratio is below \(2^{-1180}\). With \(v\le3G+1\) wire labels, at most \(2^{2G}\) feasible valuations are determined by their two input bits per gate, and each has \(2^{3G+v+1}\) raw realizations. Comparing their whole mass to the one public word bounds the unconditioned probability by \(2^{8G+2-1180G}\le2^{-1170G}\). This also holds when every private name is retained.

An ordinary least-loss word for the *base* and a raw word explaining its supplied baseline matching are both available on every guarded input. They serve different purposes. The former is outside the sector. The latter has base loss \(4G\), and yields the augmented optimum below.

## Entropy from one inconsistent gate

For a raw word \(x\), mark a row erroneous when its literal truth parity is even. Write \(D(x)\) for the number of unordered intersecting pairs of erroneous rows. The source is linear, so each such pair shares one named raw site. Weight each true microscopic word by \(u^{D(x)}\) in addition to its native weight, with \(0<u\le1\).

Compile a guard whose active branch requires a single empty clause, with \(m\) freely available padding bits on that branch. The inactive branch forces padding to zero. There are \(G=m+3\) gates and exactly one valid list. However, setting the branch bit to one gives \(2^m\) distinct valuations that violate only the constraint forcing that bit to zero. Reverse the polarity of that gate. These valuations now satisfy every gate and give distinct cosets of the same raw kernel as the baseline. The row scopes agree exactly. In the modified source the raw solutions of each list satisfy the four high equations per gate. On the actual received source all four RHS values of the \(00\) group of that gate, on each of its four clones, have been complemented.

Consequently the erroneous rows of each of those four quartets are the three addresses complementary to its old singleton. Their three pairs meet at three distinct sites. All other erroneous crossing rows have disjoint scopes from these, all clean rows remain correct, and \(D=12\). At the four addresses taken over the clones, the true physical weight of that one group changes from \(E O^3\) to \(E^3 O\). Every other factor agrees with the legal matching histogram. The two ensembles have the same raw kernel multiplicity per list. These are actual families of complete words after summing the true private conditionals. In particular,
\[
 \frac{\text{mass of these competitors}}{\text{mass of the entire matching sector}}
       =2^m r^2 u^{12}.
\]
The positive law includes other competitors as well. At any fixed \(u>0\), or even \(-\log_2 u=o(m)\), the matching sector has exponentially small mass as \(m\) grows. [Exact collision and raw-fiber checks](../experiments/check_matching_sector_rarity_on_boolean_gates.py)

## Implementing the penalty with signed ternary rows

Introduce one shared source reference \(w\), distinct from the printer's common anchor. A desired XOR of four distinct source bits can be priced by two ternary parity orbits sharing one fresh mediator. On the first pair and mediator favor even parity. On the second pair and mediator favor the desired bit. Repeat each four-clause orbit \(L\) times. When the four-bit parity agrees, the sum over the mediator is \(O^{2L}(1+r^{2L})\). On disagreement the same sum is \(2 O^{2L}r^L\). Thus each disfavored four-bit parity multiplies the integrated weight by
\[
 b_L=\frac{2r^L}{1+r^{2L}}.
\]
All the rows here are literal proper signed ternaries, and each mediator belongs to only one channel. The calculation includes both original private tables, since the suppressed fixed-anchor factors do not depend on any raw bit.

For two base rows sharing a site, let \(a,b\) be their respective error indicators. Price three four-bit parities with separate mediators. Favor \(a+w=0,\ b+w=0,\ a+b=1\) over binary addition. In the third parity the shared site cancels, leaving exactly four distinct base sites. At \(w=0\) the number of disfavored parities is one on \(00,01,10\) and three on \(11\). At \(w=1\) the excess occurs on \(00\). Write \(P\) for the number of intersecting *base* row pairs, and \(D_0=D,\ D_1\) for the number of pairs with respectively two erroneous or two correct rows. The three channels contribute the common baseline \(b_L^P\) and the residual factor \(u_L^{D_w}\) with
\[
 u_L=b_L^2 .
\]
Placing all four sign choices of two spectator bits beside \(-w\) in an ordinary clause gives the product \(H_1H_2^2H_3\) at \(w=0\) and \(H_0H_1^2H_2\) at \(w=1\), independently of the two spectator values. Use \(B\) such groups. The same two fresh spectators can be shared by all \(B\). If \(W(x)\) is the original native raw weight, the exact augmented raw marginal after summing all added names except \(w\) is proportional to
\[
                 W(x)d^{Bw}u_L^{D_w(x)},\qquad d=H_0H_1/(H_2H_3).
\]
There are \(s+24LP+4B\) ordinary source rows. The original maximum degree is 32, so \(P=O(s)=O(G)\). Repeated clauses in the augmented source carry their full multiplicities. The augmentation need not retain the original maximum degree or linearity. [Row generator and optimum extension](../experiments/native_collision_penalties.py)

## Sufficient repetitions, a public optimum, and hardness

On both printers \(r<2^{-252},\,d<2^{-257}\), and \(H_3\) is the largest table entry. The ratio of the largest possible per-gate raw weight to the weight of a matching word is at most \(H_3^{1348}/(H_0^4 H_1^{1332}H_2^{12})<2^{4815}\). These comparisons follow by direct integer arithmetic in the four fixed table entries. The raw dimension is \(2(156G+v)\le318G+2\). Including all such words costs less than \(2^{5135G}\) relative to a single matching word. Set
\[
                          L=11G,\qquad B=21G .
\]
At \(w=0\) the total mass outside the matching sector divided by its mass is at most \(2^{5135G}4r^{2L}\), since any violation has \(D_0\ge1\). For the entire \(w=1\) sector this bound is \(2^{5135G}d^B\). Their sum is less than \(2^{-260G}\). Thus the probability of \(w=0,D=0\) exceeds \(1-2^{-260G}\) in the **unconditioned** native law. Conversely on the empty-clause family its probability is at most \((1+2^m r^2 u_L^{12})^{-1}\), for every choice of \(B\). Since \(u_L\ge r^{2L}\), \(L=o(G)\) gives exponential exclusion. The worst-case order of repetition for inverse-polynomial designated-sector mass is therefore linear in this construction. The total augmented print has quadratic size.

The minimum ordinary loss is **exactly \(LP+4G\)**. Minimizing over one mediator costs zero on a favored four-bit parity and \(L\) on a disfavored one. Minimizing over all new bits except \(w\) therefore adds \(LP+2LD_w+Bw\) to the base loss. At \(w=0,D=0\) the base loss is \(4G\). A collision costs at least \(2L>4G\), and \(w=1\) costs at least \(B>4G\). Each legal base word has \(2^{P+2}\) optimal extensions, with two mediator choices on the single disfavored channel in each pair and four spectator values. There is an explicit minimum extension of the known baseline matching word. The five-row printers attain that same minimum by their clausewise private extension, so a full optimal printed word can also be supplied. [Native minimum extension](sat-loss-at-five-row-private-junctions.md)

Conditioned on \(w=0,D=0\), the original raw word is uniform over matching explanations and the base private law is its original conditional. The guarded marked row hence has conditional mass \(2^h\#\mathrm{SAT}/(1+2^h\#\mathrm{SAT})\). With \(h=1\), the event that the mark is present, \(w=0\), and the measured errors really are disjoint has probability zero on NO and greater than \(1/2\) on YES **without conditioning any draw**. Under a proposal \(Q\) of reverse second moment \(C=\sum P_{\rm target}^2/Q\), Cauchy–Schwarz gives this verified event probability greater than \(1/(4C)\) on YES. The marginal of the marked indicator by itself is at most \(2^{-260G}\) on NO, as any such mark on NO lies outside the designated sector. The verified event supplies one-sided soundness even on invalid proposal reports. Polynomial repetition yields a SAT decision. The conclusion also follows for expected polynomial runtime by first cutting off a run at a polynomial multiple of its mean large enough to lose less than half the inverse-polynomial success probability.

Conversely, given a uniform bounded-error SAT decider, the project's exact-sampling theorem for explicit rational factors gives expected-polynomial full draws here, with cost one. The same theorem applies to the matching-conditioned base law, whose support predicate is polynomially decidable. A bounded-time polynomial-cost sampler follows by amplifying its finite cutoff to TV error smaller than half the least positive atom, which is at least \(2^{-\mathrm{poly}(s+24LP+4B)}\) at fixed strength. The classical equivalence uses witness verification to give RP. The exact converse uses the decider's uniform description and the established NP-witness generation theorem. [Exact finite correction and cutoff](exact-physical-sampling-from-a-bounded-error-sat-decision.md) · [Bellare, Goldreich and Petrank](https://cseweb.ucsd.edu/~mihir/papers/ug.pdf)

For the *conditioned* target, an elementary alternative already gives polynomial reverse cost. On a verified witness set \(S\subseteq\{0,1\}^q\) choose a random number of affine equations uniformly from \(0,\ldots,q+1\). With \(j=\lceil\log_2|S|\rceil+1\) the mean bucket size lies in \((1/4,1/2]\). A fixed \(x\in S\) survives alone with probability at least \(2^{-j}(1-(|S|-1)2^{-j})\) by pairwise independence. Even a constructor guaranteed success only on uniquely occupied buckets, with conditional success at least \(2/3\), therefore returns \(x\) with probability at least \(1/[8(q+2)|S|]\). Verify every output and use the public baseline as fallback. Search on an isolated bucket uses prefix decisions and ordinary verification. A bounded fair-bit implementation can clip a uniform binary index to the largest allowed \(j\), losing at most a factor two. Given a matching list, solve its raw affine system and draw its free coordinates uniformly; conditioning the native helpers on this word is explicit. The tests enumerate rank-deficient affine matrices as well as full-rank ones. [Finite bucket and signed-fiber checks](../experiments/check_hash_buckets_for_matching_explanations.py)

The open step for the project is an efficient generator or estimator without the SAT decision assumption. The external premise \(P=\mathrm{BQP}\) alone supplies no such algorithm here.

## Absolute partition and the hidden count

The normalization is also available in closed form. Write \(s'=s+24LP+4B\), \(A=O^{2L}(1+r^{2L})\), \(W_*=(H_0^4H_1^{1332}H_2^{12}H_3^{444})^G\), and define the public value
\[
 K=2^{s'+3}(A^3 b_L)^P (H_1H_2^2H_3)^B\, W_*\,2^{3G+v+1}.
\]
The power \(2^{s'+3}\) counts the closing pads, the common anchor and the two free reference spectators. Each of the \(P\) pairs contributes three good-channel normalizers and its one unavoidable ratio \(b_L\). Thus \(K\) is the full physical weight of all legal raw words lifting **one** list in the \(w=0\) sector, with all private words and auxiliary spins restored. It is a known positive rational of polynomial bit length in the printed size. For \(N=1+2^h\#\mathrm{SAT}\) the dominance bound gives
\[
                       N\ \le\ Z/K\ <\ N(1+2^{-260G}).
\]
Since \(N\le2^{2G}\), rounding \(Z/K\) gives the exact hidden integer even at this fixed strength. A constant relative approximation to \(Z\) distinguishes \(N=1\) and \(N\ge3\). For arbitrary relative accuracy \(0<\epsilon\le1/2\), take \(L=11k,\ B=21k\) with \(k=G+\lceil\log_2(1/\epsilon)\rceil\). The same bounds replace the error by \(2^{-260k}\), and the known optimum and \(K\) use the chosen \(L,B\). With \(h=1\), an \(\epsilon/8\)-relative estimate of \(Z\) distinguishes zero with threshold \(2K\). On positive counts subtracting one from the normalized estimate and dividing by two gives relative error below \(\epsilon\), because \(N/(N-1)\le3/2\). This uses one physical estimate and explicitly prices every auxiliary normalizer.


## Reproduction

Run the three checks with Python 3 from the repository root.

~~~sh
python3 -B experiments/check_matching_sector_rarity_on_boolean_gates.py
python3 -B experiments/check_native_collision_penalties.py
python3 -B experiments/check_hash_buckets_for_matching_explanations.py
~~~

The checks rescore 56 competing raw words and 28 independent kernel shifts, compare 112 physical ratios, and enumerate all 2,048 complete raw words of a small joined interaction. On each of two ten-gate guards the public optimum has loss 49,125,160. The checker scores all 1,339,776 distinct parity channels at the supplied optimum, weighting their repetitions exactly. It finds two marked lists among three on YES and none among one on NO. Each example represents 1,179,021,640 augmented ordinary clauses, or 22,401,411,160 bare and 29,475,541,000 decorated printed rows. These large sizes are evaluated by their repeated-clause formula. The independent small checks exhaust four native partitions and verify 43,648 literal rows on actual minimum extensions. [Augmented-source check](../experiments/check_native_collision_penalties.py)
