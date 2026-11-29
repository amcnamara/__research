# Copy cost of a full cold SAT word with the private frame discarded

On the genuine high-distance retained matrix, one unknown qubit prepared independently of the private frame can require superpolynomially many copies to sample the normalized named word at the last temperature. This holds even if only the canonical word averaged over the random frame is requested. The two fixed hot output rules used in the comparison each give a passing native word with exponentially high probability on every frame of a typical good YES restriction. The lower bound concerns sampling the specified law. A uniform included address has a cheaper approximation on the same example. [Private-frame passage theorem](native-passage-at-the-last-sat-temperature-after-a-private-quantum-message.md) · [Earlier fixed-frame two-outcome normalization](copies-needed-to-normalize-one-privately-programmed-sat-row.md)

## Two hot fibers from the actual sites

Fix the received \(m\) sixty-site rows \(A,h\) of maximum occurrence 128. Greedily choose \(s\) active sites such that no row contains two. There are at least \(60m/128\) active sites, and selecting one forbids at most \(1+128\cdot59\) sites including itself. This supplies any \(s=o(m)\) eventually. Write \(C\) for the chosen sites and \(J\) for all \(j\) rows meeting them, so \(s\le j\le128s\). The register consists of the set \(V\) of *all* sites in those rows; \(|V|\le60j\). Decode these sets directly from the received scopes. Use \(s=\lceil\log^4(m+2)\rceil\), for example. The genuine growing dual-distance bound eventually exceeds \(128s\), so the \(J\) rows are linearly independent. Signs and subsequent sign noise do not change this fact. [Distance on the retained event](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md#the-signed-matching-and-the-unsigned-partition)

Supply fresh copies of the unknown fixed state \(\rho_x=\operatorname{diag}(1-x,x)\). The fixed receiver measures its bit. On \(V\) it emits either the zero word or \(1_C\), and it fills every other named site privately and uniformly. There is no frame message, shared randomness, purification or preparation inverse. The visible deficit on every frame is at most \(|V|\log2\) by uniform lifting. Both outcome fibers have the same size.

At a uniform frame \(g\), undo the frame before reading a word \(y\). In the first fiber \(y_V=g_V\); in the other \(y_V=g_V+1_C\). Define from the *observed signed rows*
\[
       S(y)=2\sum_{i\in J}(h_i+A_i y\bmod 2)-j .
\]
Every changed row lies wholly inside \(V\); all other row errors are unchanged when \(1_C\) is added. On the first fiber \(S(y)=S(g)\), and the second changes its sign. Consequently the ratio of the **ordinary** masses of the second and first fibers at \(w=w_{4095}\) is exactly \(t(g)=w^{-S(g)}\). Adding \(1_C\) maps their conditional named Gibbs laws onto one another, including the joint law of all remaining sites. The programmed posterior probability of selecting the second fiber is \(f_t(x)=tx/(1-x+tx)\). Since the \(J\) rows are independent, \(S(g)\) is a sum of \(j\) independent fair signs. Translation by \(1_C\) reverses its sign even without the independence hypothesis. [Executable packing, odds and word draw](../experiments/two_fixed_quantum_programs_on_named_sat_site_neighborhoods.py)

Let \(P_x\) be the resulting *marginal canonical word law*, discarding \(g\). For every \(b>0\),
\[
 P_0(S(y)\ge b)-P_x(S(y)\ge b)
 =\mathbb E_g\!\left[1_{\{S(g)\ge b\}}
       \big(f_{w^{-S(g)}}(x)-f_{w^{S(g)}}(x)\big)\right].          \tag{1}
\]
Pair the frame \(g\) with \(g+1_C\). On a switched draw in the first frame a positive event becomes negative; in its mate a negative event becomes positive. This observable uses only the emitted named word and the signed input. It can also be read from the full native completion retaining these all-odd exterior assignments under the known name map.

## Fixed accuracy and exact sampling

Charge only calls for fresh unknown states. Allow arbitrary processing and complete ordinary reference information free of charge. Couple an algorithm on \(\rho_0\) to its experiment on \(\rho_x\) until the first rare basis preparation. If its number of calls at zero is \(T\), any output probability changes by at most \(x\mathbb E_0T\), since the baseline transcript is independent of the hypothetical Bernoulli marks. This also applies to collective measurements and a frame-dependent stopping rule.

For \(j\ge64\), take \(b=\sqrt j/2\), \(a=\lfloor\sqrt j/4\rfloor\), and \(x=w^a/(1+w^a)\). The second and fourth moments of \(S\) are \(j\) and \(3j^2-2j\). Cauchy–Schwarz on \(S^2\) above \(j/4\), followed by symmetry, gives \(\Pr(S\ge b)\ge3/32\). On that event the difference inside (1) is at least \(3/4\), using \(w\le1/2\), \(b\ge4\) and \(b-a\ge2\). Giving each output law total variation error at most \(1/100\) leaves an event probability difference greater than \(1/20\). Thus \(\mathbb E_0T\ge w^{-a}/20\). Only these two fixed states need be compared for this lower bound.

For the matching upper rate, on \(|S|>10\sqrt j\) use the ordinary first-fiber draw. This costs at most \(1/100\) in average total variation by the second moment. On the other frames normalize the measured bit by rejecting it in proportion to its known fiber mass, with the larger mass accepted certainly. The expected number of program calls on that frame is at most \(\max(t,1/t)\le w^{-10\sqrt j}\) for every \(x\). Add \(1_C\) to an independent first-fiber draw if the accepted bit is one. Thus the logarithm of the minimax expected copy count for constant accuracy \(1/100\) is \(\Theta(\sqrt j)\). The upper assumes the ordinary conditional word is available, or permits unbounded classical computation to draw it. With \(s=\lceil\log^4(m+2)\rceil\), even the approximate copy cost is superpolynomial.

For exact output for *every unknown* \(x\in[0,1]\), divide (1) at \(S>0\) by \(x\) and let \(x\) decrease to zero. The finite sum gives
\[
 \mathbb E_0T\ge \mathbb E[1_{S>0}(w^{-S}-w^S)]
          \ge \mathbb E w^{-S}-1
          =\left(\frac{w+w^{-1}}2\right)^j-1 .
\]
For the middle inequality use \(w^S\le1\) on \(S>0\) and sign symmetry. Using the exact rejection rule on every frame costs at most \(\mathbb E\max(w^S,w^{-S})\le2\mathbb E w^{-S}\) uniformly in \(x\). These rates price the unknown-state copies even after averaging away the private frame; they do not charge for ordinary Gibbs data. For experiments granting the inverse of a coherent preparation the fresh-copy coupling does not apply.

## The sharp accuracy dependence

Write \({\cal C}_j(\epsilon)\) for the smallest worst-case expected number of fresh copies over \(x\), granting free ordinary conditional computations. Let \(\Phi\) denote the standard normal distribution function. At every fixed \(0<\epsilon<1/4\) the leading rate is
\[
  \lim_{j\to\infty}\frac{\log{\cal C}_j(\epsilon)}{\sqrt j}
       =\log(1/w)\,\Phi^{-1}(1-2\epsilon).                       \tag{2}
\]
The upper bound even returns the joint frame and word. The lower holds for the canonical word alone.

For an integer cutoff \(b\), use exact two-fiber rejection on \(|S|\le b\). For \(S>b\), mix the forced second bit equally with one ordinary measurement of the program. For \(S<-b\) mix the forced first bit equally with that measurement. On a positive/negative frame pair the two approximating probabilities are \((1+x)/2\) and \(x/2\). Their errors are at most \((1-x)/2\) and \(x/2\), respectively, because the two true posterior probabilities are in \([x,1]\) and \([0,x]\). Ordinary conditional word generation preserves these probability errors. Consequently the joint total variation is at most \(\Pr(S>b)/2\). This bound uses the same fixed \(x\) across frames. Take the smallest nonnegative \(b\) with \(\Pr(S>b)\le2\epsilon\). The expected cost is at most \(w^{-b}\), including the tail rule. For the fair binomial this cutoff divided by \(\sqrt j\) tends to \(\Phi^{-1}(1-2\epsilon)\). Indeed the characteristic function of \(S/\sqrt j\) is \(\cos(t/\sqrt j)^j\to e^{-t^2/2}\); the normal limit has a continuous strictly increasing distribution function.

Conversely choose \(0<a<\Phi^{-1}(1-2\epsilon)\) and \(x_j=w^{a\sqrt j}/(1+w^{a\sqrt j})\). In (1) use the event \(S(y)>0\). Its probability difference tends to \(1-\Phi(a)>2\epsilon\). To see the limit, on \(S/\sqrt j>a+\delta\) the first posterior tends uniformly to one; on \(0<S/\sqrt j<a-\delta\) it tends uniformly to zero. The second posterior on positive \(S\) tends uniformly to zero. The normal limit bounds the intervening probability and then \(\delta\) decreases to zero. The stopped-copy coupling forces \(\mathbb E_0T\ge c_a/x_j\) at all large \(j\) for a constant \(c_a>0\). Sending \(a\) up to the displayed quantile proves (2).

For exact sampling of the joint frame and word one can remove the earlier factor of two. The rejection rule's conditional mean cost at a fixed frame is the reciprocal of an affine function of \(x\), hence convex. After averaging it has equal endpoint values by frame symmetry, so its maximum is its cost at zero, \(\mathbb E\max(1,w^{-S})\). At a fixed frame exactness for all \(x\) forces at least \(t(g)\) expected copies at zero by the derivative at zero of the posterior. At least one copy is necessary at that frame because the outputs at \(x=0\) and \(x=1\) have disjoint supports. This proves exact optimality for joint output when the given independent frame must be respected. For the weaker canonical marginal task the proved lower is at least \(\mathbb E w^{-S}-1\) and the attainable joint upper is at most \(\mathbb E w^{-S}+1/2\). Its exact minimax cost is therefore \(((w+w^{-1})/2)^j+O(1)\).

For the frame-discarded task, the smallest error attainable with **zero** unknown-state copies is exactly
\[
 \frac12\,\mathbb E\!\left[1_{S>0}\frac{w^{-S}-1}{w^{-S}+1}\right]
 \ \longrightarrow\ \frac14 .
\]
Indeed the two orientations in every unordered fiber pair start with equal mass. Given that pair, their ordinary exterior conditional is common up to the fixed flip. The heavier orientation's probability at \(x\) is \((1+\Delta_t(x))/2\), where \(t=w^{-|S|}\ge1\) and \(\Delta_t=f_t-f_{1/t}\). The function \(\Delta_t=(t-t^{-1})u/[1+(t+t^{-1}-2)u]\) increases in \(u=x(1-x)\). Consequently every orientation probability lies between its values at \(x=0\) and \(x=1/2\). The midpoint of those two known canonical laws has worst error half their total variation, attained at either endpoint, and the triangle inequality supplies the converse. Pairing the frames yields the formula above. Ties have zero contribution. The limit follows from the same normal limit.

## Native and addressed controls

Each of the two fibers is a coordinate pin on at most \(60j\) sites. At this weight every such fiber has ordinary Gibbs probability at least \((1+256^{128})^{-60j}\) on every frame, by the single-site conditional floor. Thus each conditional word law and every mixture of them assigns the native bad event at most
\[
       (1+256^{128})^{60j}e^{-0.000030m}.
\]
This is exponentially small when \(j=o(m)\), on the typical clean or noisy original restriction and its generalization event. For either program, a word drawn from the public first fiber already passes at that rate. Generating the particular unknown programmed distribution is what the copy test prices.

At a fixed frame all errors outside \(J\) have the same law under both fibers. Given the ordinary first-fiber row responses, returning them at a uniformly random included address costs zero unknown-state copies and has average absolute error at most \(j/m\) for any \(x\). If only the *mean over all addresses* and frames is compared, the absolute change is at most \(\sqrt j/(2m)\). Its signed numerator is \(-\mathbb E[S f_{w^{-S}}(x)]\), whose magnitude is at most \(\mathbb E[1_{S>0}S]\) by the paired-frame formula. Efficient ordinary conditional sampling on arbitrary received inputs is a separate computational question.

The finite checker enumerated 36,864 joint frame and site atoms and 18 event differences with the frame erased. It checked 1,560 binomial terms through 160 affected rows at three strengths and twelve positive-tail tests. Fifty exact binomial cutoffs through 4,096 rows and 1,122 paired probabilities also verified the truncated rule and the optimal zero-copy midpoint. On two relabeled 240-site inputs it recovered 250 retained signed rows with one observed flip. The two chosen sites affected 124 independent rows on the bare print and 125 on the decorated print. Only two unpinned sites remained on each fixture. All 64 checked signed fiber atoms agreed on the mass ratio and the conditional exterior distribution. Four exact conditional draws on each printer were restored and scored against all 145,920 or 192,000 printed clauses. The bare scores were 726, 782, 728 and 691, and the decorated scores were 707, 712, 666 and 756. The strict cutoff was 720. Extreme and middle frames were deliberately constructed to test the odds. These are finite controls of the full output; the growing passage theorem requires the folded generalization event. [Exact canonical marginals and native scores](../experiments/check_copy_prices_on_buffered_true_sat_sites.py)
