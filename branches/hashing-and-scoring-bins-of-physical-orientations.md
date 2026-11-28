# Choosing bins for matched physical orientations

On the \(2m\)-edge unsigned physical path condition each matched pair of edge parities to differ. The left orientations have an everywhere positive law \(p\) on \(N=2^m\) words, and the right orientations are their complements. Each proposal chart emits its two orientation lists independently. With \(R=2^b\le N\) charts, a random full-rank binary linear hash chooses bins without any evaluations of \(p\). At every original fixed strength and layout, its bins support a menu whose expected second moment is within
\[
           1+\frac{(R-1)(F-1)}{N-1},\qquad F<2^{m/100},
\]
times the best possible \(R\)-chart moment, for \(m\ge1\). This factor tends to one whenever \(R F/N\to0\). The hash determines which orientations share a chart. The probabilities inside the chart involve the fractional power \(p_u^{2/3}\).

At the other end of the range, when the supplied bins have polynomially many elements each, the published matched sampler and deterministic physical scores suffice to generate a menu with cost within \(1+\varepsilon\) of the optimum for **that partition**, without storing a table of all bins. These two guarantees concern different costs, respectively the choice of the partition and the implementation of its probabilities. [Target sampler, scores and finite-chart formula](sampling-disjoint-tables-of-physical-path-parities.md)

## An exact collision identity for the proposal

Write \(S=\sum_u p_u^{2/3}\), \(q_u=p_u^{2/3}/S\) and \(C_1=S^3\). For any partition, draw a bin \(B\) with probability \(q(B)=\sum_{u\in B}q_u\). Conditional on it draw two independent words from \(q(\cdot\mid B)\), and complement the second one. At a target orientation \(u\) the proposal mass is \(q_u^2/q(B)\). Use the physical conditional for individual edge parities to finish the draw. Its full relative second moment is exactly
\[
       \sum_B\sum_{u\in B}\frac{p_u^2q(B)}{q_u^2}
            = C_1\sum_B q(B)^2 .                                      \tag{1}
\]
The physical completion also works on the off-diagonal proposals. It conditions the base path on the emitted individual parities; all target-supported words then have the correct microscopic conditional. If a sampler of \(q\) is supplied, one implementation draws the first word, records its bin, and tries independent words from \(q\) until the second one has the same bin. Averaged over the first draw, the expected number of second-word attempts is the number of occupied bins. The physical tilt theorem used below supplies the required independent draws on the opposed-pair path.

Let \(h\) be a uniform full-rank \(b\)-by-\(m\) binary matrix and use \(B=h^{-1}(y)\). Every nonzero binary vector has the same chance \((N/R-1)/(N-1)\) to lie in its kernel, since the kernel has \(N/R-1\) nonzero elements and is invariant in law under invertible changes of coordinates. With \(J=\sum_u q_u^2\), summing (1) over ordered pairs gives
\[
    \frac{\mathbb E_h C(h)}{C_1/R}
       = 1+\frac{R-1}{N-1}(NJ-1).                                     \tag{2}
\]
Here \(C(h)\) is the explicit menu (1) for a single drawn hash used by every draw from that menu. The comparison uses \(C_R\ge C_1/R\), from the finite-menu partition formula. Also \(S\ge p_{\max}^{-1/3}\), so \(J\le\max_u q_u\le p_{\max}\). For the odd matched observations every orientation is equally likely in either homogeneous reference. The physical comparison gives \(p_{\max}\le F/N\), proving the displayed bound. For any \(\delta>0\), the chance over the choice of a fixed hash that the menu exceeds \((1+\delta)C_R\) is at most \((R-1)(F-1)/[\delta(N-1)]\) by Markov on its nonnegative excess over \(C_1/R\). The bound is per supplied physical input. Full-rank rows can be sampled by elimination, appending uniform rows until \(b\) independent rows have been obtained. [All-layout physical comparison](sampling-disjoint-tables-of-physical-path-parities.md)

## Generating the tilted menu for a partition with small bins

Suppose the bin of any supplied word can be identified and its members enumerated in time polynomial in the input and \(L\), with at most \(L\) orientations per bin. A full-rank hash has \(L=2^{m-b}\) and its fibers can be enumerated by binary elimination. Assume \(0<\varepsilon\le1\), and put \(\delta=\varepsilon/32,\ \sigma=1+\delta\). Use deterministic relative scores \(a_u\) such that the ratios \(a_u/p_u\) within a bin differ by a factor at most \(\rho=\sigma^2\). A common unknown scale within each bin is immaterial. For the actual physical path, draw the left word by the matched sampler and evaluate its possible values by the individual-edge relative counts: an orientation fixes both members of every pair. Positive unnormalized constrained masses thus suffice as scores. The count precision can be reduced by a constant factor when a ratio is used. [Sampling and scoring operations](sampling-disjoint-tables-of-physical-path-parities.md)

For any bin let \(P_B=\sum_{u\in B}p_u\), \(g_B=(\sum_{u\in B}p_u^{2/3})^{3/2}\), and \(d_B=g_B/P_B\). The optimal menu on these bins gives \(B\) weight proportional to \(g_B\), by the finite-chart theorem. Its two within-bin marginals use weights \(p_u^{2/3}\). Since \(d_B=(\sum_{u\in B}(p_u/P_B)^{2/3})^{3/2}\), it lies between one and \(\sqrt L\).

1. Draw a fresh target orientation and retain its bin. Compute \(w_u=a_u/\sum_{v\in B}a_v\) over that bin alone.
2. Round each \(w_u^{2/3}\) down to a positive rational \(b_u\) within factor \(\sigma\), and round \((\sum b_u)^{3/2}\) down to a rational \(t_B\) within the same factor. Accept this bin with probability \(t_B/\lceil\sqrt L\rceil\). On rejection restart with a fresh target orientation.
3. Emit independent words on the two sides, each with local weights \(b_u\), complementing the second word. Complete the physical variables given their emitted individually pinned edge parities.

The unrounded value computed from the normalized score vector lies in \([1,\sqrt L]\), so each trial accepts with probability at least \(\sigma^{-5/2}/\lceil\sqrt L\rceil\). Compared with \(d_B\), the value \(t_B\) lies in \([d_B/(\rho\sigma^{5/2}),\,\rho d_B]\). To see this, each \(w_u\) is within a factor \(\rho\) of \(p_u/P_B\). The outer power cancels the inner power in this distortion; rounding both powers costs at most \(\sigma^{5/2}\). The accepted bin weight is proportional to \(P_Bt_B\). After normalization it is at least \(\sigma^{-5/2}\rho^{-2}\) times the optimal weight. Within each bin the local marginal is at least \(\sigma^{-1}\rho^{-2/3}\) times the optimal one, by comparing the largest and smallest ratios of unnormalized local weights. Applying that bound to each independent side gives
\[
     C_{\rm generated}\le \sigma^{9/2}\rho^{10/3} C_{\rm partition}
           \le (1+\varepsilon/32)^{67/6} C_{\rm partition}
           \le(1+\varepsilon) C_{\rm partition}.
\]
The last inequality uses \(\log(1+\varepsilon)\ge\varepsilon\log 2\) on \([0,1]\). Positive rational powers needed only to relative precision can be bracketed by integer comparisons after clearing denominators, at polynomial bit cost. All randomized decisions then use exact rational probabilities. No enumeration of other bins is needed. In particular this implementation takes expected polynomial time for \(m-b=O(\log m)\) and inverse-polynomial \(\varepsilon\). It optimizes the specified partition to this tolerance; finding the best unrestricted partition is a different operation.

There is also a randomized relative score for the generated proposal when the physical orientation probabilities are available at a common global normalization. Let \(a_B=t_B/\lceil\sqrt L\rceil\) be the implemented rational acceptance and \(\ell_B\) the implemented local marginal. For words \(i,j\in B\), before complementing the right word the emitted mass is \(P_Ba_B\ell_B(i)\ell_B(j)/\alpha\), with \(\alpha\) the mean acceptance of a fresh trial. Different bins give zero. Sum the \(L\) or fewer individual orientation mass enclosures for \(P_B\), dividing by the matched normalizer. The other three factors in the numerator are exactly rational. Independent repetitions of just the bin acceptance trial estimate \(\alpha\) to relative error \(\nu\) with failure probability at most \(\beta\) in \(O(\lceil\sqrt L\rceil\,\nu^{-2}\log(2/\beta))\) trials by multiplicative Chernoff, for fixed upper bound one on \(\varepsilon\). Allocating a constant fraction of the requested relative tolerance to each enclosure gives a randomized relative estimate of the full normalized atom after multiplying by the individual-edge physical conditional score.

## Attaining the optimum of a specified partition from exact tilted draws

Assume fresh independent exact draws from \(q_u=p_u^{2/3}/S\) and a procedure that returns the bin of a supplied word. Write \(x_B=q(B)>0\) for the masses of the \(R\) occupied bins and \(Z=\sum_B x_B^{3/2}\). The fixed-partition optimum assigns bin \(B\) probability \(x_B^{3/2}/Z\) and draws each side independently from \(q(\cdot\mid B)\). This follows from the finite partition formula since \((\sum_{u\in B}p_u^{2/3})^{3/2}=S^{3/2}x_B^{3/2}\). The best full second moment for these bins, using the physical conditional after emitting both words, is \(C_1 Z^2\).

Draw a word \(u\) and keep its bin \(B\). Draw fresh words until one belongs to \(B\), then return \(u\) and that word. After the \(j\)-th miss, abandon the attempt with probability \(1/(2j)\) and restart from a fresh first word. Complement the returned second word for the opposed-pair problem. All decisions use bin labels and integer coins.

At bin mass \(x\), the probability of reaching fresh draw \(j\) is \((1-x)^{j-1}a_{j-1}\), where \(a_k=\prod_{i=1}^k(1-1/(2i))=\binom{2k}{k}/4^k\). By the binomial series the expected number of fresh draws is \(x^{-1/2}\). Multiplying by the success probability \(x\) of each reached draw gives acceptance probability \(\sqrt{x}\). The first word influences the race only through its bin. The successful word has conditional distribution \(q(\cdot\mid B)\) at every possible success time. Hence the returned words are independent given \(B\), including after the restarts. The exact mean number of \(q\) draws is
\[
      \frac{1+\sum_B\sqrt{x_B}}{Z}\ \le\ R+\sqrt R .
\]
Cauchy–Schwarz bounds the numerator and Jensen gives \(Z\ge R^{-1/2}\). Equal bin masses attain the bound for this algorithm. Integer counter and coin overhead is polynomial even with tiny bins. At step \(j\) it costs \(O(\log^2(j+1))\) expected bit operations, and \(a_{j-1}\log^2(j+1)\) is bounded. Summing the remaining geometric tail costs \(O(1/x)\) at bin mass \(x\), or \(O(R^{3/2})\) over all attempts. Polynomially many efficiently identifiable bins therefore suffice for expected-polynomial implementation when a tilted draw has expected-polynomial cost. For full-rank hashes the same exact menu inherits the expectation and upper-tail comparisons in (2), since it minimizes cost for each chosen partition.

The acceptance trials also estimate the optimum value. For \(0<\varepsilon,\beta<1/2\), \(O(\sqrt R\,\varepsilon^{-2}\log(1/\beta))\) independent trials estimate \(Z\) within relative error \(\varepsilon\) with probability at least \(1-\beta\). They use \(O((R+\sqrt R)\varepsilon^{-2}\log(1/\beta))\) tilted draws in expectation. A relative estimate of \(C_1\) then gives one of \(C_1 Z^2\) by splitting the error budget.

For two supplied words \(u,v\) in the same bin, the normalized orientation score before complementing \(v\) is \(q_uq_v/(Z\sqrt{x_B})\). Different bins have score zero. With relative scores for \(q_u,q_v\), the remaining factor \(x_B\) can be estimated from fresh membership trials, for instance by counting draws to \(O(\varepsilon^{-2}\log(1/\beta))\) hits and using the negative-binomial tail bounds. This requires \(O(x_B^{-1}\varepsilon^{-2}\log(1/\beta))\) draws in expectation. Averaging \(1/x_B\) over bins of *generated* outputs gives \(\sum_B\sqrt{x_B}/Z\le R\). There is also a bound for *every supplied* bin of a rank-\(b\) binary hash if both values of every bit have conditional probability at least \(c>0\) under \(q\) given all other bits. Fix the nonpivot columns. The desired hash then specifies exactly one sequence for the \(b\) pivot bits. The same lower bound holds under partial pins by averaging over completions, so every fiber has mass at least \(c^b\). A fixed \(c\) and polynomial \(2^b\) give polynomial scoring time even on a supplied rare orientation pair. Multiplying by the physical conditional score gives the corresponding full atom score.

Pointwise approximate tilted draws also suffice for an approximate optimum. If an implemented law \(\widehat q\) satisfies \(e^{-h}\le\widehat q_u/q_u\le e^h\), the same inequalities hold for each bin mass, and the corresponding bounds for \(\widehat Z/Z\) have exponent \(3h/2\). The displayed two-word score then changes by at most a factor \(e^{4h}\) in either direction. With exact physical completion this bounds the resulting second moment by \(e^{4h}\) times the fixed-partition optimum.

On the unsigned 24-copy physical path with disjoint opposed pairs, the signed tilt theorem supplies exact draws, relative tilted atom scores and \(c=1/3\) at every original fixed strength and private order. Thus the exact optimal menu for polynomially many efficiently identifiable bins takes expected polynomial time on this family. At a rank-\(b\) hash the worst supplied same-bin score costs at most \(3^b\) expected membership trials per requested hit. This result concerns the specified matched path and partition. [Physical tilted draws](drawing-fractional-powers-of-physical-matching-orientations.md) · [Executable partition sampler and controls](../experiments/exact_partition_menu.py)

## The cost of scoring a specified output for two clause-defined bins

Fix the unsigned matched physical path at any of the original strengths and choose one public private order and matching for each length. For every input formula the physical target and the output to be scored depend only on its size. The formula enters through the rule assigning an orientation to one of two bins. A deterministic polynomial-time factor-two approximation to the normalized probability of that supplied output under the optimal fixed-partition proposal would imply \(\mathrm P=\mathrm{NP}\). The reduction uses two scores and allows the bin containing the output to be specified by a CNF of width at most three.

Let \(q_*=q(0^m)\). For a bin containing \(0^m\) of mass \(x\), put \(Z(x)=x^{3/2}+(1-x)^{3/2}\). The proposal probability of \((0^m,0^m)\) before complementing its second word is \(q_*^2/(Z(x)\sqrt{x})\). The reference partition gives the zero word its own bin of mass \(q_*\). Thus the ratio of the supplied-output score to its reference score is
\[
             \frac{Z(q_*)}{Z(x)}\sqrt{\frac{q_*}{x}},
             \qquad 2^{-1/2}\le Z(x)\le1.
\]
The same ratio holds for one explicit complete microscopic output. Give every left edge zero parity and give each right edge exactly one output bit equal to one. Set the other Boolean bits and all ternary colors to zero on the path with free parents. At equal zero colors each ordinary microscopic factor is 342 and the one shifted spacer contributes 341. Both proposals use the same physical conditional at these parities, so its positive mass cancels. [Native microscopic controls](../experiments/specified_bin_atom_scores.py)

Given a 3-CNF \(F\) on \(d\) bits with \(s\) clauses, take \(k=1+d+s\) core bits and \(m=3k+24\) total orientation bits. The core comprises a flag \(f\), the input bits and one helper \(z\) per clause. For each original \((\ell_1\vee\ell_2\vee\ell_3)\) impose
\[
          (\neg f\vee\ell_1\vee z)\ \wedge\
          (\neg z\vee\ell_2\vee\ell_3).
\]
Also impose \((f\vee\neg y)\) on each bit \(y\ne f\), including every padding bit. Use satisfaction of this printed formula as the bin label. With \(f=0\), only the zero word qualifies. With \(f=1\), every qualifying assignment projects to a witness of \(F\), and every witness extends by fixed helper bits with all padding free. The other bin always contains a word with \(f=0\) and a nonzero padding bit. The reference singleton is itself specified by negative unit clauses.

The tilt theorem bounds the probability of either bit value between \(1/3\) and \(2/3\) under arbitrary previous pins. Hence \(q_*\le(2/3)^m\), while every feasible assignment to the \(k\) core bits has cylinder mass at least \(3^{-k}\). When \(F\) is unsatisfiable the two scores coincide. When \(F\) is satisfiable their ratio is at most
\[
    \sqrt 2\,\sqrt{(2/3)^{3k+24}3^k}
        =\sqrt 2\,(2/3)^{12}(8/9)^{k/2}<1/64 .
\]
Two factor-two scores therefore give a ratio at least \(1/4\) on NO and below \(1/16\) on YES. Comparing with \(1/8\) decides SAT. The construction and the two queries have polynomial size. A bounded-error polynomial-time quantum evaluator with the same guarantee on every supplied output would put SAT in BQP after amplification, which would give \(\mathrm P=\mathrm{NP}\) under \(\mathrm P=\mathrm{BQP}\). Such an evaluator remains an assumption.

This is an obstruction to scoring a specified rare output with a formula-defined bin rule. The exact two-bin draw above takes at most \(2+\sqrt2\) expected tilted draws on the very same inputs. Relative scoring in expectation over generated outputs and the estimate of the optimum value \(C_1Z(x)^2\) retain their stated guarantees. For a linear hash of logarithmic rank, the deterministic tilt theorem supplies relative scores for every bin and tilted atom. Summing the \(2^b\) positive bin weights to compute \(Z\) and substituting in the two-word formula gives deterministic relative scores for every supplied supported output of that menu. [Deterministic affine-bin scores](deterministic-scores-for-fractional-matching-orientations.md)

## Finite checks

Run `python3 -B experiments/hashing_physical_path_orientations.py`. Using rational target weights proportional to cubes gives rational tilted weights and exact diagonal costs. The script checks 5,581 hash menus, including 3,202 full-rank matrices, 36 exact collision means and 144 tail bounds. [Hash controls](../experiments/hashing_physical_path_orientations.py)

Run `python3 -B experiments/tilting_small_orientation_bins.py` for the sampler. The physical entry point `prepare_odd_matching_draw` accepts the decoded body, pairs of edges in internal parent indices, a bin enumerator, (L) and the desired tolerance. It uses the matched draw and the lower endpoint of the individual-parity count interval, then returns all named bits and colors under the proposal. Its finite controls include 36 diagonal probabilities, six comparisons to the fixed-partition optimum, 144 paired draws and ten named full physical draws with their microscopic atom weights on a two-copy fixture. [Sampler and controls](../experiments/tilting_small_orientation_bins.py)
