# A parity-loss saddle for strict repair on the original vote layers

At the published fixed degree \(D=1536\cdot128^2\), the fraction of failed parity rows and three input-recoverable correlations give an all-time test for the original strict repair. On the good ordinary random layers, once parity loss is at most \(0.48849s\), two outcomes are possible. On the low-correlation side every subsequent visit fails the original OR verifier, including all four translated readouts. On the high-correlation side every schedule run to completion reaches an exact planted translation and the four readouts include a perfect word. The test is uniform over all initial words, legal choices, variable switches and allowed matching errors. The argument also applies to larger fixed degrees in the published packet schedule. [Ordinary signed layers and recovery of the four translations](which-pair-directions-identify-the-original-vote-types.md) · [The earlier clock-time obstruction](early-strict-repair-on-unsubdivided-vote-layers.md)

There are \(n\) sites per shore and \(s=Dn\) signed rows. An even translation of the wrong vote has a basin containing every start at distance at most \(n/8\), measured over all \(3n\) sites. Independent flips of \(4.8\%\) of the sites in expectation also stay in the failing region with probability \(1-\exp[-\Omega(n)]\). These statements permit every strict schedule for arbitrarily long observation. The original balanced random construction with any prescribed fixed incidence girth has the required properties with conditional probability tending to one.

## The separating surface

In the planted frame put \(a_i\) equal to the mean spin on shore \(i\) and \(c_i\) equal to its mean spin times the hidden type sign. Write \(r=(|a_1a_2a_3|)^{1/3}\) and \(r_*=(1+\sqrt{32})^{-1}\). The exact printed votes and the binary pair kernels recover the original unordered halves on typical scopes. Any perfect candidate in the eight-word list fixes a planted frame. The absolute correlations are independent of its even translation. The syndrome and the four ordinary losses are computed directly from the signed input. [The binary pair-kernel certificate](which-pair-directions-identify-the-original-vote-types.md)

The expected clean parity loss per row at a fixed word is
\[
 \phi=\tfrac12(1-\prod_i a_i-\tfrac1{32}\prod_i c_i).
\]
For this word, give each slot of each layer/type/shore column an independent bit with its prescribed half-shore density. Conditioning each column to have its exact count gives the stub permutation law. Every count is a binomial mode of probability at least \(1/(6n+1)\), and there are \(D/2\) columns. Before conditioning, the row predicates are independent. Hoeffding and a union bound over all \(2^{3n}\) words bound the probability of any clean deviation above \(\delta=1/4800\) by
\[
 2(6n+1)^{D/2}\exp[(3\log 2-2D\delta^2)n]=\exp[-\Omega_D(n)].
\]
An arbitrary matching changes the normalized syndrome by at most \(1/D\). All unmarked reserved signs keep the same parity equation. The earlier simultaneous expansion event and the fixed-girth conditioning preserve these asymptotics. [Original typed permutation construction and girth argument](signed-literal-votes-at-a-wrong-parity-minimum.md)

Since \(|a_i|+|c_i|\le1\), Hölder gives \(r+|\prod c_i|^{1/3}\le1\). The resulting lower envelope for \(\phi\) is
\[
 h(r)=\tfrac12[1-r^3-(1-r)^3/32].
\]
Its unique maximum is \(h(r_*)=(1-r_*^2)/2=0.4887168098\ldots\). The bound is attained throughout the continuous profile space by \(a_i=r,\ c_i=1-r\) on all three shores. One cuts a fraction \(r\) of the type-one half on each shore toward the planting while fixing its type-zero half. Thus the value at the saddle is also the minimum possible maximum of the **mean** parity loss over continuous profiles joining these two orientations. A strict one-bit path changes \(|\prod a_i|\) by at most \(2/n\) at each step. A path crossing \(r_*\) therefore visits a word with parity loss at least \([h(r_*)-\delta-1/D-o(1)]s>0.48849s\). A word at or below the cutoff stays on its original side forever. Every ordinary pass has \(\prod a_i>1/9>r_*^3\), uniformly over the matching and all even translations. This proves the low-side conclusion. [Original signed verifier inequality](pinning-one-vote-color-on-switched-matching-sources.md)

For the \(n/8\) ball, let \(x_i\) be twice the fraction of shore \(i\) edited from the even vote orientation. Then \(\sum x_i\le1/4,\ |a_i|\le x_i\), and \(\prod c_i=\prod(1-x_i)\). For positive \(x_i\), \(\sum_{i<j}x_ix_j\ge9\prod x_i/\sum x_i\ge33\prod x_i\), also valid by continuity if a coordinate vanishes. Consequently
\[
 \phi\le\tfrac{31}{64}+\tfrac1{64}\sum_i x_i
 \le\tfrac{31}{64}+\tfrac1{256}.
\]
Adding \(\delta+1/D\) still gives less than \(0.48849\). Also \(r\le1/12<r_*\). For independent flips with probability \(\gamma=0.048\), the clean expected parity loss on **any fixed layout** is \([1-(1-2\gamma)^3/32]s/2\), because every even vote has clean syndrome \(31s/64\). One changed site affects at most \(D\) rows. Bounded differences thus place the actual syndrome below \(0.48849s\) except with exponentially small probability, even allowing the additive \(s/D\) for matching changes. The three planted means are centered sums of independent bounded signs and \(r<r_*\) with the same guarantee.

## Every terminal word on the planted side is a translation of the planting

For a signed word of normalized parity cost at most \(0.48849\) and \(r>r_*\), necessarily \(r>0.157\). Indeed \(h\) decreases above \(r_*\) and \(h(0.157)-\delta-1/D>0.48849\). The planted product must be positive, since a negative product there would give the larger lower bound \([1+r^3-(1-r)^3/32]/2-\delta-1/D\). Choose an even translation to make the three \(a_i\) positive. This keeps the parity dynamics unchanged.

Write \(S\) for the erroneous sites in this frame. Sum the decreases in parity loss from flipping each \(v\in S\) separately. For clean rows the resulting gain \(G\) is the sum of row contributions \(0,1,-2,3\) according as a row meets \(S\) in zero, one, two or three sites. In particular \(G=D|S|-4N_2\), where \(N_2\) counts rows meeting \(S\) twice. Correct each erroneous site independently with small probability \(u\). Its new shore means and type contrasts in expectation are \(a_i+u(1-a_i)\) and \((1-u)c_i\). Differentiating the expected clean loss at zero gives the same total single-site gain,
\[
 \mathbb E G/s=\tfrac12\left[\sum_i(1-a_i)\prod_{j\ne i}a_j
                    -\tfrac3{32}\prod_i c_i\right]
 \ge \tfrac32(1-r)[r^2-(1-r)^2/32].
\]
The inequality uses \(\sum 1/a_i\ge3/r\) and Hölder. The independent slot calculation gives the derivative exactly because every row has three distinct sites.

Hoeffding for the independent row contributions of range five, followed by the same conditioning and union bound, gives \(|G-\mathbb E G|\le s/800\) simultaneously for all words with probability tending to one. Here \(2D/(25\cdot800^2)>3\log2\). A matching changes the sum by at most \(6n\). For \(0.157\le r\le1/4\), bound \(1-r\) below by \(3/4\) and the bracket by its value at \(0.157\). For \(1/4\le r\le0.94\), use \(1-r\ge0.06\) and its bracket at \(1/4\). Both bounds exceed \(1/800+6/D\). Thus at least one erroneous site is strictly legal throughout this range.

For \(r>0.94\), \(k=|S|=(3-\sum a_i)n/2<0.09n\). With probability tending to one, every nonempty such \(S\) has \(N_2\le Dk/5\). Below \(2^{-16}n\) this follows from the earlier uniform bound of \(Dk/256\) multiply hit incidences. Above that size, put \(p_i=|S\cap i|/n\). The expectation of \(N_2\) is at most the expectation of the number of contained endpoint pairs, namely \(s\sum_{i<j}p_ip_j\le Dk^2/(3n)\le0.03Dk\). The two marginal type signs are exactly uniform on each pair of shores. Before slot conditioning the row indicators are independent, so the probability \(N_2\ge Dk/5\) is at most \((0.15e)^{Dk/5}\). The polynomial conditioning factor and \((3e\,2^{16})^k\) supports at size \(k\) preserve exponential decay. Each site of \(S\) meets at most one matched row, which changes its gain by at most two. The measured gain is therefore at least \((D/5-2)k>0\) whenever \(k>0\). A terminal in this invariant region has \(S=\varnothing\). At a planted translation only the matching can fail parity, so every site is strictly stable. The four original readouts include the switched zero witness.

The two outcomes are decidable at each visit from the original input on the stated typical ensemble. One can compare \(r^3\) with the fixed algebraic value \(r_*^3\) using exact arithmetic. The all-time classification leaves trajectories above the empirical energy threshold open.

## Finite literal controls

All 18,564 six-half edit profiles inside the \(n/8\) ball at \(n=96\) obey the stated mean bound, with equality attained. A complete tensor allocation on four sites per shore gives 6,144 canonical signed rows. Across all 4,096 words the exact parity and gain profiles and \(D|S|-4N_2\) agree with the printed data. The literal verifier has 100 passing words. Searching every strict transition gives 3,236 starting words with some passing continuation under the four translated readouts.

On the ordinary seed-319 one-packet inputs of degree 1,536, tape 511 gives the following results. Each width uses all 288 numerical starts with the published negative-coordinate tolerance. The last column counts starts whose trace passes at or after a visit satisfying the numerical low-side filter.

| Sites per shore | Literal rows | Starts with a pass | Starts visiting the low-side filter | Starts with a later pass |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 12,288 | 224 | 96 | 32 |
| 16 | 24,576 | 224 | 100 | 36 |
| 32 | 49,152 | 224 | 164 | 100 |
| 64 | 98,304 | 220 | 144 | 76 |

These explicit passages test both finite-width and degree qualifications. At the published high fixed degree the uniform deviation and vanishing single-flip spacing enter the proof. The measurements do not estimate the large-width success probability of the entire spectral menu. [Threshold certificate and signed-row replay](../experiments/check_saddle_for_strict_repair_on_vote_layers.py)
