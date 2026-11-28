# Thermal output errors reduce the repair budget on the XOR star chain

On the chain of \(k\) three-leaf stars, put each internal bridge output on its two centers' side of the balanced cut. Opposite halves exchange the center and leaf sides. Draw the \(4k\) vertex bits fairly and independently. Each of the \(4k-1\) printed XOR outputs is its true value flipped independently with fixed probability \(0<p<1/2\). This is the isolated active packet law \(P_p\). A component of the proposal draws its two complete sides independently and may then change up to \(r\) printed bits after seeing both sides. The proposal may mix polynomially many components. Write \(C(P,Q)=\sum_y P(y)^2/Q(y)\). [Clean threshold and cut](center-side-bridges-on-the-xor-star-chain.md) · [Private XOR packets](source-edits-on-a-chain-of-xor-stars.md)

Let \(\rho\) be the clean leading edit threshold of this cut, \(c=\sqrt2-1\), \(s=1-2p\), and \(g(u)=\sqrt{1+u}-1\). Put
\[
\begin{split}
L(p)&=\max\{\rho-4p,\;g(s)+g(s^3),\;g((3s-s^3)/2)\},\\
U(p)&=\min\{3s/2,\;\rho-cp/(1-p)\}.
\end{split}
\]
Every fixed edit density below \(L(p)\) gives exponential reverse second moment, even for polynomial mixtures. A cap \(U(p)k+O(1)\) suffices for polynomial moment. **Every fixed positive output error rate strictly lowers the sufficient density below the clean threshold.** The clean threshold is at least \(2(\sqrt2-1)+1/512>0.8303\). At \(p=1/3\), a single explicitly samplable and evaluable component needs only \(k/2+O(1)\) edits. Both bounds vanish linearly in \(1-2p\) as \(p\) increases to \(1/2\). The exact intermediate density and its extension to the original selector-coupled physical ring remain open. [Clean numerical interval](adjacent-xor-transport-gap.md)

## A one-component editor with evaluable probabilities

Draw every vertex fairly on its own side. Draw every internal bridge output there with its correct error rate. Draw fair independent bits for the remaining \(M=3k+1\) outputs, comprising all private leaf outputs and the between-half bridge. This is a cut product. Given the vertices, its \(M\) errors are independent fair bits. Let \(j\) be their count and use cap \(r=\lceil M(1/2-p)\rceil\). Choose an integer \(l\) uniformly between \(\max(0,j-r)\) and \(\min(M,j+r)\). To increase or decrease the count, flip a uniform subset of the required size among the available correct or incorrect outputs. The result is uniform among all error sets of its chosen size.

For every \(l\), the produced count probability \(q_l\) is at least the Bernoulli-\(p\) binomial probability at \(l\), divided by \((M+1)^2\). To see this, choose a count \(j\) nearest the fair mode among the integers within the radius of \(l\). If a fair mode is accessible, its probability is at least \(1/(M+1)\). Otherwise let \(x=l/M\) and \(\delta=1/2-p\). In the lower tail \(j/M\ge x+\delta\), both to the left of \(1/2\), and
\[
                 D(x+\delta\|1/2)\le D(x\|p).
\]
Both sides and their first derivatives agree at \(x=p\). On \(0<x<p\), the second derivative on the left is \(1/[(x+\delta)(1-x-\delta)]\), at most \(1/[x(1-x)]\). Continuity handles \(x=0\). In the upper tail \(1/2\le j/M\le x\), giving \(D(j/M\|1/2)\le D(x\|1/2)\le D(x\|p)\). The elementary binomial type bounds put fair mass at \(j\) at least \(e^{-M D(j/M\|1/2)}/(M+1)\) and target mass at \(l\) at most \(e^{-M D(x\|p)}\). They follow by evaluating the count at its own empirical parameter, where it is a mode, and changing the parameter. Drawing \(l\) from \(j\) costs at most one more factor \(M+1\). [Csiszár on type probabilities](https://doi.org/10.1109/18.720546)

The atom probabilities are \(q_l/\binom Ml\) times the exact vertex and internal-bridge probabilities. A one-dimensional binomial sum evaluates \(q_l\) in polynomial time. The resulting density dominates the target divided by \((M+1)^2\), including every rare error word, and \(C\le(M+1)^2\). At \(k=64,p=1/3\) the exact count sum gives \(C=6.93403905\ldots\) with a hard cap of 33 edits.

## Positive noise saves edits even at arbitrarily low error rate

The clean construction uses one optimal transport for each half, fair leaves kept throughout, and a fair between-half bridge guess. Its corresponding desired clean centers are uniform. Its mean total repair cost is at most \(\rho k+1/2\). Write \(D_v\) for its number of incorrect raw centers and \(D_o\) for its incorrect outputs. The two cut sides of the tentative word are independent. A first control adds identical independent Bernoulli-\(p\) noise to every output of both the tentative and edited words. This preserves every printed distance and carries the clean target to \(P_p\). Data processing for the relative second moment preserves the clean upper bound at the same cap. [Two half transports and translations](center-side-bridges-on-the-xor-star-chain.md#a-finite-formula-for-the-leading-threshold)

There is a uniform improvement. Each internal bridge guesses its desired center parity on the center side. On the opposite side, decode a second guess by taking the XOR of the two endpoint recoveries, each a tentative private output XOR its retained leaf. Assign distinct private leaves to the internal bridges incident to each center. The two guesses are independent and the desired parity is fair. Their sum of mismatch probabilities against the desired bit is at least \(c\), by the scalar lemma below at \(s=1\). A wrong opposite-side parity requires at least one wrong dedicated private output. These bridge triples of outputs are disjoint, including at shared centers. Hence
\[
                     \mathbb E D_o\ge(k-2)c.                     \tag{1}
\]

Given the tentative and desired clean words, couple the two output-noise vectors independently over positions. Where the two clean outputs agree, use identical noise. Where they disagree, give the tentative and desired error indicators masses \(1-2p,p,p\) at \(00,01,10\), respectively. Each vector has iid Bernoulli-\(p\) entries given the entire clean experiment. The noisy tentative word therefore remains a cut product. The desired word has exactly \(P_p\). At a wrong clean output, conditional on its desired error indicator \(e\), the remaining mismatch probability is
\[
             {\bf1}_{e=0}\frac{1-2p}{1-p}.
\]
In particular the all-correct error vector still saves a fixed fraction \(p/(1-p)\) of the mean incorrect output count. The construction specifies a coupling of tentative and desired words. Its conditional law given the printed tentative word implements an admissible editor, including when the latent clean draw is unavailable to the editor.

Translate an entire clean experiment by a center mask \(h\in\{0,1\}^k\), adding the appropriate induced parities on every output. This preserves its distances and cut product structure. Given any fixed desired thermal word, its vertices and error vector are determined. Averaging over a uniform mask makes the latent clean center word uniform. The desired error vector is independent of all clean variables and of the mask, and the leaves are retained independent fair bits. Equations (1) and the conditional mismatch formula thus bound the mask-averaged mean noisy repair cost at every desired word by
\[
                     M_*=\rho k+\tfrac12-\frac p{1-p}(k-2)c .
\]
For \(r=\lceil M_*\rceil\), an integer cost of mean at most \(r\) is at most \(r\) with probability at least \(a=1/(r+1)\). If it exceeds the cap, emit the tentative word. On success emit the desired thermal word.

A polynomial fixed list of masks suffices. For each desired word, the conditional success \(X\) of a uniform mask lies in \([0,1]\) with mean at least \(a\). For \(D\) independent masks, the chance of an average below \(a/2\) is at most \(\exp[-(1/2-e^{-1})aD]\) by applying Markov to \(\exp(-\sum X)\). There are at most \(2^{8k}\) printed words. Taking \(D=\lceil80(k+1)/a\rceil\) gives one list with conditional success at least \(a/2\) at every word. Mixing those product components gives \(Q\ge (a/2)P_p\) and \(C\le2(r+1)\). As in the clean threshold theorem, this bound permits size-dependent optimal transports and a size-dependent list. The count editor above gives the explicit single-component alternative.

## Disjoint noisy tests and cleanup

For one pair of fair desired bits of correlation \(u\in[0,1]\) in the sign convention, the exact minimum expected Hamming distance from a pair of independent tentative bits is \(g(u)\), allowing arbitrary coupling between the two pairs. Indeed write the tentative probabilities of one as \(1/2+x,1/2+y\). The transport cost is at least \(m=|x|+|y|\) by the marginals. It is also at least the difference in disagreement probabilities, giving \(u/2-2xy\ge u/2-m^2/2\). The two bounds imply cost at least \(g(u)\). For equality take both tentative one probabilities equal to \((1-g(u))/2\). The product has exactly the target \(00\) mass, its two off-diagonal cells each have surplus \(g(u)/2\), and moving those surpluses to \(11\) costs \(g(u)\).

Dedicate one leaf per star to compare the center with its recovery across the cut. The target pair consists of a fair bit and its independent-error copy with correlation \(s\). These \(k\) pairs are independent within this family. For each of the \(k-2\) internal bridges, compare the printed bridge to the XOR of its two dedicated recoveries as in (1). Its two target observations disagree by the parity of three independent Bernoulli-\(p\) errors, so they have correlation \(s^3\). The true center differences along the internal paths are independent fair bits by surjectivity of the path difference map. Distinct bridges use disjoint noise coordinates. Thus target pairs are independent within this second family even at consecutive edges. Every printed edit affects at most one decoded coordinate across the two families. Alternatively, compare each center with the majority of all three private recoveries. The target's majority error probability is \(3p^2(1-p)+p^3\), giving correlation \((3s-s^3)/2\). This last test is applied on its own and its target pairs are independent across stars.

Here are details for converting the scalar costs into a moment obstruction under arbitrary within-side dependence. For an edited product component of output law \(Q\), let \(a_0=\sum_y\sqrt{P_p(y)Q(y)}\), \(d_0=-2\ln a_0\). Tilt the output to \(\sqrt{P_pQ}/a_0\) and keep its original conditional experiment. The output divergence from \(P_p\) plus the full experiment divergence from its original law equals \(d_0\). The mutual information of the two tentative sides is at most the latter divergence, since the original sides are independent. [Affinity tilt for cut products](sparse-repair-xor-expander.md#the-independent-label-problem)

Under the tilt reveal the first local tentative pair with conditional mutual information above a fixed \(\eta\), stopping when none remains. Conditional information of the full two sides drops in expectation by at least that pair's information when both bits are revealed, by the chain rule. The expected number revealed is at most \(d_0/\eta\). A prefix-free two-bit-per-reveal encoding gives transcript entropy \(H(T)\le2(\ln2)d_0/\eta\), since the next index and stopping decision are determined by the previous answers. For each independent target family, its conditional two-bit divergences from the prescribed pair laws sum in expectation to at most \(d_0+H(T)\), by projection and entropy subadditivity. In a transcript with target-pair divergence \(b\), couple the tentative pair to the product of its marginals and the target pair to the prescribed noisy fair pair. Pinsker's inequality lowers the resulting original-cost lower bound by at most \(2\sqrt{\eta/2}+2\sqrt{b/2}\), since a pair costs at most two. This remains valid at previously revealed tests.

For \(m=2k-2\) disjoint pairs the estimates give
\[
 r\ge k g(s)+(k-2)g(s^3)
           -2m\sqrt{\eta/2}-2\sqrt{m(d_0+H(T))}.
\]
For the single majority family the same proof starts from \(k g((3s-s^3)/2)\) with \(m=k\). Below either leading rate by a fixed margin, choose \(\eta\) sufficiently small to force \(d_0=\Omega(k)\). For \(R\) mixture components, square-root subadditivity bounds total affinity by \(\sqrt R\) times the maximum component affinity. Since \(C\) is at least inverse squared affinity, any polynomial mixture still has exponential cost.

Finally project a thermal word to the clean word with the same vertices by correcting every wrong printed output. The target count has law \(\operatorname{Bin}(4k-1,p)\) independently of the clean word. For fixed \(\epsilon>0\), the chance \(b\) of at most \(\lceil(4p+\epsilon)k\rceil\) corrections is \(1-e^{-\Omega(k)}\) (and equals one if the cap covers all outputs). Apply this bounded cleanup to any thermal proposal, retaining the word on overflow. The resulting proposal \(Q'\) spends at most the sum of the two hard caps. For any clean atom \(z\), the acceptable thermal words above \(z\) have target mass \(bP_0(z)\), and the cleanup sends all of their proposal mass to \(Q'(z)\). Cauchy–Schwarz in each such fiber and summation give \(C(P_0,Q')\le C(P_p,Q)/b^2\). The clean lower theorem at every density below \(\rho\) now yields the term \(\rho-4p\). This step retains the target tail at each individual clean word.

The checker independently minimizes flows around the four-cell square for 1,936 input tables, verifies 2,048 adjacent noisy-bridge configurations, and tests 960 translated desired-center and error records, including all-correct output noise. It checks 4,725 count types against the pointwise domination bound. [Exact checker](../experiments/noisy_center_side_star_edits.py)

    python3 -B experiments/noisy_center_side_star_edits.py
