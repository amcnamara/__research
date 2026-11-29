# Choosing the Hamming radius of a certified exterior cut

Independently flipping each exterior bit of the failing optimum in the 7-of-15 lift with probability \(1/8\), then optimizing every pivot, costs \(0.08651206495\ldots\) per old row in expectation. Fixing the bits by conditional expectations gives a deterministic strict pass on that entire signed family, including its balanced parity errors. On the 900-clause quotient this takes a word losing 90 rows to a perfect word. A second growing, perfectly satisfiable signing has an equally explicit unique all-edge optimum. Every uniform Hamming sphere about it has exponentially small passing probability, even with a small linear budget of arbitrary subsequent exterior edits. [Signed input, exact optimum and original loss](an-optimal-exterior-cut-can-pass-or-fail-the-signed-pivot-verifier.md)

## Pricing the original clauses

Fix a complete exterior bit word \(h\) and one pivot polarity. Count by \(a_0,a_1,a_2\) its fifteen rows in which zero, one or two exterior literals are true at \(h\). If each bit flips independently at rate \(q\), its count of doubly false rows is the sum of independent binomials with counts \(a_0,a_1,a_2\) and respective rates \((1-q)^2,q(1-q),q^2\). Within a star all sixty exterior sites are distinct. The other polarity has an independent count, so the exact optimized expected row loss at that star is the sum over \(j=1,\ldots,15\) of the products of the two upper tails at \(j\). Summing over stars is valid despite sharing between stars. The algorithm recovers a certified exterior from the signed clauses, prices its two complements at each proposed rational rate, takes the cheapest mean, fixes the exterior coordinates by conditional expectations, reoptimizes the pivots and scores the named native word. This uses polynomial time for a polynomial list of rates. [Conditional expectation for independent original sites](../experiments/high_girth_tables_for_balanced_pivot_sources.py)

There is also an exact fixed-radius evaluator. Let \(A_k\) be the sum of the optimized pivot losses over the assignments flipping \(k\) of these sixty distinct sites. A dynamic program records the number of flips and doubly false rows per polarity. At a row initially having \(i\) true literals, exactly one of the \(\binom{2}{i}\) flip patterns of weight \(i\) makes both false. Combine the two polynomials and weight their two false-row counts by their minimum. The independent-flip price is \(\sum_k A_kq^k(1-q)^{60-k}\). At a uniform radius \(j\) on \(N\) distinct exterior sites, its price is

\[
 \sum_{k=0}^{60} A_k
 \frac{\binom jk\binom{N-j}{60-k}}
      {\binom N{60}\binom{60}k}.
\]

Impossible binomial indices contribute zero. Every coefficient can be computed with integer arithmetic of bit length polynomial in \(\log(N+1)\). The formula also prices an arbitrary mixture of such spheres.

On the failing 7-of-15 signing the two polarity profiles at the better optimum are both \((3,8,4)\). The exact tail sum at \(q=1/8\), divided by thirty, lies between \(86512/10^6\) and \(86513/10^6\), strictly below \(3/32\). All allowed noisy swaps exchange two mixed rows in opposite pivot polarities. The two profiles, and thus the certificate, survive every such swap. Applying the method to a shuffled print identifies the actual exterior names through reconstruction. On the finite 900-row example the product price is \(77.860858\ldots\) rows and the best uniform-sphere price is \(77.339636\ldots\) at radius nine. The deterministic product implementation returned zero in the canonical gauge, both before and after fifteen paired edits. [Actual product repair and sphere evaluator](../experiments/repairing_the_radius_of_a_signed_exterior_cut.py)

## A lower bound from matching polarity profiles

Suppose that at a pivot the two polarity profiles at \(h\) coincide. The critical counts \(X,Y\) are independent copies of a sum of fifteen independent Bernoulli variables, with possibly different rates. Let \(p\) be their average rate. Replacing these trials by \(\operatorname{Bin}(15,p)\) can only decrease \(\mathbb E\min(X,Y)\). Indeed averaging two Bernoulli rates with fixed sum increases the expectation of any convex function of their sum, by its second finite difference times the increase in their product. Iterating the averaging and conditioning on the remaining trials proves the convex-order comparison with a binomial. Apply it to \(-\min(x,y)\) in each independent argument. Hence the expected optimized cost per original row is at least \(h_{15}(p)\). Convexity of \(h_{15}\) allows averaging \(p\) over all the stars. [Proof of convexity and the exact loss curve](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)

Use the same two matching types on the sixty-cycle and grouped independent permutation lift. Within each matching, divide the clones into batches of 15. In a period of 256 batches, 65 use \(K=7,J=3\), 65 use \(K=7,J=4\), and 126 use \(K=8,J=4\). On each half of fifteen rows, the cyclic rule puts \(K\) reversed exterior signs at each star and \(J\) of these with two false literals at the reference zero word. The other \(K-J\) have two true literals. The lifted two-sheet plant and pivot sign \(z_p\oplus d_e\oplus [\tau_e=-1]\) from the preceding construction make the two profiles identical. Each profile is \((J,15-K,K-J)\). Across the base, false-false and true-true occurrences at the reference have equal totals. The fraction of wrong exterior differences is

\[
 w=\frac{7+63/128}{15}=\frac12-\frac1{1920}.
\]

Every base edge sees precisely this fraction of reversals. The signed quotient is a positive multiple of the cycle adjacency, with flat leading eigenvalue \(D/960\). For example take \(b=1{,}024{,}000\) and \(D=30b=30{,}720{,}000\). The new spectral bound \(2\sqrt{D-1}+3\) is then below \((D/960)\cos(\pi/30)\). The same-slot short-cycle removal keeps the signed quotient, logarithmic star girth and biconnected simple exterior. The unique optimal cut and rank-one all-edge SDP solution follow exactly as before. The compact checker uses one period without lifting for its literal count. [Spectrum and disjoint surgery proof](an-optimal-exterior-cut-can-pass-or-fail-the-signed-pivot-verifier.md)

At rate \(q\), the average per-row probability of two false exterior literals is

\[
 p(q)=\tfrac{w}{2}\big((1-q)^2+q^2\big)+(1-w)q(1-q)
     =\tfrac14-\tfrac1{3840}(1-2q)^2 .
\]

The matching polarity argument gives a uniform lower bound on the expected actual optimized loss divided by \(s\),

\[
 h_{15}(p(q))\ \ge\ h_{15}(1/4-1/3840)
 =0.09378511481636533\ldots\ >\ 3/32+1/30000.
\]

The comparison with the rational cutoff uses the exact finite binomial sum. The two global complements simply interchange \(q\) and \(1-q\). As before, pair unreversed within-sheet and cross-sheet rows at each star. At least seven disjoint sign swaps per star are available, the inactive member having both exterior literals true at the planted word. Its truth is preserved if it becomes active. Swaps leave both displayed profiles unchanged at every star because both members are mixed at the optimum. The independent swap directions have syndrome rank at least \(7n-(n+N)\). The syndrome counting argument gives an arbitrarily small positive constant upper bound on the plant's even fraction and a positive linear lower bound on the minimum possible even loss. The plant is a perfect ordinary and native word. The literal gauges, row order and physical sites may be shuffled.

## All radii, a shared permutation and subsequent edits

Write \(g=h_{15}(1/4-1/3840)-3/32\). Under independent flips, changing one exterior bit affects at most \(D\) rows, even after optimizing every pivot. The sum of squared sensitivities is \(ND^2=2Ds\). Any \(\alpha N\) further exterior edits can improve the score by at most \(D\alpha N=2\alpha s\). For every \(0\le q\le1\) and fixed \(2\alpha<g\), the probability of a strict pass after these edits is therefore at most

\[
 \exp[-(g-2\alpha)^2s/D].
\]

This permits edits chosen after reading the entire word and arbitrary pivot and private completion. For example \(\alpha=10^{-5}\) is allowed. For a uniform sphere at radius \(j\), take \(q=j/N\). Under the product law the binomial weight \(j\) is a mode with probability at least \(1/(N+1)\), including the endpoint cases. Conditioning on it costs at most \(N+1\). A union bound over all \(N+1\) prefixes of one uniformly random ordering costs another \(N+1\). Thus a sampler can inspect every Hamming radius, either complement and polynomially many random orders, and still have exponentially small success at this fixed degree. Any input-dependent mixture of radius laws that is uniform within the chosen sphere obeys the same bound.

For the deterministic mean certificate on a fixed sphere, its marginal on sixty sites differs in TV from independent flips at rate \(j/N\) by at most \(\binom{60}{2}/N\). Couple sampling addresses with and without replacement and charge their first repetition. Each normalized pivot loss is at most \(1/2\). Thus every fixed-radius mean is at least \(3/32+g-885/N\). This controls the priced symmetric distributions. A deterministic selection inside a sphere can use additional information in the signed input.

The archive independently enumerates local flip words and shell costs, evaluates exact binomial and finite-population prices, and scores the deterministic completions on both original printers. It checks the three profile multiplicities on all 230,400 actual old rows of the weakly biased compact input, including the 122 honest parity errors on its chosen perfect word. [Executable checks](../experiments/check_repairing_the_radius_of_a_signed_exterior_cut.py)
