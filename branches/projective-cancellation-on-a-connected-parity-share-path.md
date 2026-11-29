# Projective cancellation on a connected parity-share path

Encode a logical word \(b_1,\ldots,b_m\) by the checks
\[
                 y_{i-1}\oplus r_i\oplus y_i=b_i,\qquad 1\le i\le m .
\]
Each check is four proper signed ternary clauses, one per forbidden corner. The connected print has \(2m+1\) names, maximum occurrence eight, and \(2^{m+1}\) physical witnesses for every fixed syndrome. All shares \(y_0,\ldots,y_m\) are free before \(r_i\) is computed. This evades the previous obstruction from a bounded number of projected words. [Two-word mask and cubic padding](deciding-sat-from-one-projective-support-bit.md)

Give every name an independent uniform projective activity from \(\mathbb P^1(\mathbb F_p)\), put \(K=p+1\), and let \(S_m\) be the probability that the sum of the witness monomials is nonzero. At odd primes, if \(K\to\infty\) and \(m/K^2\to c<\infty\), then \(S_m\to e^{-4c}\). At the registered cube-root prime on the unpadded path, \(S_m\to0\). A test that checks pin feasibility in both the original binary code and its Fourier dual returns positive with probability greater than \(0.999\) for all sufficiently large registered prints. On this family the actual score is computable from the signed clauses by a two-entry contraction.

## Exact distribution of the surviving message

Start the two-entry message \(v=(x,y)\) at the activity of \(y_0\). If \((a,b)\) is the activity of \(r_i\) and \((c,d)\) that of \(y_i\), the next message is
\[
                   (c(ax+by),\ d(bx+ay)).
\]
For syndrome one swap \(a,b\) before the update. This swap permutes the projective directions up to a nonzero scale, so the survival law is identical for every syndrome. Summing the final entries gives the score.

Write \(z=1/K\). If \(x\ne\pm y\), the map \((a,b)\mapsto(ax+by,bx+ay)\) is invertible. Its output direction is uniform. An interior output gives a uniform direction again after the independent diagonal activity. Each of the two coordinate axes is killed by one of the \(K\) diagonal activities and otherwise stays on that axis. If \(x=\pm y\ne0\), the edge activity kills the message in exactly one direction. Every surviving edge output then has two nonzero coordinates and the next diagonal activity gives a uniform direction. Let \(h\) count these exceptional lines, with \(h=2\) at odd primes and \(h=1\) at \(p=2\).

Every nonzero output law is thus a mixture of a uniform projective direction and a uniform coordinate axis. With \(u\) the integer multiplicity **per direction** in the uniform part and \(A\) the total multiplicity of the axis part, start at \((u,A)=(1,0)\). The two fresh points give exactly
\[
\begin{split}
 u'&=(K^2-2K+h)u+(K-2)A,\\
 A'&=2(K-1)\big((K-h)u+A\big).
\end{split}
\]
Only one uniform direction dies in the terminal sum. Consequently \(S_m=((K-1)u_m+A_m)/K^{2m+1}\). The signed checker also reconstructs the path order and each syndrome from the received clauses. It groups the four parity corners of each scope, joins checks sharing a name, and contracts along the resulting path. This takes polynomial time in the input bit length, including the field operations. [Exact transfer and signed input parser](../experiments/projective_scores_on_parity_share_paths.py)

At an odd prime the next-step loss from a uniform input is \(4z^2-4z^3\), while the loss from the axis part is \(2z^2\). The conditional axis mass after any update is at most \(2z(1-z)/(1-4z^2+4z^3)\le3z\) for \(z\le1/4\). The initial law is uniform. Hence every conditional step loses \(4z^2+O(z^3)\), with an absolute uniform constant. The terminal loss is at most \(z\). Taking logarithms proves the limit above. At every odd prime the same calculation gives
\[
       (1-z)(1-4z^2+4z^3)^m\ \le S_m\le\ (1-2z^2)^m .
\]

## Why both binary pin checks pass

A pinned activity fixes its bit to the only value with nonzero weight. A raw inconsistency requires two pinned endpoint shares with conflicting values connected by a run of pinned digits. Indeed, a free digit breaks the dependency between its adjacent shares and the remaining components are paths of binary equations. For a specified interval of length \(j\ge1\) its \(j\) digits are pinned with probability \((2/K)^j\). The two endpoint pins exist and disagree with the resulting parity with probability \(2/K^2\). Summing over lengths bounds the chance of any primal inconsistency by \(4m/[K^2(K-2)]\).

Over an odd field apply the coordinate Fourier transform \((a,b)\mapsto(a+b,a-b)\). Orthogonality of the two binary characters expresses \(2^m Z\) as the sum over check combinations \(s\in\{0,1\}^m\) of their transformed monomials, each with sign \((-1)^{s\cdot b}\). This follows by expanding the \(m\) parity indicators. The product weights and binary character identity specialize over every odd prime since \(2\) is invertible. This is the binary coset case of the normal-factor-graph partition duality. A necessary test for nonzero score is that at least one monomial in this representation survives as well. [G. D. Forney Jr., *Codes on graphs: Duality and MacWilliams identities*, v4, 2010, published in IEEE Transactions on Information Theory](https://arxiv.org/abs/0911.5508v4)

In the dual the digit coordinates are \(s_i\), the two end shares are \(s_1,s_m\), and the interior shares are \(s_i\oplus s_{i+1}\). The transformed activities are still independently uniform in projective space. For \(m\ge2\) each endpoint has two possible observations of the same bit. A conflicting pair at one endpoint costs \(2/K^2\). Along the remaining path an interval has at most four choices of endpoint observations. The preceding interval argument bounds the probability that **either** test fails by
\[
                   4/K^2+20m/[K^2(K-2)] .
\]
No independence between the two tests is required. For \(N=2049^3=8{,}602{,}523{,}649,\ m=(N-1)/2,\ p=65{,}579\), this upper bound is below \(0.000306\), whereas \(S_m\le e^{-2m/K^2}<e^{-2}\). These are arithmetic bounds at the specified size. The checker exhaustively counted 2,808 cases on small odd fields where both pin tests passed and the literal field score vanished.

## The name cost for one fixed logical word

Append the previous factorizing not-all-equal path and connector to reach total size \(N=(\lceil\sqrt m\rceil+16)^3\). The least prime at least \(32N^{1/3}\) has \(K\ge32(\lceil\sqrt m\rceil+16)\). The path's contribution to failure is at most \(16/K+130N/K^3\). The share fiber itself costs at most \(1/K+4m/K^2\) by the finite lower bound. For paired controls, attach the five-name unique or empty signed control from the two-word mask note, joined to \(r_1\) by a clause true on three new zero pads. The unique tag and pads have eight fixed coordinates and add at most \(8/K\) failure. The empty tag kills every word. Both prints are connected, share all named scopes and respect degree eight. Their positive support probabilities are respectively at least
\[
             1-25/K-4m/K^2-130N/K^3>15/16
\]
and zero. Thus the decision gap on these fibers tolerates one-third per-print bit error. Conversely, for any independent multiplicative padding with total size \(o(m^{3/2})\), Bertrand's postulate gives \(K=o(\sqrt m)\). The padded support is at most \(S_m\le e^{-2m/K^2}\to0\). This proves the sharp padding **order** for the fixed-syndrome path.

The old formula in a SAT reduction specifies a *set* of allowed syndromes. Summing fibers can decrease support substantially. If all syndromes are accepted, all \(2m+1\) original coordinates are free, so their contribution factors as \(\prod_i(a_i+b_i)\) with support \((1-1/K)^{2m+1}\). A literal connected proper print realizes this control. At each edge fix three new pads \(h,k,t\) to zero with seven clauses, and add \((y_{i-1}\lor y_i\lor\neg h)\) and \((r_i\lor y_i\lor\neg k)\). Every original assignment then extends uniquely to the pads. Its full support is \((1-1/K)^{5m+1}\), which vanishes even at \(K=\Theta(\sqrt m)\). A shorter general SAT reduction still needs an input-computable encoding of the constraints on logical words and a lower bound on the resulting signed sum, including all verifier auxiliaries. On the padded subfamily of the earlier reduction, this obligation is already met at cubic size.

The checker compared 73,928 literal field scores and Boolean pin feasibility tests with the ensemble counts. It also verified 68,528 Fourier identities, 48 reverse contractions after renaming, and the empty, fixed and unrestricted logical controls. The large-size conclusions follow from the displayed bounds. [Reproducer](../experiments/check_projective_scores_on_parity_share_paths.py)
