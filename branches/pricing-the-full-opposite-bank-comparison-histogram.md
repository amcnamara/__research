# The original verifier loss determined by a pivot comparison histogram

For each 15+15 pivot, count the disagreements between the requested odd-parity pivot bits in all \(15^2=225\) opposite-bank comparisons of one shared exterior word \(x\). From these counts alone, one can guarantee exactly
\[
                 \left\lfloor\frac12\sum_p a(c_p)\right\rfloor
\]
as an upper bound on the smaller original loss after optimizing all pivots at \(x\) and at its global complement. Here \(c_p\) is pivot \(p\)'s disagreement count and \(a(c)\) is a table on its 66 attainable values. Each permissible finite count list admits a connected signed source and a shared exterior word attaining the bound. The number of checks per pivot and the cutoff \(3s/32\) refer to the original \(s=30P\) source rows, also when scoring either complete native printer.

For example, **100 disagreements at every pivot guarantee loss at most \(s/12\)**, although the average disagreement rate \(4/9\) exceeds the sharp mean-only threshold \(137/440\). The supremum of mean disagreement rates certified by strict-margin histograms is \(127/264\). The earlier mean-only and one-mark implications both follow from the literal calculation and have been checked in Lean. The one-mark result retains its separate approximation premise on the signed lift. [Parent one-mark theorem](one-four-site-comparison-per-star-on-the-complete-regular-sat-reduction.md) · [Original mean-only proof and equality example](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

## Price one star, then choose one orientation for the whole word

Let \(i,j\) count equal exterior literal truth pairs on the positive and negative banks. On opposite banks the requested pivot bits disagree precisely when both pairs are equal or both are unequal. Thus
\[
        c(i,j)=ij+(15-i)(15-j),\qquad
        a(c)=\max_{\substack{0\le i,j\le15\\c(i,j)=c}}\min(i,j).
\]
At \(x\) a bank only loses its equal pairs with both literals false, provided that bank's pivot literal is false. Choosing the pivot optimally costs the lesser of the two false-pair counts. Flipping every exterior bit interchanges the 00 and 11 pairs at every bank, preserving \(i,j\) even with arbitrary signs and shared names. The sum of the two optimized star losses is at most each bank's equal-pair count and hence at most \(a(c)\). Add over all pivots **before** choosing one of the two global orientations.

For sharpness on any attainable integer list \(c_p\), choose maximizing \(i_p,j_p\), put \(b_p=\min(i_p,j_p)\), and choose integers \(0\le k_p\le b_p\) summing to \(\lfloor\sum b_p/2\rfloor\). At the all-zero exterior, give each bank \(k_p\) false equal pairs, make its remaining equal pairs true, and put opposite signs on its unequal pairs. The two locally optimized costs are \(k_p,b_p-k_p\). Use one common exterior across all stars and otherwise fresh names, with all sixty names within each star distinct. Choosing signs per occurrence realizes these truth tables on the shared word. A chain sharing one distinct name at successive joins works as well and has exterior degree at most two. The complementary global scores therefore realize the desired integer bound. The extremal claim concerns those two actual decoded words.

## The old threshold and what a measured histogram adds

For every attainable count the finite table verifies both supporting inequalities
\[
            137a(c)\le11c,\qquad 11c\le137a(c)+420.
\]
The first gives \(274\,\mathrm{loss}\le11\sum c_p\), equivalently \(\mathrm{loss}\le(165/548)s\rho\) for \(\rho=\sum c_p/(225P)\). With one marked comparison per pivot and marked discrepancy fraction \(\widehat\rho\), the two hypotheses \(\rho\le\widehat\rho+1/200\) and \(\widehat\rho<337/1100\) imply \(\rho<137/440\) and a strict native pass. The formalization computes the single marked disagreement from its two actual row addresses and verifies the numbered native rows. [Lean literal counts and original score](../lean/OppositeBankVerifier.lean) · [Lean marked and numbered transfer](../lean/OppositeBankHistogram.lean)

For \(c=100\) the identity \((2i-15)(2j-15)=2c-225=-25\) forces \(\{i,j\}=\{5,10\}\). It is the largest attainable homogeneous count with \(a(c)\le5\). If at most \(b\) pivots have another count, the worst loss is at most \(\lfloor(5P+10b)/2\rfloor\). In particular \(16b<P\) forces strict passage. Counts 100 and 225 attain that worst bound. At \(P=16\) and \(b=1\) they force no strict guarantee from the counts alone, since scores of 45 on 480 original rows can occur in both orientations.

Across growing lists, writing \(\bar a=P^{-1}\sum_pa(c_p)\), strict passage follows when \(\bar a<45/8\). The second supporting inequality then gives \(\rho<127/264\). Counts 88 and 225 have prices 4 and 15 respectively, with equality on that supporting line. Taking their proportions to \(75/88\) and \(13/88\) from the strict side attains the supremum. Keeping the integer floor in the exact finite bound can change this frontier by \(O(1/P)\). This result concerns the best mean among histograms that themselves certify passage. A mean of \(4/9\) alone admits both passing and failing two-orientation outputs. Obtaining a favorable count list together with an exterior that realizes it on arbitrary reduced YES inputs remains open.

