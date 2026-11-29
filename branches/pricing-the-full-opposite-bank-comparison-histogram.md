# The original verifier loss determined by a pivot comparison histogram

For each 15+15 pivot, count the disagreements between the requested odd-parity pivot bits in all \(15^2=225\) opposite-bank comparisons of one shared exterior word \(x\). From these counts alone, one can guarantee exactly
\[
                 \left\lfloor\frac12\sum_p a(c_p)\right\rfloor
\]
as an upper bound on the smaller original loss after optimizing all pivots at \(x\) and at its global complement. Here \(c_p\) is pivot \(p\)'s disagreement count and \(a(c)\) is a table on its 66 attainable values. Each permissible finite count list admits a connected signed source and a shared exterior word attaining the bound. The number of checks per pivot and the cutoff \(3s/32\) refer to the original \(s=30P\) source rows, also when scoring either complete native printer.

For example, **100 disagreements at every pivot guarantee loss at most \(s/12\)**, although the average disagreement rate \(4/9\) exceeds the sharp mean-only threshold \(137/440\). The supremum of mean disagreement rates certified by strict-margin histograms is \(127/264\). The earlier mean-only and one-mark implications both follow from the literal calculation and have been checked in Lean. The one-mark result retains its separate approximation premise on the signed lift. [Parent one-mark theorem](one-four-site-comparison-per-star-on-the-complete-regular-sat-reduction.md) · [Original mean-only proof and equality example](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

The exact signed-socket audit supplies the probabilistic premise for the marked theorem below. A tilt of the same 66 finite prices, tight at counts 0 and 137, certifies a $30967/100000$ marked fraction on the genuine regular lift. Its finite integer inequalities also passed the pinned Lean kernel. [Conditioned cyclic marks](cyclic-marks-under-the-exact-signed-socket-measure.md)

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

## Reading an imperfect histogram

Suppose at most \(e\) entries of the reported list are incorrect. Each entry outside the table must already use one unit of this budget. If there are \(f\le e\) such entries, remove them and sort the remaining prices \(a_1\le\cdots\le a_{P-f}\). The sharp guarantee is
\[
               \left\lfloor\frac{15e+\sum_{j>e-f}a_j}{2}\right\rfloor .
\]
An adversary can replace an entry by count 225, whose price is 15. The maximum increase comes from the smallest remaining prices. Conversely choosing those very entries and applying the finite-list construction attains the bound, even if a counted replacement happens to leave the original count unchanged. If \(f>e\) the reports and budget are incompatible. The certificate uses \(O(P\log(P+1))\) comparison time. Computing and scoring the two actual original words from the received names and exterior takes linear time in the source length apart from the price sort. [Executable scoring and native completion](../experiments/scoring_pivot_words_from_comparison_histograms.py)

## Two satisfiable signings with identical scopes

Two pivots already separate the histogram guarantee from its mean. Use the same chain of sixty distinct ports per pivot in each signing. The counts \((100,100)\) certify loss at most 5. The counts \((95,105)\) admit prices 5 and 7, hence both orientations can cost 6. The cutoff on sixty clauses is \(45/8\). Both mean mismatch rates are \(4/9\). One pivot cannot separate different histograms of the same mean. In the construction choose opposite literal truths \(01\) on positive-bank unequal pairs and \(10\) on negative-bank unequal pairs. A word flipping the second port of every pair makes every equal pair mixed and every negative-bank unequal pair true in both exterior literals. Setting the pivots to one satisfies the remaining rows. Identifying first ports at the joins preserves this common planted assignment.

There are sign-balanced examples at the original exterior degree \(D=3{,}571{,}320\), and at every positive multiple of four. Begin with \(D\) pivots, sixty exterior names and the same thirty port pairs at each pivot. Use fifteen positive and fifteen negative pivot rows in that order. Pair the pivots. The second pivot in each pair complements every exterior literal of the first, preserving its pivot polarity. Every exterior name now occurs exactly \(D/2\) times with each sign. For the first signing give all twin pairs count 100. For the second signing give half of the twin pairs count 95 and half count 105. At the first twin use maximizing bank sizes and place \(\lfloor a(c)/2\rfloor\) false equal pairs in each bank at the zero exterior. The two twins contribute exactly \(a(c)\) at either global orientation. Over all pivots the optimized losses are respectively \(5D/2\) and \(3D\), on opposite sides of the cutoff \(45D/16\). The perfect word sets every second exterior port to one and the first and second pivot in each twin pair to one and zero. It works simultaneously for both signings.

These statements lift to connected covers of the common unsigned clause incidence graph. Every lifted pivot has its original signed local table on the lifted guide and plant. Each exterior copy has its complete original signed degree. For fixed \(D\) the covers can have incidence girth \(\Omega_D(\log s)\). To see this, give a spanning tree identity labels. Label each remaining oriented edge with a different \(A^iBA^{-i}\) for \(i\ge1\), taking inverse labels in reverse, with
\[
 A=\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad
 B=\begin{pmatrix}1&0\\2&1\end{pmatrix}.
\]
A nonbacktracking closed walk contains a nonempty freely reduced chord word. Indeed, reducing a chord against its inverse with only tree edges between them requires a closed nonbacktracking tree walk or an immediate reversal. After combining successive powers of the same chord, the matrix word has nonzero outer powers of \(A\), with nonzero powers of \(B\) alternating with nonzero powers of \(A\) between them. It moves the cone \(\{|y|>|x|\}\) into the disjoint cone \(\{|x|>|y|\}\). Let \(M\) bound the maximum absolute row sum of the labels and inverses. Every nonidentity product of length at most \(g\) is nonidentity modulo \(M^g+2\), by the integer entry bound. The cover on the subgroup generated modulo that integer is connected, has girth exceeding \(g\), and uses at most \((M^g+2)^4\) sheets. The connected base has a cycle, so these covers grow as \(g\) grows. This construction preserves the registered degree, balance and girth. It does not require the two signings to be actual outputs of the SAT compiler. [Earlier matrix-cover construction](one-defect-exact-covers.md)

On a connected 20-pivot cover both received native printers reproduced losses **50 and 60** at the original cutoff \(56.25\). Changing the supplied exterior to the common plant gave zero on all four inputs. The two signings shared the same 11,400 bare or 15,000 decorated unsigned rows, including the renaming and all permutations. Every returned bit was filled and every received clause scored. Other checks evaluated 18,496 false/equal bank splits, 57,600 literal four-site comparisons, all 4,356 ordered two-star price pairs, 16 balanced signed originals and 4,686 reduced matrix words. The degree-\(3{,}571{,}320\) and logarithmic-girth assertions use the cover proof. [Finite and hidden-printer checks](../experiments/check_histogram_prices_on_numbered_pivot_rows.py)

## Replaying the formal transfer

Use the repository's pinned Lean 4.19.0 executable. From the lean directory, the following commands build all local dependencies in a fresh temporary directory.

~~~sh
hist_olean=$(mktemp -d)
export LEAN_PATH="$hist_olean"
for module in FiveRowLoss SeparatedBankPrice OppositeBankVerifier OppositeBankHistogram
do
  lean --trust=0 -DwarningAsError=true -o "$hist_olean/$module.olean" "$module.lean" || exit 1
done
~~~

The kernel reports no axioms for OppositeBankVerifier.finite_prices. The histogram, one-mark and numbered-printer statements depend only on propext, Classical.choice and Quot.sound. The finite-list sharpness, the regular controls and the logarithmic-girth construction use the paper arguments above. The simultaneous marked-to-full approximation on the SAT compiler's typical output remains a separate hypothesis of the formal transfer.

