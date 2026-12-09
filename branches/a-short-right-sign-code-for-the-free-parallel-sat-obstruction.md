# A short right-sign code for the free parallel SAT stars

Two complete numbered inputs with 16,384 free-to-free pivots and four zero-cost measurement pivots put every proposal with one uniform thirty-site parity marginal above the strict *mean* budget. The weaker of the two certified means exceeds the full cutoff by 31.5793 original clauses. A reader recovered the right-sign space, the free shore with consistent signs and the two bank orders from each complete file. It returned a zero-loss physical word in each format. The incoming physical words cost 105,104. [Received proof and word procedure](../experiments/short_sign_inventory_for_uniform_sat_parity_marginals.py) · [Both original files](../experiments/check_short_sign_inventory_on_received_sat_stars.py)

The preceding all-free proof used every one of \(2^{30}\) right-sign arrays. On the new files they are an affine translate of a binary linear code \(C\) of dimension 14. Keep one signed array on the first shore, pair it to the same thirty second sites in each star, and use fifteen pairs per pivot bank. One always-true pinned bridge distinguishes the two shores and three zero-loss pinned stars constitute the rest of the connected input. Fix the complete first word \(x\). Let \(V_0,V_1\) be its vulnerable sites in the two banks, with sizes \(k,l\). Write \(F_x(z)=\min(|z\cap V_0|,|z\cap V_1|)\). Every actual second word shifts the same right-sign code by a vector \(y\) which may depend arbitrarily on \(x\). [Full sign-orbit proof and small native comparison](uniform-parity-marginals-on-satisfiable-parallel-sat-stars.md)

For a subset \(S\) define \(\widehat F_x(S)=2^{-30}\sum_z F_x(z)(-1)^{|S\cap z|}\). Averaging characters over \(C\) gives
\[
 |C|^{-1}\sum_{c\in C}F_x(y+c)
   \ge \widehat F_x(\varnothing)-\sum_{S\in C^\perp\setminus\{\varnothing\}}|\widehat F_x(S)|.
\]
Every character outside the dual cancels by translation by a codeword on which it is negative. This calculation is valid at each actual \(x,y\). No independence between the two emitted words is required.

For a nonempty \(S\), the coefficient is zero unless every site in \(S\) is vulnerable. Let \(a,b\) be its sizes on the two banks. Write \(T_j(k,a)\) for the sum of coefficients of \(z^j,\ldots,z^k\) in \((1-z)^a(1+z)^{k-a}\). Since \(\min(m,n)=\sum_{j=1}^{15}1_{m\ge j}1_{n\ge j}\), conditional on vulnerability,
\[
 \widehat F_x(S)=2^{-(k+l)}\sum_{j=1}^{15}T_j(k,a)T_j(l,b).
\]
A uniform first parity word in the received signed frame has \(2^{29}\) possibilities. The number containing a given \(S\) with bank counts \(k,l\) is \({15-a\choose k-a}{15-b\choose l-b}\) when \(k+l\equiv p\bmod2\). This gives an integer sum for \(2^{59}\mathbb E_x|\widehat F_x(S)|\), depending only on \(a,b,p\). Combine it with the split weight enumerator of the *received* orthogonal code. The paired-mask inventory need only be validated as a translate of a subspace, with its actual multiplicities. [Exact coefficients and dual enumeration](../experiments/short_sign_inventory_for_uniform_sat_parity_marginals.py)

The checker used systematic generators at seed 14. A prior finite search tested ranks 9 to 16 and seeds through 255 at ranks 12 and 13. The 8,192-word rank-13 seed-14 certificate already exceeds \(45/16\) per free star but does not pay for all four extra pivots. For the retained rank-14 file, the reader recovered all 65,536 dual words and verified equal right-sign multiplicities. The per-free-pivot lower bounds for even and odd vulnerable parity were, respectively,
\[
  \frac{101435157700512313}{36028797018963968}>2.81539118,\qquad
  \frac{50712587133491623}{18014398509481984}>2.81511409.
\]
The strict cutoff including the four frame pivots is \(45(16388)/16=46091.25\). At the planted first shore every main pivot passes, even if one first site is changed to meet a different parity. The smaller four-pattern files give exact single-draw probabilities through their pointwise optimum. [Sharp single-cell passage test](passage-probabilities-for-correlated-uniform-parity-sat-words.md)

The complete bare and decorated streams had 9,341,160 and 12,291,000 clauses. Their SHA-256 prefixes were \(\texttt{87fb1f2da05d}\) and \(\texttt{094591cb214d}\). Both raw streams were regenerated from the numbered template in a global permutation, then recovered and validated by the existing packed native decoder. It scored both complete returned words on all displayed literals, with the pinned bits and all five bundle parities checked. The full physical runs used even vulnerable parity; the lower-price calculation evaluated both parities on the same received code. An independent enumeration at three sites per bank checked all 128 absolute Walsh values and 56 exact conditional optimizations. The large-file comparison concerns the incoming word and its signed repair. The earlier derandomized candidates were run on the smaller four-pattern inputs. Transferring this structural family from a complete hard SAT reduction remains open. [Packed physical inversion and literal scorer](../experiments/packed_numbered_words_on_physical_sat_conflicts.py)

From a clean Git archive of signed d77268c3, the four-pattern receiver and stratified sampler passed together with this packed-file check, both parent star-coupling suites and the Lean bank-partition proof. The matched-group results are in family 947. [Catalogue family](../catalogue/results/941.md#result-947)
