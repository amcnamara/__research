# From numbered parity rows to the mean of the printed ordinary clauses

## An exact bound on a finite private block

Consider a finite Gibbs law on \(K\ge2\) labeled fillings. Suppose its loss is an integer between its attained minimum \(m\) and \(m+h\), with weight proportional to \(b^{-\mathrm{loss}}\), \(b\ge2\). Across all such loss assignments the greatest possible expected excess over \(m\) is
\[
            \max_{0\le j\le h}\frac{(K-1)j}{b^j+K-1}.
\]
Choose one minimizing label. Its relative mass is one. Distribute this mass equally among the other \(K-1\) labels. Each resulting group comprises its own weight \(b^{-j}\) and ground mass \(1/(K-1)\), and consequently has the displayed mean at its own excess \(j\). The full mean is a weighted average of the group means. Giving every other label the same maximizing excess attains the bound, including when the maximum is zero.

For \(h\ge2\), unit excess attains this maximum precisely when \(K\le(b-1)^2\). Write \(r=K-1\). Comparing level \(j\) to level one reduces to \((b+r)j\le r+b^j\). There is equality at one. At two this holds exactly when \(2b+r\le b^2\). Every subsequent increment of \(b^j\) is at least the increment from one to two. This also gives a counterexample when the condition fails, by putting every excited filling at level two. The bound includes the multiplicities of distinguishable physical fillings with the same loss.

The Lean lemma `cold_block_cap` states the integer certificate independently of the printer. If \(Dj\le U+C b^j\) at every level, one ground term pays for all remaining copies of \(C\) whenever \((K-1)C\le U\). The specialized declaration `unit_excitation_cap` proves the fraction \(r/(b+r)\) for the stated range. For products, the exact sum of mass times additive loss obeys \(M=M_1 Z_2+Z_1 M_2\). The proof uses the actual list of tuples at each step. Thus sums over conditionally independent blocks preserve these excess bounds at any number of blocks. [Finite Gibbs bound](../lean/FiniteColdBlock.lean) · [Marked product law](../lean/IndependentBlockMoment.lean)

On 68,280 short loss profiles the true maximum agreed with the scalar expression, including 65 parameter settings where concentrating the excited labels on level two beats level one. A separate literal sum over 300 product atoms checked the product identity, including the registered \(b=2^{256}\). [Exact finite controls](../experiments/check_exact_finite_excitation_bound.py)

## The fixed raw word and anchor

Let \(K\) be 1,024 for a bare block and 8,192 for a decorated block. Holding the actual raw bits and the common anchor fixed, its minimum ordinary loss is the failure bit of its source clause. An attaining filling occurs in the list of distinct named private words. Lean derives the length of this list independently from the exact partition formula at unit activity. For either printer and \(K\le(b-1)^2\), the expected excess on **one source clause** is at most \((K-1)/(b+K-1)\). This bound applies to the full ordinary loss of the block, including its 19 or 25 rows. It is sharp across general \(K\)-state tables. The individual printer tables have additional structure.

For a source list of length \(k\), let \(Z_x\) denote the numbered partition sum at a fixed raw word and anchor, and \(M_x\) the same sum with each term multiplied by the loss of that particular numbered filling. If \(V_x\) source clauses fail and \(r=K-1\), the literal list satisfies
\[
  V_x Z_x\le M_x,\qquad (b+r)M_x\le\big[(b+r)V_x+kr\big]Z_x.
\]
The integer-addressed proof transports both the weight and the loss of each tuple through the actual decoding map. It factors the product conditional on the shared sites. An arbitrary distribution on those sites can therefore be used when averaging the two bounds. [Named conditional first moment](../lean/FiveRowOrdinaryMean.lean) · [Private-word multiplicities and partition](../lean/FiveRowPartition.lean)
