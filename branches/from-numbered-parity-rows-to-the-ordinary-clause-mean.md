# From numbered parity rows to the mean of the printed ordinary clauses

At the registered activity \(t=2^{-256}\), let \(N\) be the number of received ordinary clauses, \(v_{\rm print}\) their minimum total loss and \(e\) the probability that a uniformly chosen one fails in a Gibbs draw. For either nonempty side-thirteen robust print, every legal routing, and arbitrary consistent name switches and clause or literal permutations, Lean now proves
\[
                  0\le e-\frac{v_{\rm print}}{N}<2^{-27}.
\]
Both the numerator and denominator use the received signed clauses. The public theorem takes the published MGG quadratic bound as an explicit input. It can use the numerical minimum specified directly on the received list. Thus an additive \(2^{-27}\) estimate of the minimum fraction gives an additive \(2^{-26}\) estimate of the physical observable. Obtaining the minimum or the observable in unrestricted polynomial time remains open. This verifies the thermal step used in the ordered-reference result. [Received-clause declaration](../lean/RobustOrdinaryMean.lean) · [Isabelle spectral input and its normalization](the-spectral-normalization-of-the-numbered-wire-list.md) · [Ordered old formula and estimator equivalence](an-ordered-old-formula-from-the-anonymous-physical-reference.md)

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

## From a fixed word to the physical mean

Write \(s\) for the number of parity rows, \(G\) for the gate count, \(n\) for the number of original clauses and \(v\) for their minimum loss. Let \(Z\) be the physical partition sum, \(P\) the total mass times parity loss and \(M\) the total mass times ordinary loss. Each wrong parity contributes one failed clause among its four forbidden corners. For a fixed raw word the formal comparison applies to all \(4s\) private blocks after the single common anchor is fixed. Summing the two anchor values and then all raw words gives
\[
        P\le M,\qquad (b+r)M\le(b+r)P+4srZ,\qquad b=2^{256}.
\]
This is a first-moment identity and inequality on the unconditioned physical law. The sharper private term \(r/[a(b+r)]\) per microscopic clause, with \(a=19\) or \(25\), follows by dividing by \(NZ\). This bound prices all private excitations simultaneously at any size.

Put \(h=4G+2v\). The numbered parity estimate, \(2n+3v\le G\), and \(4240G\le s\) give
\[
               hZ\le P,\qquad 2^{21}P\le(2^{21}h+s)Z .
\]
Indeed \((6n+8v)/1491\le 3s/(1491\cdot4240)\), and this fraction plus \(s2^{-125}\) is less than \(s2^{-21}\). The private bound gives \(2^{27}M\le2^{27}P+sZ\) since \(2^{27}\cdot4r\le b+r\). Thus \(2^{27}M\le(2^{27}h+65s)Z\). The actual received length is \(4as\ge76s\), with \(s,Z>0\). Dividing proves the strict claimed error. The pointwise raw encoder and the attaining private filling give a single complete word of loss \(h\). Conversely every received word decodes to an old assignment and loses at least \(h\). These statements identify \(v_{\rm print}=h\). A minimum exists on the original words by well-foundedness of the natural numbers, so the final theorem needs only the specification of \(v_{\rm print}\). [Minimum, first moment and positive denominator](../lean/RobustOrdinaryMean.lean) · [Earlier calibration](the-unconditioned-energy-of-an-unordered-robust-reprint.md)

The reindexing proof allows an injection of names with a left inverse, an independent sign switch per name, a separate permutation of each occurrence's three literals, and any permutation of the occurrence list. Pulling a received word back preserves its loss. Pushing an original word forward preserves its loss as well. Consequently the minimum, every Gibbs weight and every weight multiplied by the received loss agree under transport. The final theorem sums these weights over the named cube, both anchor choices and each private completion. The interpretation as a clause-failure probability uses a uniform independent choice among the \(N\) occurrences. [Exact reindexing](../lean/FiveRowSignedReindexing.lean)

## Independent checks

For each microscopic clause in a signed private block, the checker clamps the three literals to their unique failing assignment and eliminates all other free bits. The sum of the resulting partition values is the marked numerator. This independent calculation agreed with direct scored-word enumeration at inverse activities \(1,3,33,92,2^{256}\). It covered 160 conditional block laws, 3,520 individual marked-row checks and 147,456 distinct complete local words. At unit activity all 64 quartet conditionals gave exactly \(1/8\) for the ordinary observable. On full prints with 834,176 and 1,097,600 ordinary clauses it directly scored three complete words before and after a signed scrambling. The two attained encoded scores were 8 and 10 on both prints. The third word lost 104,476 and 136,663 clauses respectively. These large controls score complete input words. The analytic theorem bounds the thermal mean on the growing family. [Clause-pinning calculation and verified dependency build](../experiments/check_lean_numbered_ordinary_mean.py)

The checker rebuilds the full dependency closure with Lean 4.19.0 revision `6caaee842e94` at trust zero. It checks the printed axioms for the named results. The received-mean implication uses `propext`, `Classical.choice` and `Quot.sound`. The exposed MGG premise is established in Isabelle.

    python3 -B experiments/check_exact_finite_excitation_bound.py
    python3 -B experiments/check_lean_numbered_ordinary_mean.py --lean /path/to/lean-4.19.0
