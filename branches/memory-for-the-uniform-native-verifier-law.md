# Memory for the uniform native verifier law

On the connected residual-character expander, the strict verifier leaves substantial randomness in the bits that have to agree across every layout cut. A sequential generator of the **uniform passing character word** needs exponential memory or exponentially many charts to avoid exponential relative second moment. This applies to a classical hidden state or a quantum memory. A deterministic perfect old assignment on this family is available directly. [Printed clauses, true loss and cut witnesses](when-remote-literals-survive-native-loss-summation.md#an-expander-in-the-actual-residual-characters)

The extracted words have independent parameters \((a_i,b_i)\) before verification. The target \(P\) draws uniformly among the words satisfying
\[
 V=L+\sum_{ij\in E}a_ia_j<m/16,\qquad
 L=|\{i:(a_i,b_i)\ne00\}|,\qquad m=7n+2|E|.
\]
It emits the values of all nonzero native-loss characters. These determine the old word since all \(a_i,b_i\) occur as unit directions. The underlying simple graph has maximum degree eight.

## Conditional randomness after literal verification

Across the balanced cut of every term order or subcubic layout at least \(n/80\) distinct units \(a_i\) are individually readable on both sides. Greedily retaining one such vertex and discarding its at most eight neighbors yields an independent set of at least \(h=\lfloor n/720\rfloor\) common units. Use exactly \(h\). For all sufficiently large \(n\), given **any** previously assigned subset of these bits, the next bit has both conditional probabilities at least \(1/548\).

To prove this, keep the prior values fixed and write \(N_0,N_1\) for the passing counts with next \(a_v=0,1\). Turning a one into a zero at fixed \(b_v\) does not raise \(V\), so \(N_0\ge N_1\). For the other direction start at a zero. Let \(T\) be the neighbors of \(v\) having \(a=1\). The independent choice of common units allows all these neighbors to be edited without disturbing any of the prior pins.

* When \(T\ne\varnothing\), turn off \(a\) at all of \(T\), clear the whole first cell of \(T\) in a fixed vertex order, and turn on \(a_v\). The cleared cell pays for the possible increase of one in the local count. All neighbors now have \(a=0\), so no edge loss is created. Given the output and \(T\), every old bit is determined except the cleared \(b\) at its first member. The number of preimages per output is at most \(2(2^8-1)=510\).
* When \(T=\varnothing\), use the direct flip if it passes. This map has at most one preimage per output.
* If the direct flip fails, the original loss is at least \(m/16-1\). Since \(V\le5L\), there are at least \((7n/16-1)/5\) active cells. The current cell is inactive since its flip raises the loss, and at most \(n/720\) cells have previously fixed bits. This leaves at least \(n/12\) movable active cells for \(n\ge72\). Clear any one of them and turn on \(a_v\). Each initial word has at least \(n/12\) distinct passing outputs. Each output has at most \(3n\) inverse choices of cleared site and its former nonzero pair. Counting these edges gives at most \(36N_1\) starting words in this case.

Together these give \(N_0\le547N_1\). Positive counts at an empty prefix follow from the zero word, and the same comparison then keeps each conditioning event nonempty. By the chain rule the mass of each particular string of the \(h\) common bits is at most \((547/548)^h\). This estimate is for the already truncated target distribution.

## Cost of transmitting the shared values

For chart \(j\), allow any fixed character layout, and any dependence inside each side of its chosen cut. Suppose the left side transmits only a classical state of cardinality \(d_j\) or a quantum state on a \(d_j\)-dimensional Hilbert space to the right. Any shared randomness known externally to both sides is part of the chart choice or crossing state. Compute the common values separately from the emitted left and right characters. Under the target these two readings are identical. Under a quantum proposal the diagonal mass at \(u\) is \(\operatorname{tr}(\rho_u E_u)\le\operatorname{tr}(\rho_u)\operatorname{tr}(E_u)\), with subnormalized left states \(\rho_u\) and right measurement operators \(E_u\). Their trace sums are one and \(d_j\); a classical state is the diagonal case. Coarsening to the two readings and applying Cauchy–Schwarz bounds the original affinity by \(\sqrt{d_j(547/548)^h}\).

For a menu with weights \(\lambda_j\), the charts can have different cuts and different common units. Apply the preceding bound separately and use \(\sqrt{\sum_j\lambda_j q_j}\le\sum_j\sqrt{\lambda_j q_j}\) on the full word. This proves
\[
 \|P-Q\|_{\rm TV}\ge 1-(547/548)^{h/2}\sum_j\sqrt{\lambda_jd_j},\qquad
 C(P,Q)\ge \frac{(548/547)^h}{(\sum_j\sqrt{\lambda_jd_j})^2}.
\]
The second inequality follows from \(1=\sum P\le(\sum\sqrt{PQ})^{2/3}(\sum P^2/Q)^{1/3}\), with infinite cost if a target atom is missed. Any full extension retaining the emitted character word inherits the moment bound. Polynomially many polynomial-dimensional charts therefore have exponentially small affinity. The constraint on information passed across the cut is essential to the sampler class. [General shared-bit affinity bound](common-bits-across-every-guarded-syndrome-order.md)

For an independent finite check, fix the set \(A\) of head ones. There are \(2^{|A|}\sum_{j=0}^{(m-1)\mathbin{\rm div}16-|A|-|E(A)|}\binom{n-|A|}{j}\) passing completions, interpreting negative upper limits as zero. The checker compared that formula to full literal enumeration and computed 379 conditional probabilities. The smallest in these controls was \(8/43\). It also checked 86,870 neighborhood configurations through degree eight, attaining exactly 510 preimages in the nonempty-neighbor case. [Conditional counts and map checks](../experiments/conditional_bits_on_verified_character_words.py)

    python3 -B experiments/conditional_bits_on_verified_character_words.py
