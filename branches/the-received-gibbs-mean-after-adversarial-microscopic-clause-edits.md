# The Gibbs decision survives edits to the received microscopic clauses

Replace up to \(2^{-28}N\) rows of an original \(N\)-row side-thirteen print by arbitrary ternary clauses, allowing new names. At \(t=2^{-256}\), the Gibbs mean of the **received** loss fraction still decides the clean SAT gap at its original threshold and additive precision \(2^{-26}\), for both printers. On every legal starting formula the minimum of the received CNF plus an explicit universal offset estimates this received mean. The estimator needs only the received clauses and a minimum-loss oracle. In particular the corruption may destroy the entire recognizable gate layout.

On YES, a word sampled from the corrupted Gibbs law passes the original sharp verifier with probability at least \(1-2^{-m}\), where \(m\) is the clean old clause count. An estimator succeeding on two thirds of random perturbations **of each input** suffices for the same SAT decision, including independent row replacements at rate \(2^{-32}\). Conversely, on every sufficiently large YES image, altering only anchor signs in fewer than \(2^{-20}N\) rows can put the actual mean above the opposite margin. The exact largest universal corruption radius lies between the proved bounds. [Original mean and physical calibration](the-unconditioned-energy-of-an-unordered-robust-reprint.md) · [The two literal packet mixtures](entangled-row-processors-writing-the-numbered-physical-gap.md#identical-individual-laws-on-two-genuine-printed-promises)

## Uniform comparison on a common word

Write \(F\) for the number of failed clean microscopic clauses, \(F'\) for the number failed on the received list, and \(d\) for the number of substitutions. Use all assignments on the union of the old and new names. Unused bits are fair and cancel from each Gibbs expectation. Then \(|F'-F|\le d\) on **every** assignment, including every filling of all missing names. The original threshold and inventory are
\[
 N=4as,\qquad O=4G,\qquad \tau=(O+3m/32)/N,\qquad
               76\cdot8480m\le N\le100\cdot39920m .
\]
Here \(a=19,25\) is the number of microscopic clauses per private block, \(s\) is the count of parity rows, \(G\) counts the gates, and \(v\) is the minimum old loss. We use the stronger original lower bound \((m+4v/3)/s\le1/8480\). The clean minimum is \(O+2v\). All statements are invariant under simultaneous renamings, complements and row or literal permutations of the clean data and the edits. [Native inventories and positive wire comparison](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

For an energy \(L\), define \(\phi_L(u)=\log_2\mathbb E_{\rm fair}2^{uL}\), with derivative equal to the Gibbs mean of \(L\) at log activity \(u\). The pointwise edit bound gives \(|\phi_{F'}(u)-\phi_F(u)|\le |u|d\). By convexity, splitting the clean pressure increment into six intervals of length 32 gives
\[
 \begin{split}
 \mathbb E_{-256}' F'
 &\le \frac1{192}\log_2\mathbb E_{-256}'2^{192F'}
  =\frac{\phi_{F'}(-64)-\phi_{F'}(-256)}{192}\\
 &\le \frac1{6}\sum_{w\in J}\mathbb E_{-w} F +\frac53 d,\qquad
 J=\{224,192,160,128,96,64\}.                                      \tag{1}
 \end{split}
\]
The same right-hand side therefore controls an exponential moment. Estimating the mean just once at the original temperature gives no such comparison under an extensive edit.

## Six warmer estimates on the genuine law

For \(w\in J\), summing the private blocks with microscopic activity \(t_w=2^{-w}\) gives raw weight \(\rho_w^H\) for the number \(H\) of wrong parity rows. Let \(h_j\) be the original private sum at \(j\) true literals, with the common factor of two removed. Then \(\rho_w=h_0h_2^3/(h_1^3h_3)\). The 12 rational inequalities
\[
                         8t_w<\rho_w<16t_w
\]
follow by substituting the two literal tables in the checker. They use the genuine bare and decorated activities at *each* of the six temperatures. Conditional on raw values and the anchor, a private block of \(a\) rows has at most 8,192 fillings and at least one filling attaining its minimum. Consequently \((\mathbb E F-\mathbb EH)/N\le8192t_w\) at this temperature. [Literal private partition and parity ratio](the-full-five-row-partition-and-its-quartic-parity-bound.md)

The original positive wire theorem compares the unrestricted raw partition \(Z(z)\) to the partition \(Z_0(z)\) with the clean parity checks satisfied:
\[
             Z_0(z)\le Z(z)\le Z_0(z)(1+\sqrt z)^{s_C},
\]
where \(s_C\le s\) counts clean rows. Its proof uses the original side-thirteen expansion, and applies throughout \(0<z\le2\rho_w\). At \(z\in[\rho_w,2\rho_w]\), set \(r=z^2\) and \(q=4r(1+r^2)/(1+6r^2+r^4)\). Then \(q\le4r\le2^{12-2w}\) and \(-\log_2 q-\log_2 5>2w-15\).

For completeness, fix old bits in the clean sector. A clause of old loss \(V_c\) with \(g_c\le5\) gates contributes between \(q^{V_c}\) and \(q^{V_c}5^{V_c}(1+32q)\) after removing common factors, and has at most \(V_c+32g_cq\) expected failed gates. Entropy relative to the minimizing assignments gives
\[
       (\!-\log_2 q-\log_2 5)(\mathbb E V-v)
                  \le m+4v/3+64mq.
\]
The gate orientation sum then yields \(\mathbb E_0 H\le O+2\mathbb E V+64Gq+32G r^2\). These are the pointwise gate and entropy estimates of the positive comparison with the displayed value of \(q\). Bounding the raw derivative by the secant from \(\rho_w\) to \(2\rho_w\) adds at most \(s\log_2(1+\sqrt{2\rho_w})\). Using \(m,G\le s\), the remaining normalized raw error is at most
\[
 \left(64+\frac{128}{2w-15}\right)q +32r^2 +2\sqrt{2\rho_w}
                     <2^{4-w/2}.
\]
The first two terms increase to their stated upper bounds at \(z=2\rho_w\). The checker compares rational squares for the last strict inequality. We have obtained
\[
     \mathbb E_{-w}F/N \le \frac{O+2v}{N}
       +\frac{2(m+4v/3)}{(2w-15)N}
       +\frac{2^{4-w/2}}{4a}+8192\,2^{-w}.                         \tag{2}
\]
[Clean-sector gate and entropy bounds](positive-wire-contraction-for-the-unpinned-robust-row-mean.md#controlling-the-derivative-without-a-phase-assumption)

Let \(c\) be the mean of the six coefficients \(2/(2w-15)\), and \(u\) the mean of the last two error terms in (2) at \(a=19\). Put \(\delta=2^{-28}\). For \(d\le\delta N\), (1) and (2) give the following three bounds by rational arithmetic.

| Quantity | Certified bound |
| --- | --- |
| On YES, \(\tau-\log_2\mathbb E_{-256}'2^{192F'}/(192N)\) | \(\displaystyle\ge(3/32-c)/(100\cdot39920)-u-5\delta/3>1.50174\cdot10^{-8}\) |
| On NO, \(\min F'/N-\tau\) | \(\displaystyle\ge (3/32)/(100\cdot39920)-\delta>1.97591\cdot10^{-8}\) |
| On any legal parent, \((\mathbb E_{-256}'F'-\min F')/N\) | \(\displaystyle\le c/(76\cdot8480)+u+8\delta/3<2.38796\cdot10^{-8}\) |

For the second row every clean NO assignment fails at least \(O+3m/16\) clauses. For the third, \(\min F'\ge O+2v-d\). Both decision margins exceed \(2^{-26}\), including the smaller YES margin. At precision \(2^{-26}\) a universal score is
\[
                    \min\{1,\ \min F'/N+7\cdot2^{-29}\}.
\]
The third bound is below twice the offset, and the offset is strictly below the tolerance. SAT queries can minimize this **received** loss by threshold decision on named assignments in polynomial time. The guarantee is a promise on input provenance and size of the edit. The evaluator need not find the parent, the edits, or a representation of the altered physical law.

## Sampling, random perturbations and the conditional implication

On YES, Markov's inequality applied to the exponential moment in (1) gives
\[
       \Pr_{-256}'[F'\ge N\tau]\le 2^{-192\cdot2^{-26}N}\le 2^{-m}.
\]
On NO every sampled word has \(F'>N\tau\). A word with \(F'<N\tau\) on YES also obeys \(F<O+3m/16\) after dropping new bits and filling missing clean names arbitrarily, since \(d\le 2^{-28}100\cdot39920m<3m/32\). The original pointwise decoder gives \(F\ge O+2V(\operatorname{dec}x)\), so its old word passes \(V<3m/32\). The generator of the clean instance can keep its decoding map. For an importance proposal of reverse second moment \(C\) relative to the *received* law, the same passing event has proposal mass at least \((1-2^{-m})^2/C\), by Cauchy–Schwarz.

Consider any polynomial-time implementable random corruption of each clean image with expected row replacements at most \(2^{-32}N\). The replacements may be dependent and may use knowledge of the input. With probability at least \(15/16\) the edit is within the proved radius. Suppose a uniform quantum polynomial-time numerical procedure is accurate to \(2^{-26}\) with probability at least \(2/3\) over the corruption and its own coins **for each clean image**. A SAT decider makes the appropriate clean image and threshold, draws one such corruption and compares the returned score to \(\tau\). Both good events occur together with probability at least \(29/48>1/2\). Independent full redraws amplify the decision. Conversely, SAT in BQP supplies the received-minimum estimator with arbitrarily small fixed error on all bounded corruptions, hence with probability above \(2/3\) on every such per-input draw. This includes iid row replacements at the stated rate. A single average over unknown base inputs would require a different reduction.

Thus a uniform estimator with this per-input noise guarantee exists exactly when SAT is in BQP. Constructing it would give \(P=NP\) under the external premise \(P=\mathrm{BQP}\). The uniform estimator remains open.

## Four changed literal signs add one compulsory failure on YES

The four closing clauses of one actual private block on anchor \(A\), endpoint \(v\), and pad \(p\) are \((A,v,\pm p)\) and \((\neg A,\neg v,\pm p)\). Change only the signs of the two negative anchor occurrences to positive. Whatever the endpoint and pad, the closing loss is now exactly \({\bf1}\{A=0\}\). Changing the two positive anchor signs to negative instead gives \({\bf1}\{A=1\}\). On either printer the internal junctions can simultaneously incur zero loss for arbitrary raw literals and fixed anchor. Set all three path bits to the anchor, take each right bit true, and satisfy the single helper clauses and the optional triangle pair with their private bits. The checker exhausts both orientations, both anchor values and every filling.

Choose two distinct ordinary blocks in *clean* groups. Apply opposite closure choices. These four sign flips replace two originally nonnegative block minima by a combined minimum of exactly one for every raw word and anchor. Every untouched crossing group still costs at least one since its four parity discrepancies have odd total. There are \(4G=O\) crossing groups. On YES a perfect section attains their baseline and satisfies every original clean parity row. It still attains \(O+1\) with optimal private fillings of the altered pair. For \(l\) disjoint pairs the exact received minimum is \(O+l\).

The indexed procedure takes \(l=\lfloor3m/32+2^{-26}N\rfloor+1\). There are 960 available clean pairs per gate in the gate groups alone, and the inventory bounds ensure enough pairs. The new Gibbs mean is above \(\tau+2^{-26}\) solely by its minimum. It uses
\[
             4l/N\le 3m/(8N)+2^{-24}+4/N<2^{-20}
\]
for every sufficiently large YES print of either kind. This works on the complete reduction image. Every raw variable name, literal position, unordered scope and clause length is preserved. With canonical numbering the substitutions are computable from the inventory. Any simultaneous scrambling transports the same counterexample. This fixed-threshold counterexample concerns the actual Gibbs readout. Other functions of the noisy instance could still recover the clean decision.

## A midpoint that is itself an original legal print

There is a different ambiguity about provenance even if the received formula must itself be legal. Use a header \((v,j,k)\), \(v=1,2,3\), and two sequences of \(B\) copies of the same four ordinary clauses enforcing a three-bit parity, for even \(B\). The two end formulas enforce equal versus opposite parities in the two sequences. In the middle formula switch the parity of precisely the last \(B/2\) copies of the second sequence. The old minima are \(0,B/2,B\), respectively, on the same \(8B+3\) rows. Signed multiplicities per copy fix the gates, wire sizes, compact ranks and thresholds. [Packet-local physical address proof](a-modular-reduction-to-the-numbered-physical-energy.md)

For one switched copy, label a gate's six attachment positions by \((0,x,0,y,z,z)\) and each by the number of previous uses of that wire. The two literal four-clause gate lists have the same per-name totals. Comparing their 84 pairs of positions gives 31 changed attachments and four changed inversion flags. The original names' earlier counts cancel, and all ten fresh wires of a copy start with the same relative numbering and empty history. Thus these counts apply at every copy, including adjacent switches. Each changed attachment is one passive coordinate of its side-five module. It occurs in four clean groups, each with 16 signed ordinary clauses, changing one literal in each. Three microscopic rows per private junction carry that literal. A changed flag switches the addressed right-hand bit in all 16 signed ordinary clauses of crossing group 120. The two lists of parity corners differ in one signed bit per position. Flags therefore change 48 rows and attachments change 192, on disjoint positions. Different attachment destinations remain distinct surviving hub names after compaction. One switched copy changes exactly \(31\cdot192+4\cdot48=6144\) received rows.

For \(h(s)=\lceil\sqrt{s}\rceil^2\), the gate and hub counts are
\[
 G_B=15+28B,\qquad H_B=h(36+72B)+3h(2+12B)+66+80B .
\]
The two header helpers each have six occurrences and the \(12+20B\) derived wires have three apiece. The other terms count the reference and the three old parity sites. Hence \(N_B=16a(124G_B+156H_B)=16a(32800B+O(\sqrt B))\). The midpoint is at exactly \(3072B\) rows from each end. It realizes the smallest common Hamming-ball radius for that pair, converging as a fraction to \(6/(1025a)\). Its own minimum \(O+B\) exceeds the shared upper decision margin \(N_B(\tau+2^{-26})\) for sufficiently large \(B\), since \(16\cdot25\cdot32800/2^{26}<1/4\). Its numerical law is well defined even though either clean provenance is possible at this larger radius.

## Reproduction

The checker verifies the 12 exact warmer activities, 300 rational pressure comparisons with substituted and newly named clauses, and 294,912 literal completions with edited anchor signs. Six direct indexed layouts reproduce the exact midpoint distances and every changed anchor literal. On the two 19-old-clause YES controls, 12 changed signs suffice to cross the opposite margin in prints of 27,811,136 and 36,593,600 rows. At \(B=1024\), the proved arbitrary-edit radii are 38 and 50 rows, while 3,684 and 3,876 targeted sign flips respectively force the opposite decision. The formula for \(N_B\) gives growing checks without materializing the full lists.

    python3.13 -B experiments/check_printed_row_substitutions_and_the_gibbs_mean.py
    python3.13 -B experiments/check_quantum_queries_for_writing_the_physical_gap.py
    python3.13 -B experiments/check_unordered_robust_reprint_energy.py
