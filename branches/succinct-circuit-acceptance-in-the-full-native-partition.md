# Succinct circuit acceptance in the full native partition

Let \(C\) be any Boolean circuit on \(m\) bits, \(K=2^m\), and \(H=\#\{y:C(y)=1\}\). There is a connected bounded-occurrence proper 3-CNF whose **row indexer and optimal word** have polynomial-length descriptions computable in \({\rm poly}(|C|+m)\) time. Every output is on the original gap-NO side, even when \(H=0\). On the raw formula and both complete numbered prints, either a factor-two estimate of its partition at \(t=2^{-256}\) or a factor-two estimate of the probability of its specified optimal atom determines the entire integer \(H\). The time requirement for this consequence is polynomial in the **succinct** description length. The expanded source has \(64\cdot 2^m\) rows. [Original numbered printer and block contractions](sat-loss-at-five-row-private-junctions.md)

## The original clauses and their addresses

Use a cyclic list of \(L=4K\) cells, with four distinct raw sites \(u_i,v_i,w_i,e_i\) per cell. Write its index as a two-bit tag and an \(m\)-bit word \(y\). The first three tags are always active. The fourth is active precisely when \(C(y)=1\). There are \(3K+H\) active cells.

At each data triple \((u_i,v_i,w_i)\), print one clause for each of the eight forbidden corners. If the cell is inactive, replace the row forbidding \(000\) by another copy of the row whose forbidden corner differs from \(000\) in the first site. At each bridge \((u_i,u_{i+1},e_i)\), print all eight forbidden corners, including the wraparound bridge. Every clause is a proper signed ternary. A site occurs at most 24 times. An inactive data packet has an indexed repeated clause. All bits occur in the connected incidence graph.

Every bridge and every active data packet loses exactly one row on every old word. Inactive packets can all have zero loss simultaneously at the all-zero word. Thus
\[
     \min V_{\rm source}=7K+H,\qquad
     \frac{\min V_{\rm source}}{64K}=\frac{7+H/K}{64}
                        \ \ge\ \frac7{64}>\frac3{32}.
\]
For either full print the minimum **number** of lost numbered rows is the same, by the pointwise extension theorem, and the all-zero raw word admits its explicit optimal complete lift. The \(j\)-th signed source row is computed by division by sixteen and one conditional evaluation of \(C(y)\). A numbered row address additionally divides by 19 or 25 and computes the private site offsets in its source block. The supplied optimum uses a fixed zero anchor, the true relative path \(0,u,u\lor v,1\), right/helper bits one, pad zero and the optional complementary decoration. Its indexed bit is available in polynomial time with at most one evaluation of \(C\), including at the closing and wraparound rows. Here \(u,v\) in the path denote the first two literal truth bits. [Integer layout and pointwise minimum](lean-pointwise-loss-for-both-five-row-printers.md) · [Indexer and optimal bit program](../experiments/succinct_signed_packets_for_circuit_acceptance.py)

## Exact partition and one-atom probability

Write \(W(\tau)\) for the true local weight given the three literal truth bits \(\tau\). On the raw source \(W(000)=t\) and the other seven entries are one. On either numbered print it is the sum of \(t^{\rm lost}\) over all ten or thirteen private bits at a fixed common anchor. This table is the same at both anchor values by simultaneous complementation of the path and decoration bits. Define
\[
       A=\prod_{\tau}W(\tau),\qquad
       R=\frac18\sum_\tau\frac{W(\tau\oplus 001)}{W(\tau)},\qquad
       B=16A^2 ,
\]
where \(001\) means the first site in the little-endian table order.

For fixed old bits a complete signed packet contributes \(A\), since the eight signs permute the truth vectors. Each bridge is therefore completely independent of its endpoints after its own private bits are summed. The inactive data packet has weight \(A W(\tau\oplus001)/W(\tau)\). Summing over its three data bits gives \(8AR\), and the active sum is \(8A\). Each bridge variable \(e_i\) has two free values. Finally sum the shared anchor when present. With \(a=1\) on the source and \(a=2\) on either full print,
\[
                Z_C=a B^{4K}R^{K-H},\qquad
                \Pr_C[\text{specified optimal word}]
                        =\frac{t^{7K+H}}{a B^{4K} R^{K-H}}.
\]
Every private weight, both anchor orientations, and the number of possible bridge words are included.

At the physical activity \(t=2^{-256}\), exact rational evaluation gives

| Quantity | Raw | Bare | Decorated |
| --- | ---: | ---: | ---: |
| \(\lfloor\log_2 R\rfloor\) | 253 | 250 | 251 |
| \(\lfloor\log_2(tR)\rfloor\) | −3 | −6 | −5 |
| \(\lfloor\log_2 B\rfloor\) | −508 | −408 | −392 |

In all cases \(1/64<tR<1/7\). These finite inequalities can be checked without logarithms by multiplying the positive denominators of the eight exact local masses. Increasing \(H\) by one subtracts \(\log_2 R\) from the partition log and adds \(\log_2(tR)\) to the atom log. The absolute separations both exceed two bits. In particular recovering the atom probability remains a counting task even though a succinct optimizer is supplied.

**Theorem 1.** On this calibration, estimating either positive number to within a factor of two is polynomial-time equivalent to computing \(\#C\), in the following output encoding. An estimate may be given as a signed binary logarithm with additive error at most one, or in binary scientific notation with enough precision to attain that error. Given \(H\), multiply the fixed log constants by \(K,H\) to compute the estimate. Conversely subtract the known constant part and divide by the corresponding nonzero log step. Rounding to the nearest integer gives \(H\). No logarithm of an exponentially long printed rational is required. The fixed rational constants have fixed-size descriptions. Compute their logs to \(m+O(1)\) fractional bits. For example range-reduce a positive rational by powers of two and use the logarithm series in \((v-1)/(v+1)\) with \(1\le v\le2\), whose argument is at most \(1/3\) and whose tail decreases geometrically. The additive error accumulated after multiplication by \(K\) can be made smaller than the fixed remaining rounding margin. The binary integer part of the log has \(O(m+1)\) bits even though \(Z_C\) can be exponentially small in \(K\).

An additive estimate of loss **per row** estimates \(H/K\) at rescaled additive precision. One accepting input changes that source score by \(1/(64K)\) and changes the full numbered failure fraction by \(1/(64cK)\) for \(c=19,25\). An additive estimate of \(K^{-1}\log_2 Z_C\) also rescales into additive circuit acceptance probability, with factor \(\log_2 R\). The distinction in precision persists when every candidate circuit is a valid input to the reduction.

## What would reach the conditional objective

If a uniform BQP procedure produced either factor-two estimate on every indexed image above in \({\rm poly}(|C|+m)\) time with success at least \(2/3\), then CircuitSAT would belong to BQP. Run the procedure, recover the count and test its positivity. This solves a total language because **every** input circuit produces an allowed graph. Indeed each requested bit of the count would have a total BQP decision procedure. Under the external premise \(\mathrm P=\mathrm{BQP}\), this additional estimator would give deterministic polynomial-time counting of accepting inputs and \(\mathrm P=\mathrm{NP}\). Constructing the estimator remains open. The ordinary explicit-input estimator polynomial in the number of printed rows has an exponential allowance on this reduction. The SAT truth value of the produced graph is fixed across the family. The requested numerical observable carries the dependence on \(C\).

For black-box access to the truth table of \(C\), either score at the stated precision requires at least \(K/2\) coherent Boolean queries at bounded error. Otherwise the recovered count gives its parity. A \(T\)-query algorithm has output bias of real multilinear degree at most \(2T\) in the \(K\) truth-table bits. A degree below \(K\) has zero uniform correlation with their full parity character, whereas bounded-error parity computation gives correlation at least \(1/3\). Any query to an indexed row or optimal bit can be implemented with a constant number of coherent truth-table evaluations, including cleanup. Inspecting the description of \(C\) lies outside this oracle lower bound. [Beals et al., JACM 2001](https://doi.org/10.1145/502090.502097)

## Reproduction

    python3 -B experiments/check_succinct_signed_packets_for_circuit_acceptance.py

The checker enumerates the literal private clauses for both anchors and compares the conditional Gibbs table at three rational activities. It evaluates the free shared endpoints by an independent two-state transfer around the entire finite ring, then compares both ordinary and numbered row indexers and both complete optimal-word orientations. The log decoder is tested on neighboring counts, extreme counts and central binomial coefficients through 512 input bits, including errors of exactly one bit in either direction. [Literal, transfer and precision checks](../experiments/check_succinct_signed_packets_for_circuit_acceptance.py)
