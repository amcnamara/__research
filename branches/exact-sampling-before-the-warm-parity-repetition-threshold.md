# Exact full draws on the warm signed parity reprint

Take a nonempty list of proper signed ternary parity rows. Print its four ordinary clauses per parity row and either microscopic printer on every ordinary clause. Copies have fresh private names and one common anchor for the whole input. A word with \(F\) failed microscopic clauses has weight \(t^F\), for rational \(0<t\le1\).

**Theorem 1.** On every registered side-13 robust print, the signed input gives an exact draw of all the received names whenever
\[
                         q^2\ge31/33,\qquad q=\rho(t)^L ,
\]
where \(L\) is the number of copies per parity row and \(\rho\) is the ratio of the wrong to correct native sections. The algorithm accepts arbitrary row order, name permutations, literal order and bit gauges. Its reverse second moment is one. At fixed degree and a fixed rational activity and copy count it takes \(O(N\log(N+1))\) expected elementary operations on a print of length \(N\), including reading the signed input and restoring the private bits. With growing parameters the rational arithmetic has polynomial bit cost in the explicit print and activity length. This result uses the local incidence rules and holds independently of the spectral hypothesis used to compare the cold physical mean with the old optimum. [Executable model](../experiments/sampling_the_warm_signed_parity_reprint.py) · [Native section and repetition formulas](the-temperature-response-of-a-received-ordinary-clause.md)

The same algorithm takes general signed parity prints with a computable incidence certificate. In each sorted triple, count each of the four even and four odd forbidden corners. Counts must agree within each parity. Equal opposite orbits multiply the raw weight by a constant. Divide the signed surplus multiplicities by their positive greatest common divisor \(g\) and put \(q=\rho(t)^g\). The raw weights are exactly \(q^H\), with \(H\) the resulting integer-weighted mismatch count. The case of all zero surpluses, as well as \(t=1\), gives independent fair source bits. Every original ordinary clause, including canceled copies, is retained for the final native completion. The signed decoder verifies the full multiset equality and provides the map back to observed coordinates. [Certified input decoder](../experiments/recovering_signed_five_row_paths.py) · [Exact named private conditional](../experiments/winding_at_signed_five_row_junctions.py)

## A rational test for a whole-source update

Let \(d_i\) be the total remaining multiplicity at \(i\), and \(K_{ij}\) the total multiplicity containing both \(i,j\), with \(K_{ii}=0\). Among the incident unit rows suppose \(h\) favor one at \(i\). The conditional probability of one is
\[
          p_i(h)=q^{d_i-2h}/(1+q^{d_i-2h}).
\]
For \(q<1\), the largest increment over two consecutive allowed fields, counted as one step of \(h\), is
\[
 a_i=\begin{cases}(1-q)/(1+q)&d_i\ \text{odd},\\
 (1-q^2)/(2(1+q^2))&d_i\ \text{even}.
 \end{cases}
\]
Indeed the logistic derivative is even and decreases away from zero. The most central field interval has endpoints \(-1,1\) or \(0,2\) according to parity. For zero degree the same even bound suffices.

Use one uniform mark for every exterior completion of the same update. If \(U\) is the set of unresolved sites, each row touching another unresolved site contributes its multiplicity to the width of the possible \(h\) interval. The updated site remains unresolved with probability at most \(a_i\sum_{j\in U}K_{ij}\). If \(v_i>0\) satisfy
\[
                \kappa=\max_j\frac{\sum_i K_{ij}v_i}{v_j/a_j}<1,
\]
the weighted uncertainty with weights \(w_i=v_i/a_i\) drops in conditional expectation by a factor at most \(1-(1-\kappa)/n\) per uniform site update on \(n\) sites. This follows by subtracting the previous uncertainty at the chosen site before summing the bound on its replacement. The executable tests both \(v_i=1\) and the degree prices given below. In particular it works whenever \(\max_i 2d_i a_i<1\). When the four vertex stars of \(K_4\) are the parity rows, every edge bit has degree two. At \(q=7/12\), its actual coefficient \(4a_{\rm even}<1\) while \(4a_{\rm odd}>1\).

For a block of \(T\) independent updates, the probability of any ambiguity at the end is at most \(n(\max w/\min w)\exp[-T(1-\kappa)/n]\). Take \(T\) large enough to make this at most one half. Generate successive independent blocks further into the past until a whole block has a unique image. Apply every newer stored block in its original chronological order. A stationary initial state at any deterministic earlier horizon gives the same output once a coalescing block appears. The probability that it fails to appear tends to zero, proving exactness. At most two blocks are generated on average. The implementation draws an integer threshold for the whole probability table by revealing a uniform binary fraction only until its interval separates the relevant rational boundary. Its initial 24-bit index is refined without rounding any update probability. [Propp and Wilson, published 1996](https://www.stat.berkeley.edu/~aldous/206-RWG/RWGpapers/propp_wilson.pdf) · [Huber, published 2004](https://arxiv.org/abs/math/0405284) · [Earlier signed Fano application](eliminating-exteriors-on-dispersed-cubic-fano-ports.md)

## The side-13 ceiling from the actual incidences

An unshared hub site has 24 raw rows. In its module it meets 12 coordinates in each other shore, with both raw twins. A hub has at most eight interface coordinates and one additional occurrence attachment. A shared hub coordinate belongs to exactly two modules since each edge color is a matching. Its degree is 48. An attachment belongs to one hub and one side-five gate module and has degree 32. The other gate sites have degree 8 or 10, the latter when they take a crossing. The attachment is on the passive shore and does not take a crossing. All these degrees are even. Assign prices \(v=31\) at degree 48, \(v=20\) at degree 32 and \(v=16\) elsewhere. [Wire and crossing printer](../experiments/robust_matching_repairs_on_four_row_lifts.py)

| Site | Upper bound on the sum of its neighbor prices with row multiplicity | Ratio to its price |
| --- | ---: | ---: |
| Unshared hub | \(48\cdot16+16\cdot15+2\cdot4=1016\) | \(1016/16\) |
| Two hubs | \(96\cdot16+28\cdot15+4\cdot4=1972\) | \(1972/31\) |
| Hub and gate | \(48\cdot16+16\cdot15+16\cdot16=1264\) | \(1264/20\) |
| Other gate site | \(20\cdot31=620\) | \(620/16\) |

In the second row each of the two hubs has already used one of its eight interfaces at the central coordinate. In the third row every other neighbor on the gate side costs 16 because the module has only one attachment. Thus \(\max_j (Kv)_j/v_j\le1972/31<64\). At \(q^2=31/33\) the even increment is exactly \(1/64\), leaving a uniform positive contraction margin even at the endpoint. At \(t=7/8\), outward rational logarithms give maximal integers 1,676 and 1,661 satisfying this test for the bare and decorated printers. When \(t\uparrow1\), every limiting \(L(1-t)^4<8\log(33/31)\) is covered because \(-\log\rho(t)\sim(1-t)^4/16\).

Throughout this certified range every raw parity has failure probability at least \(q^{48}/(1+q^{48})>1/6\). Condition on all sites except one of its three sites to obtain this bound, then average. By contrast the registered YES threshold in raw units is \((4G+3m/32)/s<1/6\), since \(G\ge2m\) and \(s\ge496G\). The warm sampler therefore gives an operation at the same quartic repetition scale with a coefficient too small for that decision rule. At \(7/8\), reproducing the registered cold odds takes 9,374,284 or 9,307,291 copies. Since \(-\log\rho(t)\sim (1-t)^4/16\), every fixed coefficient below \(8\log(33/31)=0.50016285\ldots\) in front of \((1-t)^{-4}\) obeys the sampler certificate near one. A uniform operation retaining the needed decision margin at strong coupling remains open. [Decision margin](the-temperature-response-of-a-received-ordinary-clause.md)

## Direct checks

The checker compares 192 literal source weights after cancellations, 17,496 interval transitions and 98,304 completed updates. A three-site model enumerates all 729 three-update blocks and verifies that the stationary law solves the exact backward replay equation. The block coalescence probability there is \(8/49\). Rare threshold marks are checked on both sides of a non-dyadic probability.

The three real side-13 inputs have 29,936, 39,664 and 10,976 parity rows. On the last, the program starts with shuffled, signed, renamed microscopic clauses and returns all 440,581 and 572,293 bits. The two draws have 92,706 failures on 834,176 bare clauses and 126,630 on 1,097,600 decorated clauses. The exact law is proved by the coupling and native conditional identities. These last scores check which inputs and output names the implementation uses. [Reproducer](../experiments/check_sampling_the_warm_signed_parity_reprint.py)

    python3 -B experiments/check_sampling_the_warm_signed_parity_reprint.py

## Deterministic counting and the actual mean

**Theorem 2.** Throughout the same closed range \(q^2\ge31/33\) on the registered printer, there is a deterministic polynomial-time relative approximation to the absolute physical partition sum and an additive approximation to the actual received ordinary-clause mean. Both allow any supplied subset of raw bits to be pinned, including an extensive subset. The time is polynomial in the explicit signed input, the activity bit length and inverse requested error. The exact sampler also works with these pins. In particular this supplies the actual \(2^{-25}\Delta(t)\) precision in polynomial time at inverse-polynomial distance from unit activity, throughout the stated range. Each signed input is handled, including a frustrated one. [Deterministic counter and marginal evaluator](../experiments/counting_the_warm_signed_parity_reprint.py)

Write every remaining unit parity factor as \(1\) for agreement and \(q\) otherwise. A pin deletes its site from each incident factor and adjusts its required parity. To evaluate the marginal odds of site \(i\), start with all its incident factors at \(i=0\), then switch them to \(i=1\) one by one. For the current factor delete it temporarily. In the resulting model let \(z\) be the probability that its remaining bits favor \(i=1\). This is an exact telescoping product with one factor
\[
                      R(z)=\frac{z+q(1-z)}{1-z+qz}
\]
at each switch. The remaining scope has at most two sites. For one site use its marginal or the complement. For two sites \(j,k\), put \(x=\Pr(X_j=1)\) and \(y_a=\Pr(X_k=1\mid X_j=a)\) in the model with the current factor deleted. Their odd parity has probability \((1-x)y_0+x(1-y_1)\). This uses three smaller single-site marginal calls. A constant factor has known favored bit. Every call removes the previous pivot from its entire incident list. The recursion is exact by depth \(n\), including tables in which the same original sites occur together many times.

For efficient truncation return odds one at depth zero. The derivative of \(\log R(z)\) has maximum \(q^{-1}-q\) on \([0,1]\). Its two reciprocal summands have a convex sum with maximum at an endpoint. The derivative of a probability with respect to its log odds is at most \(1/4\). In the two-site formula the absolute coefficient of \(x\) is at most one, and the two coefficients of the conditional probabilities have absolute sum one. Consequently an error bound \(v_j E\) for each log odds at descendant \(j\) gives parent error at most
\[
             E\,b(q)\sum_j K_{ij}v_j,\qquad b(q)=(q^{-1}-q)/4 .
\]
This compares the exact and approximate arguments on their whole intervening interval. Deleted sites and pins only decrease the available entries of \(K\). For \(C=\max_i d_i(q^{-1}-1)/v_i\) and \(\xi=b(q)\max_i(Kv)_i/v_i<1\), the absolute log-odds error after depth \(h\) is at most \(Cv_i\xi^h\). At depth zero the raw odds lie between \(q^{d_i}\) and \(q^{-d_i}\). At the registered endpoint \(b(q)=1/(2\sqrt{1023})\), and \(1972^2<4\cdot1023\cdot31^2\) proves a uniform positive margin using the same three prices. In the backward sampler, restricting updates to free sites likewise takes a submatrix of the certified influence matrix.

To count, give all free raw bits value zero and compute the exact native two-anchor section of this completion. It is \(2\prod_{j=0}^3 h_j(t)^{n_j}\), where \(n_j\) counts ordinary source clauses with \(j\) true literals at that word. Divide by the product of the successive conditional probabilities of these zero choices in the supplied pin fiber. A log-odds error \(\epsilon/(2n)\) changes each log-probability by at most that amount. The resulting partition estimate lies between \(e^{-\epsilon/2}Z\) and \(e^{\epsilon/2}Z\), within relative error \(\epsilon\) for \(0<\epsilon\le1\). To estimate a parity failure probability, expose its at most three bits. Uniform log-odds error \(\delta\) changes that three-bit law in total variation by at most \(3\delta/4\), by coupling one conditional at a time. Average with the original orbit counts, including both signs of canceled copies, and apply the exact affine response. The reported statistic is the ordinary microscopic failure fraction with both anchor choices summed. [Exact marked identities](the-temperature-response-of-a-received-ordinary-clause.md)

At the registered degree bound each expanded computation node makes at most \(3\cdot48\) calls, and the required depth is \(O(\log(n+1)+\log(1/\epsilon))\). Rational products and sums at any node use at most a fixed multiple of the combined input lengths of its children plus the activity length of the compressed orbit. Induction gives polynomial bit cost for these finite trees. The exponent can be large close to the certified endpoint. At \(q=1\) the raw law and its prefix probabilities are uniform and the recursion terminates at depth zero.

The checker compares literal pinned partition sums, microscopic energy means, and full-depth marginal odds. It also uses a true truncated calculation on a 10,976-row robust input with 1,535 raw pins, where all 32 free words can be independently summed. Absolute physical normalization includes the anchor, repeated private paths and padding. [Pinned and received-name controls](../experiments/check_counting_the_warm_signed_parity_reprint.py)

    python3 -B experiments/check_counting_the_warm_signed_parity_reprint.py
