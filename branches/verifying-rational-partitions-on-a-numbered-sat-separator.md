# Verifying rational partitions on a numbered SAT separator

A newly generated 18-pivot packet exposes a nonintegral packing on the normal input path of the fractional separator. The unique four-site cyclic optimum is \(17/4\). Its largest rate denominator is 228. Direct reconstruction from each of the two signed clause streams verifies every site capacity, dual inequality, conditional rounding step and cut multiplicity. The reader returns two complete physical words of costs **50 and 48** at a strict cutoff of **50.625**. Both constant exterior orientations cost 51 after optimal completion. This packet is a constructed numbered 15+15 source for testing the algorithm. It carries no assertion about its frequency in the outer SAT reduction. [Production reader](../experiments/fractional_pieces_on_contaminated_numbered_sat_quotients.py) · [Packet and literal scores](../experiments/check_rational_partition_on_a_new_numbered_sat_packet.py)

## What an independent reader can verify

Let \(w_e=w_{e,0}+w_{e,1}\) be the total received multiplicity of quartet \(e\). For each offered piece \(S\), recompute \(p_S=\sum_{e\subseteq S}w_e\). Check the size cap and the following inequalities for the returned rational rates \(\lambda_S\) and site prices \(y_v\).
\[
 \lambda_S,y_v\ge0,\qquad \sum_{S\ni v}\lambda_S\le1,\qquad
 \sum_{v\in S}y_v\ge p_S\quad\text{for every offered }S .
\]
The reported primal and dual must equal \(\sum_S\lambda_Sp_S\) and \(\sum_v y_v\). Their difference must lie within the specified tolerance times \(\sum_e w_e\). Weak duality follows by summing the piece inequalities against the feasible rates. Complete each site to rate one with its singleton. These operations require only exact rational arithmetic and the finite menu.

Let \(R_e\) be the total completed rate hitting \(e\) and \(A_e\) the total containing all of \(e\). The exponential clock construction gives a cut probability \(q_e=1-A_e/R_e\). There is a direct verification of the entire ordered rounding transcript without running its priority update. At uncovered sites \(U\), a proposed next piece \(B\) must equal \(S\cap U\) for a positive-rate group. For each previously untouched \(e\) meeting \(B\), replace its provisional charge \(w_eq_e\) by zero if \(e\subseteq B\) and by \(w_e\) otherwise. All previously untouched rows disjoint from \(B\) keep their provisional charge. The changes averaged over candidate groups, weighted by their rates, sum to zero. For one untouched row the partial-hit rate is \(R_e-A_e\), exactly \(q_eR_e\). Summing over rows proves the identity at each step. The verifier also checks that the reported piece attains the minimum change. At termination the remaining provisional mass is zero. Recount the true and false targets on every crossing scope and the signed errors of the returned word on all internal scopes. This independently prices a complete partition, including each removed copy. [Exact certificate verifier](../experiments/verify_received_fractional_quartet_partition.py) · [Earlier clock argument](fractional-site-covers-for-native-words.md)

## A certified nonintegral input

Begin with the thirteen cyclic translates of \(\{0,1,2,4\}\) modulo 13, ordered by translation index. In the first scope replace 0 by 5. Give a scope multiplicity two precisely when it contains 5 and multiplicity one otherwise. There are 18 measured rows. In a double scope both targets occur. Each occurrence becomes the actual cyclic address of a different numbered pivot after an exterior-name shuffle. At every pivot the other fourteen pairs in each bank use 56 filler sites, all distinct from the four measured sites.

At the four-site cap each offered nonempty piece is exactly one quartet. In the producer ordering the incidence matrix \(B\) has determinant of absolute value 228. An optimal vector of piece rates, in the same order, has numerators
\[
 (79,24,67,42,40,43,78,65,45,75,30,58,95)
\]
over 228. Multiplication by \(B\) gives one at every site. Set \(y_5=5/4\) and every other \(y_v=1/4\). Each quartet price equals its multiplicity and the dual value is \(17/4\). All site prices are positive, so equality of objectives forces every capacity to be tight. Invertibility gives uniqueness of the rates. Direct enumeration of the disjoint sets of at most three scopes gives integral optimum 3. From the physical input the distinguished site is recovered as the sole common site of the doubled scopes. The audit computes the absolute determinant again using the recovered names.

There are 4,050 full-bank comparisons on 573 different supports. The 196 filler-only scopes each have mass 18. A pairing of the fourteen left filler pairs with the fourteen right filler pairs gives 14 disjoint such scopes. Adding this unit-rate packing to the central solution proves a lower bound of \(252+17/4=1025/4\). Extending the preceding dual by \(9/2\) per filler site proves the matching upper bound on this full menu. The mixed scopes have mass at most two. Every filler-only scope has total price 18. At both tested caps the full-bank menu consists of the 573 quartet columns. The solver's independently checked primal and dual give the same value.

The no-solver path at tolerance \(1/16\) gives a certified primal of \(231/73>3\) and an explicit rational dual of approximately 4.28038, with gap below \(18/16\). Its conditional clock check finishes at cut 15. For the exact optimum, shifting \(2^{-90}\) between two equal-profit primal rates preserves the exact objective and their binary64 values but violates a site capacity. Shifting the same amount between two site prices preserves the dual objective and binary64 values but underprices a tight quartet. Both modified certificates are rejected by the named inequalities. Exchanging the first two rounded pieces leaves the entire final partition and cut intact but fails the next-step minimum test.

## Charges and physical word selection

The seeded numbered generator uses the same signed packet on both physical printers. Its seed 1 was the second tested after zero for strict improvement of the two cyclic-fit costs over both constant costs. The first twelve stars have three positive-positive and three negative-negative filler pairs in each bank. The other six have two pairs of each kind. The remaining filler pairs have opposite signs. For the cyclic reader, filler sites have their default bit. Under either global orientation the optimal pivot pays a base of \(12\cdot3+6\cdot2=48\) over all stars, plus the number of stars with four false measured literals. The two constant words add three failures apiece. A fresh signed fit adds two and zero.

| Input to the bounded fit | Offered pieces | Primal = dual | Clock mean | Cut by target 0 and 1 | Internal errors | Total measured errors |
| --- | ---: | ---: | ---: | --- | ---: | ---: |
| Cyclic, cap 4 | 13 | \(17/4\) | 16.08157212 | 7 + 8 = 15 | 1 | 6 |
| Cyclic, default cap 12 | 14 | 11 | 7 | 3 + 4 = 7 | 5 | 5 |
| Full banks, either cap | 573 | \(1025/4\) | 3796.08157212 | 474 + 3321 = 3795 | 25 | 2020 |

The four-site cyclic mean is exactly \(5057371675601478042853565387/314482417405898252322963060\). The full mean is exactly 3,780 higher. At cap 12 the cyclic menu has an additional nine-site piece. Its dual upper of 11 applies to that offered menu. Deleting one minimum-incidence site from all thirteen gives an unoffered legal twelve-site piece that preserves **15** of the 18 rows. This supplies a concrete check on the quantifier in the upper certificate.

The instrumented reader receives only the shuffled numbered clauses. It re-reads both bank signs and cyclic row addresses, calls the production LP, and verifies both returned certificates. A separate call to the unchanged public reader must return the same two complete Boolean maps. Only divisor 1 passes the quotient tests. Both cap choices select the cyclic candidate, and each map is evaluated on all 10,260 ordinary or 13,500 decorated clauses as well as the 540 recovered ternaries. The full-bank entries in the table are the fit before its last independent piece-orientation step. These finite receipts support the certificate and derandomization interface used by the nonlocal-exchange constructor. Its full-inventory coverage requires a separate argument for the existence of valuable pieces in the offered menu. [Actual nonlocal-exchange controls](../experiments/check_fractional_cuts_after_nonlocal_signed_clause_exchanges.py)

A clean archive of `1ce32ddb` ran this certificate and two-printer replay in 2.63 seconds. The nonlocal-exchange controls and the earlier ordered-selector, hidden-clone and fallback checks also passed from the same archive.

Run the reproduction with Python, NetworkX and the Z3 Python bindings installed.

```sh
python3 -B experiments/check_rational_partition_on_a_new_numbered_sat_packet.py
```
