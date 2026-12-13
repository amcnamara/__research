# A shared inversion circuit at every unique puncture of a dense SAT list

A satisfiable list has \(m=7\binom n3-r\) distinct proper signed clauses on \(n\) ordinary binary names. Its named word is unique for \(0\le r<B=\binom{n-1}{2}\). The literals and the clauses can arrive in arbitrary orders. Put \(U_i=\{a:i\subsetneq a,\ 1\le a\le n\}\) in the bitwise address order. Let \(V\) consist of the sites whose complemented word bit has already lost its positive readout, as determined by the sharp per-site radius \(D_i\). Thus \(i\in V\) exactly when \(r\ge D_i\). [Sharp per-site radii and the full-witness lower](sharp-positive-address-comparisons-on-punctured-sat-lists.md)

**Theorem.** A polynomial-size AND/OR/NOT circuit returns the entire positive SAT word on every such input with at most
\[
 \left\lceil\log_2(R+1)\right\rceil \quad\text{shared NOT gates},\qquad
 R=n+\sum_{i\in V}\min(2,|U_i|)\le3n .
\]
It takes only the original fixed-length sign and address fields. At fifteen names the exact cost is four for \(0\le r\le68\) and five for \(69\le r\le90\). There is also a growing family \(n=2^{2a}-1\) on which the exact cost increases from \(2a\) to \(2a+1\) and stays equal to the higher price on \(\Theta(n^{3/2})\) consecutive radii. The lower bounds concern freely indexed rows. The positive circuit works unchanged on rows delivered in sorted order.

## Locating a stratum on the received rows

Fix \(i\in V\), let \(u=|U_i|\) and \(h=\min(2,u)\). An incident scope contains \(i\) and exactly \(q\) strict upper names in
\[
 b_q=\binom uq\binom{n-1-u}{2-q}
\]
ways. Use zero for impossible binomial coefficients, \(b_{>q}=\sum_{j>q}b_j\), and \(b_{\ge q}=b_q+b_{>q}\). Summing all strata gives \(B\). Write \(A_q\) for the number of all unsigned scopes containing at least \(q\) upper names. The known integer \(A_q=\sum_{j=q}^3\binom uj\binom{n-u}{3-j}\) includes scopes without \(i\).

On each received literal form the positive bits “strictly above \(i\)” and “covers \(i\) and is negative.” The first is the conjunction of all one-positions of \(i\) being present and some outside one-position being present. The second uses the same covering test and the received sign bit. Let \(E_q\) mean that at least \(q\) of the three slots are strictly above \(i\). Its count on the complete satisfying catalogue is \(7A_q\), independently of the word. Denote the number of omitted rows satisfying \(E_q\) by \(e_q\). For \(1\le q\le h\), the Boolean
```math
 I_q=[e_q<b_{\ge q}]
     =[\#_{\mathrm{received}}E_q\ge7A_q-b_{\ge q}+1]
```
is a positive threshold on input bits. Set \(I_0=1,\ I_{h+1}=0\), agreeing with \(r<B\) and \(b_{\ge h+1}=0\).

For \(0\le q\le h\) flag a clause if \(E_{q+1}\) holds, or if \(q\) strictly upper literal slots and a **different** negative slot covering \(i\) exist. Call this positive predicate \(F_q\). When exactly \(q\) names are strictly upper the additional covering slot must equal \(i\). Thus
```math
 E_{q+1}\ \Longrightarrow F_q\ \Longrightarrow E_q,\qquad
 \#_{\mathrm{saturated}}F_q=7A_{q+1}+(4-x_i)b_q .
```
Use the received count to form the positive bit
```math
 Z_q=[\# F_q\ge 7A_{q+1}+3b_q-b_{>q}+1].
```
A threshold outside the attainable range is implemented by its Boolean constant.

If \(I_q=1\) and \(I_{q+1}=0\), the number of erased flags is at most \(e_q\le b_{\ge q}-1\) and at least \(e_{q+1}\ge b_{>q}\). Subtraction from the two saturated counts gives \(Z_q=1-x_i\). The endpoint conventions preserve these inequalities. An empty stratum has \(b_{\ge q}=b_{>q}\) and cannot meet the two opposite inequalities since \(e_q\ge e_{q+1}\). There is always a first transition from one to zero. Multiple transitions can occur and all selected \(Z_q\)'s agree.

## Returning the positive word with one shared inverter

Choose the first transition. Its index \(q\) equals the length of the initial string of true \(I_1,\ldots,I_h\). Write \(P_j=I_1\land\cdots\land I_j\) with \(P_0=1\). For \(1\le j\le h+1\) send the following positive wires to the inverter:
\[
        W_j=P_{j-1}\land(I_j\lor Z_{j-1}).
\]
These are the unary thresholds of \(q+Z_q\), on *all* abstract signatures. For \(j\le q\) both the prefix and \(I_j\) are true. At \(j=q+1\) the wire equals \(Z_q\), and later prefixes are false. In particular the wires are monotone across all comparable signatures, including ones that never arise on legal clauses. Once their complements are available the named bit is
\[
                x_i=\bigvee_{j=0}^{h}\bigl(P_j\land\neg W_{j+1}\bigr).
\]
For \(i\notin V\) the published single positive row count already gives a wire carrying \(1-x_i\). Its complemented wire is the output at this site. Combining these two constructions gives exactly \(R\) wires presented to one shared inverter. The standard layer inverter sorts positive counts and uses one shared NOT at each level of a balanced binary division of the \(R+1\) possible weights. The row counts, sorting networks and final gates have polynomial total size. [Three-stratum compiler and original gate expansion](../experiments/three_positive_strata_on_dense_signed_sat_lists.py) · [Shared layer inverter](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py)

## A growing interval with an exact price

Take \(a\ge2,\ p=2a,\ H=2^a,\ n=H^2-1\). A name of binary weight \(w\) has \(l=2^w-2\) strict lower names and \(u=2^{p-w}-1\) strict upper names. At \(w=a\) the two counts are \(H-2,H-1\). Substituting into the sharp threshold gives
\[
 r_*=\binom{H^2-H}{2}+\frac{(H-1)(H-2)}2 .
\]
At every other weight \(\min(l,u)\le H/2-1\). The next threshold is
\[
 r'=\binom{H^2-H/2-1}{2},
\]
since weight \(a+1\) attains the latter bound with zero mixed-pair gain. In particular
\[
 r'-r_*=(H-2)(H-1)^2/2+\binom{H/2-1}{2}>0 .
\]
For \(r_* \le r<r'\) only the \(\binom{2a}{a}\) central-weight sites lose their individual positive readouts. Their upper sets have at least two members. The compiler uses \(n+2\binom{2a}{a}\le2n+1\) wires since \(\binom{2a}{a}\le2^{2a-1}\). Thus \(p+1\) NOTs suffice. The published one-bit comparison at \(r_*\), extended by common deletions and both sign chains, forces \(p+1\) NOTs on the whole named output. Below \(r_*\), \(p\) are both necessary and sufficient.

At \(n=15\) the six weight-two sites enter \(V\) at 69 and four weight-three sites enter at 78. Those four each have just one strict upper. All others keep positive readouts through radius 90. The successive wire counts are 15, 27 and 31, which price the entire unique range.

| Names | First higher price at \(r\) | Last \(r\) in the central-weight interval | Wires there | Exact NOTs there |
|---:|---:|---:|---:|---:|
| 15 | 69 | 77 | 27 | 5 |
| 63 | 1,561 | 1,710 | 103 | 7 |
| 255 | 28,785 | 30,380 | 395 | 9 |

## Gate and word checks

At seven names and the last unique radius, the flattened circuit has 149,693 gates and four shared NOTs. It returns all 128 complete words on independently scrambled and punctured lists. The checker verifies the local construction on all 42 abstract signatures across heights zero, one and two and on all 273 comparable pairs.

At fifteen names the checker compiles each of the 91 unique radii. At every radius from 69 through 90 it executes the original row gates, positive Batcher comparators and final shared inverter on ten arrays. At site 3 the strata have 55, 33 and 3 incident scopes. Choosing upper-tail omission counts \((36,3),(35,3),(35,2),(36,2)\) exercises every tail signature, including two valid transitions at one site. One hundred thirty-four tests reach the exact accepted or rejected threshold value. The last two arrays at every radius are the comparable pair that forces the extra circuit inversion. Exhaustive bit-parallel comparison against all 32,768 words established uniqueness on all 220 arrays, containing 683,210 signed clauses. The finite arithmetic also checks the growing interval through 80 address bits. General exact costs outside the stated intervals remain open. [Executable tests](../experiments/check_three_strata_at_the_last_unique_sat_lists.py)

On a raw chain each site can rise only when its stratum advances. Charging these advances to a matching of omitted unsigned addresses determines the exact unrestricted cost on all remaining Mersenne radii. The polynomial gate-size question remains at the last 31-name radius. [Omission transport and two-rise words](the-unrestricted-inversion-price-at-every-unique-mersenne-sat-radius.md)
