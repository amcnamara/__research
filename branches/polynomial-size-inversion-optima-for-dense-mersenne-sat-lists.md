# Polynomial-size circuits at the exact inversion price of dense Mersenne SAT lists

Consider \(n\) ordinary nonzero binary names, \(p=n.\mathrm{bit\_length}()\), and a freely indexed array of distinct proper signed ternary clauses. Every slot has \(p\) address bits and a negative-sign bit. There are \(7\binom n3-r\) rows with \(0\le r<B=\binom{n-1}{2}\). On every satisfiable input the output must give the whole unique positive word. The only nonmonotone gates available are shared, charged NOTs.

**Theorem.** For \(n=2^p-1,\ p\ge14\), explicit polynomial-size circuits attain the exact minimum at every unique radius. The cost is \(p\) below the first vulnerable site threshold \(D=\min_iD_i\) and \(p+1\) from \(D\) through \(B-1\). At the last radius the previous polynomial compiler uses \(p+2\). The upper below \(D\) and both lower bounds come from the signed address comparisons. The contribution here is an efficient upper on the entire remaining interval. The construction also achieves exactly \(p\) throughout the unique range for every \(p\ge22\) with \(2^p-n\ge42\sqrt{p2^p}+3\). [Site thresholds and lower bounds](sharp-positive-address-comparisons-on-punctured-sat-lists.md) · [Earlier polynomial circuit](three-positive-strata-for-the-last-unique-indexed-sat-witness.md) · [Unrestricted optimum from omission transport](the-unrestricted-inversion-price-at-every-unique-mersenne-sat-radius.md)

## Two statistics that can share their first negations

Let \(H\) be the sum of the unsigned address Hamming weights in all received slots, \(S\) the total number of negative slots, and \(z\) the number of zeros in the forced word. The sevenfold unsigned scope inventory gives the exact possible range endpoints \(H_{\min},H_{\max}\) by deleting the \(r\) most or least expensive scopes with their allowed multiplicities. Write \(W=H_{\max}-H_{\min}\). Since each missing row has three addresses of weight from 1 to \(p\), \(W\le3(p-1)r\). The total negative count in the full satisfying catalogue is \((3n+z)B\). Each missing row removes at most three negative slots, so
\[
                S-(3nB-3r)=zB+e,\qquad 0\le e\le3r.
\]
All constants are computed before receiving the array.

Choose positive integers \(w,s\) with \(B-2w+2>0\). Count address-weight thresholds at \(H_{\min}+w,H_{\min}+2w,\ldots\) through \(H_{\max}\). Count sign thresholds at \(3nB-3r+sB,3nB-3r+2sB,\ldots\) through \(4nB\). These are positive sorting thresholds on the original raw bits. Supply the two lists to **one** shared inverter. Its input count is
\[
      M=\lfloor W/w\rfloor+\left\lfloor\frac{nB+3r}{sB}\right\rfloor .
\]
It costs \(\lceil\log_2(M+1)\rceil\) NOTs. Each exact interval indicator is now available by an AND. If the selected address interval starts at \(h\), then \(h\le H\le h+w-1\). If the selected sign interval has index \(j\) starting from zero, then
\[
    l_j=\max(0,js-\lfloor3r/B\rfloor)\ \le z\le\
    u_j=\min(n,(j+1)s-1).
\]

## Reading light sites and charging the rest

At site \(i\) let \(N_i\) be its number of received negative occurrences, \(c_i\) its total number of received occurrences and \(d_i=7B-c_i\) the number omitted. Thus \(\sum_i d_i=3r\). The quantities \(H+N_i\) and \(H-c_i\) have positive threshold circuits. In one slot they sum the respective scores
\[
        |a|+[a=i\text{ and negative}],\qquad |a|-[a=i].
\]
For the first score only the unary threshold at \(|i|+1\) changes. Add the positive option that the address covers \(i\) and the sign is negative. Every strict superset already passes. For the second score only the unary threshold at \(|i|\) changes. Conjoin the presence of a bit outside \(i\), which excludes exactly the equal name from that threshold. Sum the slot scores using sorting gates.

In the selected address interval use
\[
 F_i=[H+d_i\ge h+B-w+1],\qquad L_i=[H+N_i\ge h+w+3B].
\]
For each fixed \(h\) these are positive thresholds, and the paid interval indicators select them. When \(F_i=0\), \(d_i\le B-w\). If \(x_i=0\), the full negative count is \(4B\), so \(H+N_i\ge h+4B-d_i\ge h+w+3B\). If \(x_i=1\), the full negative count is \(3B\), so even \(H=h+w-1\) misses the threshold. Thus \(L_i=1-x_i\) on each light site. A heavy site with \(F_i=1\) consumes at least \(B-2w+2\) omitted occurrences. There are at most \(K=\min(n,\lfloor3r/(B-2w+2)\rfloor)\) of them on any complete word.

The previous site's positive unary wires \(V_{i,k}\) have total \(q_i+1-x_i\), where \(0\le q_i\le2\) is its active stratum. Its positive prefix flags \(P_{i,k}\) recover \(x_i=\bigvee_k(P_{i,k}\land\neg V_{i,k})\). This includes the one-wire version where the site has a direct positive complementary read. For each site form a first wire \(F_i\lor L_i\) and then one wire \(F_i\land V_{i,k}\) for every \(k\). Their total is \(1-x_i\) when light, and \(1+q_i+1-x_i\) when heavy. The complete list therefore has weight
\[
       z+\sum_{F_i=1}(1+q_i)\ \in\ [l_j,u_j+3K].
\]

## The second shared inversion

Let \(l_*=\max_j l_j\). Append exactly \(l_*-l_j\) ones as unary padding selected by the paid sign interval, using only positive gates on its indicators. All padded weights now lie in the single interval starting at \(l_*\), of width at most
\[
        L=\min(n,s-1+\lfloor3r/B\rfloor)+3K .
\]
The ordinary shared layer inverter on this range costs at most \(\lceil\log_2(L+1)\rceil\) NOTs. Its binary interval decisions identify the total weight \(a\). On that layer the complement of a wire is the positive threshold that the other wires have at least \(a\) ones. This inverts the original list and its padding in the stated budget. For each site the final output is
\[
 \neg(F_i\lor L_i)\ \lor\
 \left(F_i\land\bigvee_k(P_{i,k}\land\neg(F_i\land V_{i,k}))\right).
\]
Every displayed complement comes from this second inverter. The interval selection, per-site counting, padding and final recovery all have polynomial gate count. The compiler repeats a fixed module on the received rows and supplies full positive sorting networks for the global counts. Its materialization routine takes only the received bits as inputs. [Original layer inverter](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py) · [Two-stage gate compiler](../experiments/two_weight_intervals_for_dense_sat_word_circuits.py)

## The dyadic boundaries

Take \(w=\lfloor B/4\rfloor\) at the large sizes here. Then \(K\le5\) and \(L\le s+16\). The address threshold count is at most \(12(p-1)\) for these sizes, since \(W/w\le12(p-1)(B-1)/(B-3)<12(p-1)+1\).

At \(p=14\), use \(s=41\). The last-radius sevenfold census gives 106 address thresholds and 399 sign thresholds. These counts dominate their respective values at earlier radii. The stages cost at most nine and six, respectively. For this fixed size monotonicity of \(W(r)\) on the unique range follows because every newly added top census element is at least the newly added bottom element. At \(p\ge15\), use \(s=100\). Then \(12(p-1)+(2^p+1)/100<2^{p-6}\), first at \(p=15\), with increasing slack. The two stages cost at most \(p-6\) and seven. This upper of \(p+1\) also covers every intervening non-Mersenne size of the same bit width because the first-stage counts obey the same inequalities. At \(r=B-1\) every site with both a strict lower and a strict upper admits the signed comparable pair. At Mersenne sizes the old rail count is \(n+2(2^p-2p-2)+p\), since the \(p\) sites of weight \(p-1\) each have just one strict upper. This exceeds \(2^{p+1}-1\) for \(p\ge5\). Thus the new polynomial circuit saves a whole NOT on a growing class where the unrestricted optimum was known.

For the general statement put \(t=2^{\lceil\log_2\sqrt{2^p/p}\rceil}\), \(s=t-17\). The second stage costs at most \(\log_2t\). Under the stated gap condition,
\[
      n+2 < (2^p/t-12p)(t-17),
\]
because \(17\cdot2^p/t+12pt\le41\sqrt{p2^p}\). At \(p\ge22\) the stride and both factors are positive. The first stage then costs at most \(p-\log_2t\). The sign chain that starts at all ones and ends at all zeros forces \(p\), proving exactness.

## Literal controls and remaining sizes

The four-name raw circuit has 79,408 gates and was evaluated on all sixteen words after independent row and slot permutations. At seven names all 128 words passed. Using the light-site test everywhere on those same inputs misses ten words and fails 117 actual clauses. At fifteen names it misses six and fails 403 clauses. At fifteen names the tests included omissions of one specified signed polarity, occurrences concentrated at one name, and the two ends of the unsigned weight spectrum. Across the three sizes 184 words passed on 153,784 actual clauses. Directly recomputed omission masses and upper tails agreed with every heavy flag, every total of the original wires and every padded weight. The local score gates passed 43,176 literal assignments and 165,684 single-bit increases. The checker also prices 156 large cases, including seventeen Mersenne final radii and nine explicit sizes in the second exact interval. Large costs are obtained from the proved circuit counts and exact census rather than materializing the large circuits. [Gate, clause and integer checks](../experiments/check_both_calibrated_intervals_on_signed_sat_words.py)

The small 31-name, 434-omission control still uses seven NOTs in the earlier practical compiler. Six follow there from the finite-promise upper-closure construction. Polynomial size as an asymptotic property permits a finite exceptional table. A small explicit six-NOT circuit for that particular control is still a distinct implementation question.
