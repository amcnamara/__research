# The temperature response of a received ordinary clause

Fix one of the two five-row printers. Write \(a=19\) for the bare printer and \(a=25\) for the decorated one. Each signed parity row gives four ordinary source clauses. Each of those gives \(a\) received clauses, with one common anchor for the entire input. At activity \(t>0\) a complete word with \(F\) failed received clauses has weight \(t^F\). Let \(H\) count wrong parity rows and \(s>0\) count all parity rows. Define \(e=\mathbb E F/(4as)\) and \(p=\mathbb E H/s\).

**Theorem 1.** There are explicit rational functions \(u,\Delta\), depending only on the printer, for which
\[
                 4a e=u(t)+\Delta(t)p.
\]
The identity holds conditional on every raw word and either anchor. It also holds for any law on those variables when the private sites are drawn from their Gibbs conditionals. Under the full law the probability of a raw word is proportional to \(\rho(t)^H\) for the rational function \(\rho\) below. For \(0<t<1\),
\[
 \frac{(1-t)^3}{4}<\Delta(t)<(1-t)^3,\qquad
 \lim_{t\uparrow1}\frac{\Delta(t)}{(1-t)^3}=\frac14.
\]
The contrast decreases strictly from one to zero. At \(t=1\), every conditioned mean \(e\) equals \(1/8\). [Native polynomial construction](../experiments/marked_temperature_response_of_native_parity_rows.py)

## The exact marked ordinary-clause sum

Let \(h_j(t)\) be the literal private-assignment polynomial of a block with \(j\) true source literals at a fixed anchor. For bits \(x_1,x_2,x_3\) with sum \(j\), put
\[
 h_j=2\sum_{d\in\{0,1\}^3}t^{[|d|\ {\rm even}]}\prod_{i=1}^3 L_{x_i,d_i},
 \qquad L_{1,d}=2(1+t^d),\qquad L_{0,d}=t^d\big[(1+t)t^d+2\big].
\]
For the decorated printer multiply each \(L_{x,0}\) by \(1+t\) and each \(L_{x,1}\) by \(2\). These factors sum the actual private choices on one occurrence. The closing pad gives the initial factor two. Permuting the three source literals preserves \(h_j\). The fixed anchor has either value with the same section polynomial. [Literal block identity](../lean/FiveRowThermal.lean)

A correct parity row has truth counts \(1,1,1,3\) in its four source clauses. A wrong row has counts \(0,2,2,2\). Write
\[
 A=h_1^3h_3,\qquad B=h_0h_2^3,\qquad
 \rho=B/A,\qquad u=tA'/A,\qquad \Delta=t(B'/B-A'/A).
\]
For a fixed raw word with \(H=h\), marking the actual failed received clauses by a variable \(z\) gives the conditional probability generating function
\[
 \left(\frac{A(tz)}{A(t)}\right)^{s-h}
 \left(\frac{B(tz)}{B(t)}\right)^h .
\]
The private blocks use distinct names. They factor after the common anchor is fixed, and both anchor sections give the displayed polynomial. Differentiating at \(z=1\) gives \(su+\Delta h\). Summing over the raw word proves the first assertion without any independence condition between parity rows. Conditional on a full Gibbs draw, the same private summation at \(z=1\) before normalization gives the raw weights \(A(t)^s\rho(t)^h\). Relabeling names or clauses and consistently complementing variables preserves both counts under the corresponding bijection. [Earlier cold observable](the-unconditioned-energy-of-an-unordered-robust-reprint.md)

## A finite sign certificate

Cancel common factors in the rational function
\[
 \frac{t(B'A-A'B)}{(1-t)^3AB}=\frac{P}{Q}.
\]
Take coprime integer polynomials with \(Q(0)>0\) and primitive joint content. The table gives degrees, constant coefficients, and the least coefficient over **all** degrees from zero to the degree of \(P Q'-P'Q\).

| Printer | \(\deg P,\deg Q\) | \(P(0)=Q(0)\) | \(\deg(PQ'-P'Q)\) | Least coefficient |
| --- | --- | ---: | ---: | ---: |
| Bare | 19, 23 | 113724 | 41 | 90720 |
| Decorated | 9, 12 | 405 | 20 | 4800 |

For both polynomials all coefficients of \(P,Q\) are positive, and \(4P(1)=Q(1)\). These integer checks establish \(1/4<P(t)/Q(t)<1\) on the entire open unit interval. The proof also checks \(t(B'A-A'B)Q=(1-t)^3ABP\) by multiplication. Thus the stated order at one and absence of interior zeros hold without numerical root isolation. The same identity gives \(\Delta(t)<0\) for \(t>1\). Independently, division gives \(16[(A-B)/(1-t)^4](1)=A(1)=B(1)\). [Integer polynomial certificates](../experiments/check_marked_temperature_response.py)

The full enumerator evaluated 16,384 bare and 131,072 decorated private words, including both anchor values. It checked 640 whole raw-word and anchor conditionals in three shared-row systems, including opposite signs on the same triple, at activities \(2^{-256},1/8,1/2,7/8,1\). The two ways of computing the marked received mean agreed as exact fractions. At the registered cold activity, \(1-10t<\Delta(t)<1\) and \(0<u(t)<27t\). Run the checker from the repository root with Python 3.12 or later and SymPy. [Finite reproducer](../experiments/check_marked_temperature_response.py)

    python3 -B experiments/check_marked_temperature_response.py

## Repetition at any temperature below unit activity

**Theorem 2.** For either printer and each rational \(0<t<1\), repeat each parity orbit \(L\) times with fresh private names and the same raw bits and anchor. There is an explicit \(L=O((1-t)^{-4})\) for which estimating the ordinary-clause failure fraction to \(\Delta(t)2^{-25}\) decides the entire registered robust gap. At the registered activity \(t_c=2^{-256}\), one copy suffices at the coarser absolute error \(2^{-25}\). The physical comparison uses the same MGG premise as the numbered interval theorem. The estimator itself remains open at these parameters. [Repetition count, row generator and threshold](../experiments/marked_temperature_response_of_native_parity_rows.py)

Let \(q=\rho(t)^L\). On the raw words the exact weight is proportional to \(q^H\), and the expected failure fraction remains \((u+\Delta\,\mathbb E_q H/s)/(4a)\) because the received row count also increases by \(L\). For every distribution of raw words resolved by \(H\), its Gibbs expectation of \(H\) is increasing in the odds. Indeed the derivative with respect to the log odds is the variance of \(H\). Thus \(q\le\rho(t_c)\) suffices to retain the earlier upper bound, and the pointwise lower bound applies to every word. Put \(G=2m+P\), where \(P\) counts positive literal occurrences in the \(m\) old clauses. On a YES input,
\[
 \mathbb E_q H\le 4G+2m/497+s\,2^{-125}.
\]
On a NO input every word has \(H\ge4G+3m/16\). The reduction knows \(m,G,s\) when constructing the query. It uses the rational threshold \((u+\Delta(4G+3m/32)/s)/(4a)\). [Complete numbered minimum interval](the-original-clause-tilts-in-the-numbered-minimum-loss-bound.md)

The size inequality \(s\le29936m\) improves the previous uniform \(39920m\). To see it, count the square-padded occurrence lists of the actual wires. An original bit contributes two occurrences when its literal is positive and one when negative. Their combined \(3m+P\) occurrences need at most \(2(3m+P)\) hub vertices, since \(\lceil\sqrt j\rceil^2\le2j\) for positive integers \(j\). Each of the \(P\) private negations and \(m\) carries occurs three times and needs exactly four hubs. The common zero occurs \(2G+2m\le12m\) times and needs at most \(16m\) hubs. For \(m\ge4\) this last bound follows from \((\sqrt{12m}+1)^2\le16m\), and \(m=1,2,3\) give \(16,25,36\) or fewer. Altogether there are at most \(44m\) hubs and \(5m\) gates. Each hub prints 624 parity rows and each gate contributes another 496, so \(s\le29936m\). One all-positive clause attains equality. The two sides of the threshold have margin at least \(\Delta(t)\) times
\[
 b=\frac{3/32-2/497}{100\cdot29936}-\frac{2^{-125}}{76}
   > 2.99725\cdot10^{-8} > 2^{-25}.
\]
At \(t_c\), even \((199/200)b>2^{-25}\), and Theorem 1 gives \(\Delta(t_c)>199/200\). [Actual square padding and row counts](exact-matching-repair-loss-on-synchronized-four-row-lifts.md)

Conversely, knowing the minimum of the *received* clauses suffices to approximate the same observable. That minimum equals \(L(4G+2v)\) for original loss \(v\), since each private block attains its own minimum for either anchor. With \(N=4aLs\), return
\[
          \frac{u(t)}{4a}+\Delta(t)\frac{\min F}{N}.
\]
By the numbered bound the error is at most \(\Delta(t)[2/(497\cdot8480)+2^{-125}]/76<\Delta(t)2^{-27}\). A SAT oracle finds \(\min F\) by binary search on the received clause list. This calculation uses the printer type and the activity, and is invariant under consistent renaming, switching and reordering. For either fixed printer a uniform bounded-error polynomial-time quantum estimator at the stated accuracy is therefore equivalent to SAT in BQP. The implication from \(P=\mathrm{BQP}\) also requires construction of the estimator. The same equivalence holds for a polynomial-time computable rational activity schedule with inverse-polynomial \(1-t\) and polynomial bit length. The reduction and precision then both have polynomial cost. [Original anonymous observable reduction](the-unconditioned-energy-of-an-unordered-robust-reprint.md)

## The cost as the activity approaches one

Integration of Theorem 1 gives
\[
 \frac{(1-t)^4}{16}\ \le\ -\log\rho(t)
 =\int_t^1\frac{\Delta(x)}x\,dx\ \le\ \frac{(1-t)^4}{4t}.
\]
In fact \(-\log\rho(t)\sim(1-t)^4/16\). Hence the least repetition count attaining the registered raw odds is
\[
 L_{\min}=\left\lceil\frac{\log(1/\rho(t_c))}{\log(1/\rho(t))}\right\rceil,\qquad
 \lim_{t\uparrow1}(1-t)^4 L_{\min}=16\log(1/\rho(t_c)).
\]
The code uses rational comparisons. When \(\rho(t)\le1/2\), an integral dyadic bound on its reciprocal suffices. Otherwise \(\lceil176/(1-\rho(t))\rceil\) copies meet the target since \(-\log \rho\ge1-\rho\) and \(253\log 2<176\). The exact counts at \(t=7/8\), certified by outward logarithm enclosures, are 9,374,284 bare and 9,307,291 decorated. The checker constructs two complete small repeated prints at \(t=2^{-132}\). These prints have 456 and 600 received clauses. [Exact budget and printer controls](../experiments/check_repeating_native_parities_toward_unit_activity.py)

There are two converse statements about this observable. First, for any repetition count, the input-independent value \((u+\Delta/2)/(4a)\) has error at most \(\Delta/(8a)\). This prices the order of the precision even when \(L\) can be arbitrarily large. Second, suppose the unrepeated raw parity system has maximum site degree \(D\). Given all other raw bits, flipping one site in a tested row interchanges agreement and disagreement at that row and changes the total loss by at most \(D\). The conditional odds lie between \(q^D\) and \(q^{-D}\). Therefore
\[
 |p-1/2|\le \tfrac12\tanh\big(DL\log(1/\rho)/2\big)
        \le DL\log(1/\rho)/4 .
\]
This holds for every row and every signing on the full raw law. The side-thirteen compiler has \(D\le48\), irrespective of old occurrences. Thus when \(t\uparrow1\) and \(L=o((1-t)^{-4})\), the same input-independent value attains error \(o(\Delta)\). In particular it eventually answers all instances to \(\Delta2^{-25}\). The bound concerns what the numerical oracle reply must reveal. [Native degree bound](exact-matching-repair-loss-on-synchronized-four-row-lifts.md) · [Conditional-odds tests](../experiments/check_repeating_native_parities_toward_unit_activity.py)

    python3 -B experiments/check_repeating_native_parities_toward_unit_activity.py

On connected unrepeated parity systems, the entire vector of private loss counts can carry exponentially little information about opposite source promises throughout $3/4\le t\le1$. The signed projection and its moment boundary use the same literal polynomials. [Complete warm loss records](warm-private-loss-records-on-redundant-signed-parities.md)
