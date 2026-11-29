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
