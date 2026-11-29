# Reading a hidden assignment through overlapping tuple permissions

**Theorem 1 (November 29, 2026).** On the minimal positive table \(U_z\), each literal permission asks whether the hidden restriction \(z|_{S_g}\) equals one named tuple. For any public scopes, alphabet size \(q\), and hard cap \(T\) on **parallel** quantum queries to these Boolean permissions, the optimum worst-case probability of recovering all of \(z\) is
\[
 \frac1{q^n}\max_{\pi}
       \left(\sum_{\xi\in(\mathbb Z/q)^n}
                 \sqrt{\sum_J\pi_J|\widehat h_J(\xi)|^2}\right)^2 .
 \tag{1}
\]
Here \(n\) counts the used sites, \(J\) ranges over subsets of at most \(T\) distinct permission addresses, \(\pi\) is any probability distribution on these subsets, and
\[
 h_J(z)=(-1)^{\sum_{(g,a)\in J}\mathbf1[z|_{S_g}=a]} .
\]
Fourier coefficients use uniform probability measure. The optimum is identical for a uniform hidden assignment. Formula (1) counts actual row queries on the original star-port printer with the usual reversible XOR return of a fixed-width row. The computational cost of optimizing a growing finite menu can be exponential. The adaptive linear-order lower and upper bounds for recovering the perfect word on the hard bounded-width layout were proved separately. [Decision and witness on the minimal orbit](deciding-minimal-tuple-permissions-and-returning-their-native-witness.md)

## Optimal measurement for translated permission queries

Identify the alphabet with \(\mathbb Z/q\) and write \(G=(\mathbb Z/q)^n\), \(M=|G|\). Suppose a purified algorithm has state \(\psi_z=\sum_\xi\chi_\xi(z)v_\xi\). For a measurement with effects \(B_z\) for the reported answers, the triangle inequality in the direct sum over the measurement outcomes gives
\[
 \sqrt{M P_{\rm av}}
   =\left(\sum_z\|B_z^{1/2}\psi_z\|^2\right)^{1/2}
   \le\sum_\xi\left(\sum_z\|B_z^{1/2}v_\xi\|^2\right)^{1/2}
   \le \sum_\xi\|v_\xi\|.
\]
Changing the basis of each query answer qubit to the two characters of XOR makes a parallel address list multiply its amplitude by \(h_J(z)\). Equal active addresses occurring an even number of times cancel. An idle query can use the positive XOR eigenstate. Distinct address and target-eigenstate lists are orthogonal. Consequently the squared Fourier lengths of the final state are exactly \(\sum_J\pi_J|\widehat h_J(\xi)|^2\), where \(\pi_J\) combines their initial squared amplitudes. Arbitrary initial entanglement and final unitaries preserve this conclusion.

Conversely, prepare a coherent choice of \(J\) of amplitudes \(\sqrt{\pi_J}\) and of a uniform translation \(t\in G\). Query the list with each answer tuple \(a\) replaced by \(a+t|_{S_g}\). Keep the two choice registers. The queried sign on that branch is \(h_J(z-t)\). Orthogonality of the translation characters now makes the Fourier vectors \(v_\xi\) mutually orthogonal, with the stated squared lengths. Write \(e_\xi=v_\xi/\|v_\xi\|\) for the occupied terms. The measurement vectors
\[
     M^{-1/2}\sum_{\xi:\,v_\xi\ne0}\chi_\xi(z)e_\xi
\]
sum in outer product to the identity on their span. They attain the upper bound pointwise for every \(z\). This proves (1). A short certificate for a proposed optimal mixture with energies \(\lambda_\xi\) is \(\sum_{\xi:\lambda_\xi>0}|\widehat h_J(\xi)|^2/\sqrt{\lambda_\xi}\le\sum_\xi\sqrt{\lambda_\xi}\) for every \(J\), provided the occupied frequencies include every possible one. Concavity of the square root supplies sufficiency.

For \(T=1\), choose total active mass \(p_g\) on scope \(g\) of local alphabet size \(L_g=q^{|S_g|}\), with \(\sum p_g\le1\). Expanding the single tuple indicator gives
\[
 \lambda_0=1-4\sum_g p_g(L_g-1)/L_g^2,\qquad
 \lambda_\xi=4\sum_{g:\operatorname{supp}\xi\subseteq S_g}p_g/L_g^2
                  \quad(\xi\ne0).
\]
For example, take binary scopes \(\{1,2\}\) and \(\{2,3\}\). By their exchange symmetry and concavity of \(\sum\sqrt{\lambda_\xi}\), split the active mass \(p\) equally. The sum is \(\sqrt{1-3p/4}+(\tfrac12+\sqrt2)\sqrt p\). Its derivative at one is positive and the function is concave, so the optimum uses \(p=1\). The one-query success is \((3+2\sqrt2)/8\).

## A whole-tuple return and an exact adaptive upper bound on success

A stronger oracle adds the entire \(z|_{S_g}\) to its answer register. Define \(D_T\) as the number of characters whose support is contained in the union of at most \(T\) public scopes. After \(T\) adaptive queries all Fourier support lies in this collection. In a Fourier basis a whole-tuple call shifts an amplitude's character by one supported on the addressed scope. A single Boolean tuple test also only introduces characters on that scope. Induction on the calls proves the support bound for either oracle. Cauchy–Schwarz and \(\sum\|v_\xi\|^2=1\) give the upper bound \(D_T/M\).

For whole-tuple returns this is exact. Prepare a uniform superposition of the coverable characters. For each character choose a public cover, partition its nonzero coordinates among the selected scopes, and kick back those characters of the replies. An inverse Fourier transform now recovers \(z\) with probability \(D_T/M\) on every input. This construction uses only parallel queries, including idle ones where needed. This is the scope-wise specialization of the finite-group oracle-identification theorem of Copeland and Pommersheim, *Quantum* 5 (2021), which applies to a representation of the group. For the two overlapping binary scopes above, the whole-tuple one-call value is \(6/8\). A Boolean tuple-indicator oracle generally fails the group-representation hypothesis, so the equality \(D_T/M\) requires the richer return interface or another attainment proof. [Copeland and Pommersheim, published paper](https://quantum-journal.org/papers/q-2021-03-07-403/)

## One marked tuple and the price of a parallel batch

For one scope with \(L\) possible tuples, let \(r=\min(T,\lfloor L/2\rfloor)\) and \(c=\max\{1/L,(1-2r/L)^2\}\). The exact Boolean-permission value is
\[
          P_{\parallel}(L,T)=
          \frac{(\sqrt c+\sqrt{(L-1)(1-c)})^2}{L}.
\]
Indeed a pattern with \(j\) distinct active names has constant Fourier coefficient \(1-2j/L\). For \(T\le\lfloor L/2\rfloor\) the least possible squared constant coefficient is \((1-2T/L)^2\). For larger \(T\) the minimum is already attained at an integer nearest \(L/2\). Uniformly permuting the \(j\)-set of queried names spreads its remaining Fourier energy equally over the nontrivial characters. To see this, the expected product of two signs depends only on whether the two hidden names agree, so every nonconstant character has the same energy. Cauchy–Schwarz shows that this equal distribution maximizes the sum of square roots at fixed constant energy. Mixing with the empty list realizes every constant energy between the minimum and one. The unconstrained optimum has all \(L\) energies equal. These facts give the formula, including \(T=0\). Certainty first occurs at \(\lceil(L-\sqrt L)/2\rceil\).

For \(L=8\) the single Boolean query succeeds with probability \(25/32\). One whole-tuple query returns the word with certainty. At \(L=16\) six parallel Boolean queries are necessary and sufficient for certainty. An adaptive procedure uses three: put amplitude \(\sin(\pi/14)\) on each name and the remaining norm on a known idle address. Reflection about this state following the marked-name phase gives success \(\sin^2(7\pi/14)=1\) after three steps. These controls use the standard marked-item oracle. They price actual output, including the distinction between adaptive rounds and total calls in a parallel batch. [Boyer et al., quantum searching](https://arxiv.org/abs/quant-ph/9605034) · [Montanaro, nonadaptive query complexity](https://arxiv.org/abs/1001.0018)

## Exact transfer to the signed native clauses

In the fixed ordering, one port reads each tuple permission and all other edges are public. Only the last raw clause of that port's eight-row group varies. Suppose a queried native row returns either the fixed binary encoding \(b_0\) or \(b_1\), selected by \(X_{g,a}\). In the XOR Fourier basis of the row register at mask \(u\), its phase is
\[
       (-1)^{u\cdot b_0}
       (-1)^{[u\cdot(b_0\oplus b_1)]X_{g,a}} .
\]
All controls in brackets are publicly computable. Prepare the permission answer qubit in the negative XOR eigenstate precisely when this control is one, apply a single Boolean entry query, and erase the public controls. Constant rows use the idle eigenstate. Conversely choose the programmed row and a Fourier mask reading any bit on which \(b_0,b_1\) differ, correcting the public sign. This implements an entry query, also when its answer qubit is in superposition of the two eigenstates. Both maps preserve the number of calls and all parallel rounds. At a positive word the earlier bijection between the unique assignment and the perfect native word makes exact output success identical in both encodings. [Literal permission addresses](disjoint-sign-switches-on-one-half-clique-degree-sequence.md)

The checker independently constructs the translated states, a full measurement and positive-semidefinite dual certificates on 84 menus. It tests 1,778 pattern tangents at the finite endpoints and 511 certainty thresholds. For the literal returns it checks 34,372 Fourier-register phase controls, directly materializes 96 programming rows, and reproduces all sixteen adaptive exact outputs in the sixteen-name control. [Spectra and query patterns](../experiments/full_readout_from_overlapping_tuple_queries.py) · [State discrimination and literal checks](../experiments/check_full_readout_from_overlapping_tuple_queries.py)
