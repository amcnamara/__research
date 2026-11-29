# Ordered-pair colors read the anonymous cover energy

On the growing pair of complete anonymous side-thirteen reprints, joint ordered-pair Weisfeiler–Leman refinement distinguishes YES from far NO in \(O(\log N)\) rounds and gives an additive \(2^{-26}\) estimate of the full thermal mean on the promised family. This holds under either physical printer, every legal routing and every allowed scrambling. For an explicit legal routing even arbitrarily many rounds of vertex refinement give identical full histograms and cannot estimate that mean. Thus the two refinement dimensions have different power on precisely the same inputs. [Vertex-color lower bound](stable-signed-colors-on-the-anonymous-robust-reprint.md) · [Unsigned inverse and certified energy interval](reading-the-old-signed-formula-from-unsigned-robust-clauses.md)

There is a more general input interpretation. On **every** legal print, the signed old clause-to-variable incidence with repeated clauses has a representation by binary relations that are unions of ordered-pair colors after \(O(\log N)\) rounds. The original SAT optimization on this interpreted structure remains unrestricted. In particular the representation by color classes does not supply an invariant naming individual vertices within a common class.

A subsequent bounded-variable argument individualizes all reference hubs over one bounded tuple on every side and every routing. The signed incidence interpretation here then recovers the complete old formula up to isomorphism. [Fixed width for all layouts](fixed-counting-width-on-every-anonymous-robust-reprint.md)

## Which operations the refinement supports

Initialize ordered pairs with equality, the public clause/literal roles and the graph adjacency relation. Update \((u,v)\) using its old color and the multiset of **joint** pairs \((c(u,z),c(z,v))\) as \(z\) ranges over all vertices. If two binary relations \(R,S\) are unions of colors at round \(r\), the number of middle vertices satisfying \(R(u,z)\land S(z,v)\) depends only on the round-\(r+1\) pair color. This gives relational composition, any threshold on the count and a test for zero. Unions, differences and intersections can already be read at round \(r\). Transpose is available because transpose permutes colors at initialization and at every simultaneous update. Unary sets are diagonal restrictions. Counts along a row can be read on the diagonal by composing with the unrestricted relation. Reflexive transitive closure takes \(O(\log N)\) more rounds by Boolean squaring. Thus any fixed number of the following operations, including the stated closures, has that round bound. Exact sorting of pair signatures gives uniform polynomial running time in the received size. The matrix interpretation of graph refinement has also been studied through matrix query languages. [Geerts, ICDT 2019](https://doi.org/10.4230/LIPIcs.ICDT.2019.7)

## Relations on the actual literal-pair graph

Let \(E\) relate literals of the same variable, including equality and the complement edge. If \(I\) is literal-to-clause incidence, \(EI\) gives the unsigned incidences, with one ordered pair per clause and literal representative. Its degrees identify private names, raw names and the anchor as in the inverse theorem. Restrict the unsigned co-occurrence relation \((EI)(EI)^\mathsf{T}\) to private representatives and close transitively. Composing raw-to-private co-occurrence with this closure gives relation \(B\) from a raw literal to every private representative of each block touched by its variable. The relation \(S=BB^\mathsf{T}\setminus E\) on raw literals is their raw primal adjacency. Each underlying raw site has exactly two literal representatives.

Restrict \(S\) to edges having exactly four common neighbors in \(S\) to obtain crossing adjacency \(C\). Each crossing edge has two common raw **sites** and every clean edge has at least six. Set \(K=S\setminus C\). Its connectivity relation \(W\) is logical-wire equivalence on raw literal representatives. Write \(A\) for the active representatives, those incident to \(C\). From active \(u\), membership of a raw \(v\) in its gate module is given by \(E(u,v)\), \(K(u,v)\), or at least six middle representatives in \(KK(u,v)\). The threshold corresponds to three raw names. Restrict this relation to \(A\times A\) to obtain the module equivalence \(M\). Every module has exactly eight active literal representatives, two active coordinates times two twin names times two signs. [Raw common-neighbor and passive seam counts](reading-the-old-signed-formula-from-unsigned-robust-clauses.md)

On \(A\), let \(D=MCM\), let \(J\) be the reflexive transitive closure of \(M\cup D\), and let \(O=J\setminus(M\cup D)\). These relations respectively give adjacency of modules through a crossing, equality of their six-module gate, and the opposite module in that gate. The unary set \(U\) of rows with a nonempty entry in \(O\cap W\) contains the two repeated-output modules in every gate. Let \(Z\) be the reference wire, identified by maximum active population in a wire, and let \(T=A\setminus(U\cup Z)\) denote the two nonreference operand modules per gate. A final gate is represented by the sixteen vertices of \(P=U\cap Z\). All old clause representatives of the same final gate are equivalent under \(J\). This yields \(G=|A|/48\) and \(m=|P|/16\).

Within \(T\times T\) test \((J\cap W)\setminus M\). Its nonempty rows locate gates with repeated operands. Spread that predicate through \(J\). Among nonreference output modules it identifies exactly the old-literal complements, in a set \(U_{\rm not}\). The other nonreference output modules form \(U_{\rm and}\). Let \(X\) be the active representatives of nonreference wires containing no output. They represent old variables, modulo \(W\).

For clarity, a unary set in a product below denotes its diagonal relation. Put \(L=JT\), which takes a gate representative to both its operand modules. Relations for a false-literal wire to the corresponding signed old variable are
\[
     V_- = W X,\qquad V_+ = W U_{\rm not}\,L\,V_- .
\]
The first handles an original negative literal, and the second follows the complement gate of a positive literal. From a final gate's representative, its three false-literal operands can be read with
\[
       H=P\big(L\ \cup\ L W U_{\rm and}\, L\big).
\]
The extra intermediate in the direct term has no image under \(V_-\) or \(V_+\). Thus \(HV_+\) and \(HV_-\) give exactly the two signs of old clause incidence. An actual signed clause is represented by a \(J\)-class in \(P\). Equal literal lists from different final gates are still different old clauses. The interpretation uses the allowable binary relations throughout.

## A decision and an estimate on the growing opposite pair

On each Walsh cover of order \(h\), the two low shores have old occurrence \(4h\) per name, the four high sites have occurrence \(4h^2\), and every old name has equally many positive and negative occurrences. Thus an old wire has \(6h\) or \(6h^2\) gate modules. The smaller row population of \(W\) among \(X\) identifies the low wires even after the received names are scrambled. Restrict both signed incidence relations to those low wires and write them \(F_+,F_-\).

Two different low wires in one old clause require unequal bits if the two signs agree, and equal bits otherwise, for their literal values to differ. Define the odd-step relation as \((F_+^\mathsf{T}F_+\ \cup\ F_-^\mathsf{T}F_-)\setminus W\). The even-step relation consists of \(F_+^\mathsf{T}F_-\), \(F_-^\mathsf{T}F_+\) and \(W\) on low representatives. Repeated doubling composes two paths, adding their parities. An odd diagonal entry exists if and only if the binary difference equations are inconsistent. A shortest inconsistency witness in the two-parity state graph has length at most twice the number of low representatives, so \(O(\log N)\) doublings suffice. The YES cover admits the alternating word. The far NO cover admits no word whose two low literals always differ. This tests the correct promise directly from pair colors.

For a readout of the mean, \(N\) is the clause-vertex count. The private degree 12 occurs precisely in the 25-row printer, and \(h\) is recovered from \(m=16h^2\). On YES take \(l=u=0\). On NO take the integral rounding inward of
\[
  2(h^2-h\sqrt h-1)\ \le\ v\ \le\ 2h^2-h\sqrt h .
\]
The square roots are bounded with integer arithmetic. The previous Walsh and one-shore calculation proves these inequalities; the two branches are selected by the pair statistic. Substituting \(l,u,G,N\) into the calibrated thermal interval and taking its midpoint gives error strictly less than \(2^{-26}\) for both printers. The sparse inverse additionally supplies the individual original clauses and an input-verified interval. An estimator restricted to the pair histograms uses the stated family promise.

## Checks

~~~sh
python3.13 -B experiments/check_ordered_pairs_on_unsigned_robust_reprints.py
python3.13 -B experiments/check_recover_old_clauses_from_robust_reprints.py --full-matched
~~~

The first check applies the binary formulas after the proven module quotient, using bitsets and actual gate-module adjacency with scrambled indices. It recovers 176 signed final representatives over 1,860 permuted module representatives on all eight clause patterns and mixed and repeated rows. At orders two and four the even/odd closure independently decides four opposite covers on 1,344 and 5,376 representatives per input. The second check exercises the preceding stages directly on the received anonymous clauses. The dense all-pairs table of a multi-billion-clause graph is unnecessary for the sparse implementation. [Relational calculation](../experiments/check_ordered_pairs_on_unsigned_robust_reprints.py) · [Anonymous native extraction](../experiments/check_recover_old_clauses_from_robust_reprints.py)
