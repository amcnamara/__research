# Encoding SAT in two-site component projections

Perfect feasibility of the jointly projected zero tests is NP-complete, even when the printed work input has degree four before the mandatory split and every removed component has at most two sites. A linear-size construction preserves the exact original optimum on coherent restored assignments. Every original clause creates a distinct genuine ternary zero test. For a bounded-occurrence gap source, rounding an arbitrary printed word gives an explicit constant fractional gap as well. [Projection and the forest obstruction](forests-of-jointly-projected-ternary-tests.md)

## Literal construction

Take any nonempty proper E3 formula with \(m_0\) rows and \(v_0\) used variables. For each row \((u,v,w)\), with letters denoting signed literals, introduce private \(h,s\) and form three interface tests
\[
             (u,v,h),\qquad(\neg h,w,s),\qquad(\neg h,w,\neg s).
\]
At any fixed old assignment the minimum of their total failure count is the loss of the original clause. The final two together cost exactly the indicator of \(h=1,w=0\), independent of \(s\). Taking \(h=1\) exactly when \(u=v=0\) attains this minimum.

Host each of the three tests \((a,b,z)\) on a fresh two-site component with the five work rows
\[
       (a,b,d),\quad(\neg d,z),\quad(\neg d,e),\quad
       (\neg e,z),\quad(\neg e,z,a).
\]
The component minimum is the indicator of the single false corner of \((a,b,z)\), as in the forest construction with weight one. Put the \(t=v_0+2m_0\) interface sites in a cycle. On each neighboring pair \(p,q\) add a private \(r\) with \((p,r),(q,r),(\neg p,\neg q,\neg r)\). This connected ring has unique zero fillings at all interface words. Every interface site is in four distinct ring tables and at least one host table, so all are marked hubs. The internal \(d,e,r\) have three distinct incident tables each. Neither bounded single-site elimination nor binary implication contraction removes any of these sites in the direct presentation. Within a host the binary arcs go from \(d\) through \(e\) toward its chosen signed \(z\), with the reversed negative paths. Any path leaving an interface literal enters a private negative \(d,e\) chain or a positive NAND output, which cannot lead back to an interface. NAND arcs from negative outputs lead to interface literals. The signed binary graph is acyclic.

Use the degree-four chunk presentation and the usual occurrence split and padding. The added directed chunk cycles contract back to the preceding graph. After component minimization the paired \(s\) tests merge on equal scopes and reduce to \((\neg h,w)\). The test \((u,v,h)\) depends on all three sites and has a private \(h\) identifying its original row, even if many original scopes coincide. There are exactly \(m_0\) such ternary tests, alongside \(m_0\) binary tests. Each saved hub word lifts at its computed cost. Minimizing over the two new interface bits per row now gives the **exact original loss at each old word**. In particular the projected system has a perfect word exactly when the original SAT input does. Checking an assignment is polynomial, giving NP-completeness on these connected templates. The reduction uses the usual NP-hard proper ternary SAT source. [Håstad, *Some Optimal Inapproximability Results*, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

## Loss on arbitrary printed words

Suppose the original maximum occurrence is \(D\), and put \(B_0=\max(11,2D+4)\). Before the degree-four presentation an old variable has at most two host occurrences per original use plus four ring occurrences. Each \(h\) has eleven occurrences including its ring, each \(s\) ten, and private sites three. The raw work counts are \(T=6m_0+t,\ B=9m_0+2t\) ternaries and binaries, on \(v_{\rm raw}=2t+6m_0\) sites. The chunk presentation adds \(L=\sum_{\deg>4}\lceil\deg/2\rceil\) binary implications. After the public split the printed size satisfies
\[
 m'=7T+6(B+L)\ \le\ 16T+12B+3v_{\rm raw}
       =222m_0+46t\ \le452m_0 .
\]
Here \(t\le5m_0\) and every work name has multiple occurrences. Thus genuinely ternary projections have positive density even measured against the final printed row count.

For an arbitrary printed word let \(F\) be its loss after undoing any public sign gauge. Reading the private occurrence values gives \(p\) failed degree-four work rows and \(c\) failed consistency implications with \(F=p+c\). A false padded binary loses exactly one row at either pad value. An inconsistent occurrence cycle has a descent. Giving each degree-four variable its occurrence majority changes at most two occurrences per inconsistent cycle. The resulting work word costs at most \(p+2c\le2F\), including its chunk implications.

Write this degree-four loss as \(p_0+c_0\), separating the original raw work clauses from the chunk consistency cycles. For each raw site vote over its **work occurrences**, with a chunk repeated according to its number of such occurrences. Making the chunks coherent changes at most \(\lfloor B_0/2\rfloor\) work occurrences per inconsistent chunk cycle, and each such cycle contributes a descent to \(c_0\). The resulting raw loss is at most \(\lfloor B_0/2\rfloor(p_0+c_0)\). Restricting to the original sites produces a word of original loss at most
\[
                          2\lfloor B_0/2\rfloor F .
\]
Conversely every old word has a completely coherent printed extension at exactly its original loss. Hence a source NO loss of at least \(\alpha m_0\) gives a printed loss fraction of at least \(\alpha/(904\lfloor B_0/2\rfloor)\). This is the transported tolerance for the general embedding. The separate every-forest counterexample uses the original larger \(m/32\) threshold on its explicit YES family.

The checker lifted 96 old words at their exact original loss, compared 4,352 alternative interface assignments, and decoded 2,304 corrupted printed words. Controls include all eight signs on one old scope, its satisfiable seven-corner restriction, and signed inputs with gaps in the site numbering. [Compiler and occurrence decoder](../experiments/compiling_clauses_into_two_site_projections.py) · [Literal verification](../experiments/check_compiled_two_site_projections.py)

    python3 -B experiments/check_compiled_two_site_projections.py
