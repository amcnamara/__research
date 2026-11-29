# Binding bounded wire errors with one physical trit

On the guarded SAT matching source, one measured ternary digit can test whether a single matching has its designated guard active and every inner-wire alias in agreement. With a fixed total disagreement budget \(k\), the sharp worst-case number of binary affine measurement rows on the original split bits is
\[
                         \Theta_k\!\left(N^{\lfloor k/2\rfloor/2}\right),
\]
where \(N=n+m\) counts the variables and clauses of the original proper 3-CNF. At budgets zero and one the exact worst-case counts are one and two. If the measurement can also read the first threshold at the end of a wire-first budget prefix, two rows suffice for **every** positive budget. A different, linear-size proper 3-CNF exposes the same flag and preserves exactly the same source words. [Previous rounding theorem and budget circuit](rounding-imperfect-guards-and-reading-one-common-matching-word.md) · [Constructors](../experiments/binding_alias_errors_with_one_physical_trit.py) · [Literal checks](../experiments/check_binding_alias_errors_with_one_physical_trit.py)

In either interface the least attainable digit is zero exactly when the original formula has an assignment losing at most \(k\) clauses. Given a zero-digit matching, the assignment can be read and checked in polynomial time. Obtaining the physical numerical estimate or such a matching on the complete reduction remains open.

## What the measurement must decide

Start with \(m\ge1\) proper signed ternary clauses on \(n\) used names and the indexed guarded compiler. Each inner occurrence wire has directed exact-one packets \(E(a,\neg b,z)\) on cyclic consecutive copies \(a,b\). The exterior incidence reprint splits a repeated packet port from its master. Its disagreement bit is the XOR of the two named split bits. Let \(J\) be the number of disagreements, \(J_{\rm w}\) the number at the two repeated endpoints of the inner wire packets, and \(h_*\) the master guard at the first original variable check. On this source there are \(R=3(12m+2n)\) split aliases and \(W=2(12m+2n)\) wire aliases. The input budget is an integer \(0\le k\le R\). The measurement must take its specified residue on a budget-legal matching **if and only if** \(h_*=1\) and \(J_{\rm w}=0\).

In the first interface, each measured bit can be any affine form on the complete original split word. The budget may be enforced by auxiliary clauses. Their newly computed Boolean values are outside this list of measurement inputs. In the second interface the list includes a register reporting whether an actual wire discrepancy occurred. Each interface uses one sum of signed Boolean measurements modulo three, with a public offset allowed. All rows are evaluated on the same word. Arbitrary signs, dense supports and an input-dependent choice of the rows are allowed in the lower bound.

If \(J_{\rm w}=0\), all inner packets on a directed cycle obey \(a+z=b\) in the integers. Summation makes every helper zero and all copies constant. An active \(h_*\) therefore activates every clause. Each original clause failed by the resulting assignment requires a disagreement at one of its own logical packets. Thus its loss is at most \(J\le k\). Conversely, any assignment with \(\ell\) failures lifts with \(h_*=1\), \(J_{\rm w}=0\) and exactly one logical discrepancy per failed clause. The old inactive fallback has zero discrepancies. The two measurements constructed below return one on the fallback and zero on all the accepted words. This proves the least-digit assertion, with least digit one in the complementary case. [Explicit lift and extraction](rounding-imperfect-guards-and-reading-one-common-matching-word.md#an-old-word-from-a-single-imperfect-matching)

For the original perfect-versus-\(3m/32\) gap take \(k=\lceil3m/32\rceil-1\). With the exposed flag this yields one two-row query on each of the two complete numerical printers at activity \(2^{-256}\) and tolerance \(2^{-26}\). The numerical reduction uses the proper broad and narrow source predicates and their published gap compiler. A uniform bounded-error quantum estimator accurate on every such input would decide SAT. Under the additional premise \(P=\mathrm{BQP}\), that acquisition theorem would imply \(P=NP\). [Complete numerical transfer](dense-physical-gibbs-checks-on-signed-matching-sources.md#reading-the-complete-physical-records)

## A binary check for sparse discrepancies

Put \(k'=\min(k,W)\), \(s=\lfloor k'/2\rfloor\) and \(a=\lceil\log_2(W+1)\rceil\). A linear check of
\[
                           r_{\rm BCH}=as+(k'\bmod 2)
\]
bits detects every nonempty subset of at most \(k'\) wire aliases. Give each alias a distinct nonzero locator \(v\in\mathbb F_{2^a}\). On the discrepancy support compute the field sums of powers \(1,3,\ldots,2s-1\). If \(k'\) is odd also compute its binary cardinality parity. When the sums vanish so do all power sums \(1,\ldots,2s\), by repeated squaring. On a support of size \(1\le j\le2s\) the first \(j\) sums cannot all vanish. Their coefficient matrix is a Vandermonde matrix with each column multiplied by its nonzero locator. At an odd cap the extra parity removes the remaining possible size \(2s+1\). This uses the classical shortened binary BCH check. The argument above proves the detection property needed here. [Bose and Ray-Chaudhuri, Information and Control 3 (1960), 68–79](https://doi.org/10.1016/S0019-9958%2860%2990287-4)

For growing \(k\) the algorithm also considers the identity check and a greedy check. When \(k'>0\) let
\[
  S=\sum_{j=0}^{k'-1}\binom{W-1}{j},\qquad
  r_{\rm g}=\left\lceil\log_2(1+S)\right\rceil .
\]
Choose each new column of \(\mathbb F_2^{r_{\rm g}}\) outside the sums of fewer than \(k'\) previously chosen columns. At most \(S\) values are forbidden. The last column of a short zero sum would violate this rule. To construct the columns, store for each syndrome \(u\) its least subset size, clipped to \(k'\). After choosing \(c\), the new cost is \(\min(D(u),1+D(u\oplus c))\). This uses \(O(W2^{r_{\rm g}})\) table entries over the whole run. The implementation chooses the shortest of \(r_{\rm BCH},r_{\rm g},W\) before constructing any table. When \(k'=0\) it uses no discrepancy check. A modulus for the field checks can be found by trial division in \(2^{O(a)}=\operatorname{poly}(W)\) time.

Append \(1\oplus h_*\) to the chosen \(r\) syndrome bits. Partition these \(r+1\) binary affine forms into two blocks as equally as possible. In a block of size \(b>0\), measure all \(2^b-1\) nonempty parity sums with coefficient inverse to \(2^{b-1}\) modulo three. A nonzero block word has precisely \(2^{b-1}\) odd parity sums. The contribution is therefore zero or one according as the block vanishes or does not vanish. The sum of the two contributions is zero exactly when both vanish. The row count is
\[
 d_{\rm up}=2^{\lfloor(r+1)/2\rfloor}+2^{\lceil(r+1)/2\rceil}-2.
 \tag{1}
\]
Each syndrome bit is already an affine form of the original split names because each discrepancy is the XOR of its two endpoints. The printed construction adds the common forced-zero stencil to the output rows. All work, including the optional greedy table and writing the actual affine rows, is polynomial in \(N\) and the emitted width.

## An equality matrix inside true matchings

For \(n\ge3\) take the connected formula of overlapping negative triples \((\neg x_i,\neg x_{i+1},\neg x_{i+2})\), \(1\le i\le n-2\). Its zero assignment satisfies every clause and its maximum occurrence degree is three. Set \(L=n-1\). Start with its fully active split lift. Each \(e\in\mathbb F_2^L\) specifies a full word \(w(e)\) of the same printed split source.

Beginning at guard one, toggle the guard after original variable check \(i\) if \(e_i=1\), \(1\le i\le L\). Each of these \(n\) checks has original value zero. Set its private companion equal to its guard value, so the check holds. All subsequent clause-check guards stay one. Across a guard-wire packet between copies \(a,b\), use the projected **right** value \(b\) for both of the local endpoints, and keep the singleton helper zero. Its port truth values are \(b,1-b,0\), so it is an actual ternary choice even on a transition. The only charged alias is the left endpoint when the copies differ. All other packets retain their corresponding legal settings. The first guard remains one. In particular
\[
                  J(w(e))=J_{\rm w}(w(e))=|e|+(|e|\bmod 2).
 \tag{2}
\]
The last summand is the seam back to the always active clause guards. Every named split bit is affine in \(e\). A changed master value is a prefix parity, a changed companion takes that same parity, and the only changed local endpoint takes the succeeding prefix parity. This constructs the actual complete split word on both sides of every mismatch. The independent edge matcher in the checker recovers a true perfect matching for each tested word.

Let \(I=\{x\in\mathbb F_2^L: |x|\le\lfloor k/2\rfloor\}\). For \(x,y\in I\), (2) at \(e=x\oplus y\) is at most \(k\). Indeed \(|e|\le2\lfloor k/2\rfloor\) and rounding that weight upwards to an even integer preserves the bound. The exact binding predicate on \(w(x\oplus y)\) is therefore the identity matrix on \(I\).

Suppose \(g\) is the reported ternary sum of \(d\) arbitrary affine rows. For any specified residue \(v\), its indicator over \(\mathbb F_3\) is \(1-(g-v)^2\). Each binary affine input is affine in one Walsh character over this field. Squaring produces at most \(1+d+\binom d2\) characters, since each character squares to one. Upon substitution of \(w(x\oplus y)\) every such character separates as a product of a function of \(x\) and a function of \(y\). The identity on \(I\) has rank \(|I|\) over \(\mathbb F_3\), giving
\[
            1+d+\binom d2\ \ge\
            \sum_{j=0}^{\min(\lfloor k/2\rfloor,L)}\binom Lj .
 \tag{3}
\]
This bound applies pointwise to a binding test even on this easy, satisfiable, fully indexed family. Its conclusion concerns exact detection on a common word. The overlapping negative triples themselves have an immediate SAT decision and witness. [Earlier sparse-indicator argument on actual alternating cycles](alternating-cycle-distance-to-a-dense-gibbs-residue.md#a-polynomial-algorithm-on-a-disjoint-family-of-cycles)

For fixed \(k\ge2\), (1) with the power checks and (3) give the claimed sharp exponent. Uniformly over growing caps, write \(h=\min(\lfloor k/2\rfloor,N)\). The worst-case \(\log_2(1+d)\) has order \(1+h\log_2(1+N/h)\), with the second term zero at \(h=0\). For the upper bound use the greedy and identity alternatives and \(\sum_{i\le j}\binom Wi\le(eW/j)^j\) for \(1\le j\le W/2\). For the lower bound use \(\binom Lj\ge(L/j)^j\) for \(j\le L/2\), and at least half the binary cube once \(j\ge\lfloor L/2\rfloor\), with an immaterial constant adjustment at the middle for odd \(L\). Here \(L=\Theta(N)\). Thus along any sequence of diverging caps the raw pointwise width on this family grows faster than any fixed power of the old size.

## Reading the existing threshold

Order the already required alias comparisons with all \(W\) wire aliases first. In the original threshold circuit read the first threshold at the end of that prefix. Its value \(z=[J_{\rm w}>0]\) is determined on every legal extension. Measure the two bits \(z\) and \(1\oplus h_*\) with coefficient one. The two bits take values in \(\{0,1\}\) and their sum is at most two. At \(k=0\) only the guard row is needed. The reorder changes neither the projected budget words nor their unique completion count. This is precisely where allowing the nonlinear name changes the row bound.

A second writer implements the same cap and flag with \(O(R)\) proper ternary clauses and names beyond the split source, including when \(k\) is extensive. An XOR gate computes each named discrepancy. An OR over the wire discrepancy bits produces \(z\). For the total count use binary columns of equal weights. Replace three bits in a column by their XOR in that column and their majority in the next one. Each full adder reduces the number of live bits by one, so there are at most \(R\) such replacements. Add the at most two remaining bits per column with one carry along the \(O(\log R)\) columns. Compare to the public cap from least to most significant bit. On a zero cap bit the updated excess flag is the OR of the sum bit and the old excess flag. On a one cap bit it is their AND. Pin the final excess flag to zero. All gates are deterministic and have proper ternary definitions with the three fixed padding names. The formula therefore gives one auxiliary completion per admitted split word. The implementation uses at most \(22R+11W+29(\lfloor\log_2 R\rfloor+2)+8\) additional clauses. [Reusable gate definitions](../experiments/pinned_gate_sign_cnf.py)

Two rows are necessary in the worst case at every \(k\ge1\), even with arbitrary extra named binary functions of the entire disagreement vector. On the one negative triple take the inactive fallback and the active lift of the zero assignment. A chosen original variable wire has consecutive projected values \(0,0\) on both words. In its packet \(E(0,1,0)\), move the selected literal from the right endpoint to the singleton helper. The same two split bits change on both words and cause the same one named wire disagreement. All four resulting words satisfy the budget. Their XOR is zero, including every new coordinate depending only on the disagreement vector. Exactly the clean active word passes the binding predicate. A single affine bit, and hence the event of any specified residue of a one-row ternary sum, cannot be true at exactly one corner of this affine square. At budget zero the two clean words require at least one measurement. If the two readings of the prefix test are instead minimized on separate words, the fallback gives a zero flag and a one-disagreement guard island gives zero on the complemented guard, even on the old flat NO inputs.

When the common trit only needs to certify the original strict verifier, spaced observations of the clause and variable wires suffice through logarithmic budgets. A connected degree-16 chain gives a matching exponential-in-budget lower bound for that weaker guarantee. The code differences explicitly fail the original clauses. [Passing-word test](one-ternary-check-for-original-passage-with-harmless-wire-errors.md)

## Reproducible comparisons

The checker exhausts 53,247 budget-legal sparse patterns and 106,494 ternary outcomes. On nine original variables it checks every one of 256 affine words against the complete matching and 972,800 literal split clauses in aggregate. The restricted identity matrices contain 11,551 entries. It separately computes 27,648 Fourier entries from arbitrary affine rows on the same words. All four corners of the one-row obstruction persist after both kinds of counters.

On a 54-alias source the compact writer used 1,542 additional clauses at full budget, against 12,104 in the prefix writer. The three measurement implementations were exercised on original optima zero through three. The matched-size 24-row YES and NO at budget two give different true numerical categories. The controls read all seven source, cap and interface marker bits from the complete signed physical rows on each printer. Across 120 complete records they checked 3,261,183 literal clauses and the registered numerical intervals at 2,578,216,704 and 3,392,390,400 microscopic clauses. The finite endpoint family places the verified broad and narrow truth values in the two native category slots. The all-input implication uses the complete gap writer.

Run the two Python checkers from the repository root.

    python3.13 -B experiments/check_binding_alias_errors_with_one_physical_trit.py
    python3.13 -B experiments/check_rounding_partly_active_guarded_matchings.py
