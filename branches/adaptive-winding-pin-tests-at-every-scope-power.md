# Three adaptive winding sectors at every scope power

Seven proper signed clauses on a path of three scopes give exactly three leaves in an optimal adaptive internal-pin tree. Every fixed internal-pin set that guarantees windability contains both internal bits and has four sectors. This holds for both native five-row printers at \(t=2^{-256}\), and after any common positive integer repetition of the seven clauses. A matched-scope pair of 63-clause inputs realizes the separation on both original promises. [Native path contractions and winding criterion](summing-three-native-junctions-beyond-every-adjacent-pair.md) · [Fixed internal-pin sectors](minimum-cost-windable-path-covers.md)

## Native factors

Order the scopes as \(L(a,b,x),M(x,c,y),R(y,d,e)\). Interpret the ordered three bits as a binary integer with the first bit most significant. At \(R\) forbid corners \(4,5,6\) with one clause each. At \(M\) forbid corner zero, and at \(L\) forbid the bit reversals \(1,3,5\). Thus reflection exchanges the internal sites \(x,y\) and the ends. The source word of all ones satisfies every clause.

Write \(h_j\) for the native private sum at a clause with \(j\) true literals, dropping a common positive normalization if desired. At both original printers the exact integer ratios satisfy
\[
 0<h_0/h_1<2^{-240},\qquad 2<h_2/h_1<3,\qquad 5<h_3/h_1<8.
\]
These bounds are tested by rational cross multiplication of the eight terms in the original private sum. [Literal private-sum formula](../experiments/check_sat_loss_at_five_row_junctions.py)

At common repetition \(p\ge1\) put \(H_j=h_j^p\). The proof works for every real \(p\ge1\), with integer \(p\) supplying the printed construction. For \(R\), index the rows by \(y=0,1\) and columns by \(de=00,01,10,11\). Literal Hamming distances to the three forbidden corners give the two rows
\[
 (U,V,V,W)=(H_1H_2^2,H_1H_2H_3,H_1H_2H_3,H_3H_2^2),
 \qquad
 (u,v,v,w)=(H_0H_1^2,H_0H_1H_2,H_0H_1H_2,H_2H_1^2).
\]
The middle table is \(H_{x+c+y}\), and \(L(a,b,x)=R(x,b,a)\).

## The four complementary products

For fixed \(x\), the near-end factor is a positive binary. The far ternary on \(c,d,e\) is the product of the two-by-two matrix
\(\left(\begin{smallmatrix} m_0&m_1\\m_1&m_2\end{smallmatrix}\right)\)
with the displayed right table, where \(m_j=H_{x+j}\). If both interiors are free and the outer pair \(a,b\) is fixed to \(00\), the same ternary appears up to the common factor \(U\), with
\[
 m_j=H_j+(u/U)H_{j+1},\qquad j=0,1,2 .
\]
Indeed, the two values of \(L(0,0,x)\) are \(U,u\) in precisely that order.

Let \(P_i=G(0,i)G(1,3-i)\) for \(i=0,1,2,3\), where \(i\) indexes the far pair \(de\). Then \(P_1=P_2\), and the determinant of the first and last columns gives
\[
 P_0-P_3=(m_0m_2-m_1^2)(Uw-Wu),\qquad
 P_1=(m_0V+m_1v)(m_1V+m_2v).
\]
The complete criterion for a nonnegative ternary to wind is \(2\max P_i\le\sum P_i\). Here it reduces to \(|P_0-P_3|\le2P_1\). All binary tables wind, and a product on disjoint sets of arguments winds if its factors do. Conversely, fixing the binary coordinates of a windable product would leave the far ternary times a positive scalar, so failure of that ternary suffices.

For \(x=1\), \(m_j=H_{j+1}\). We have \(0<Uw-Wu\le Uw\) since \(Wu/Uw=H_0H_3/(H_1H_2)<1\). Also \(P_1\ge H_1H_2V^2\) and \(Uw/V^2=H_1H_2/H_3^2\). Therefore
\[
 \frac{|P_0-P_3|}{P_1}
 \le \frac{|H_1 H_3-H_2^2|}{H_3^2}\le1 .
\]
The last inequality follows because \(H_1H_3,H_2^2\) are both between zero and \(H_3^2\).

For \(x=0\), use \(m_j=H_j\). For the unpinned interior with \(ab=00\), use the displayed sum with \(u/U=H_0H_1/H_2^2\). In both cases
\[
 H_j\le m_j\le2H_j\quad(0\le j\le2).
\]
For the latter sum, the ratios of its extra term to \(H_j\) are \(H_1^2/H_2^2\), \(H_0/H_2\), and \(H_0H_1H_3/H_2^3\), respectively. Each is at most one by the native ratio bounds and \(p\ge1\). Those bounds also give \(4H_0H_2\le H_1^2/2\) and \(Wu/Uw\le1/2\). Thus
\[
 m_1^2-m_0m_2\ge H_1^2/2,\qquad Uw-Wu\ge Uw/2 .
\]
For the denominator use \(H_1v/(H_0V)=H_1/H_3\le1\) and \(H_2v/(H_1V)=H_0H_2/(H_1H_3)\le1\). Each of its two factors is consequently at most \(4H_0V\) and \(4H_1V\), respectively. It follows that
\[
 \frac{|P_0-P_3|}{P_1}\ge
 \frac{H_1^2 H_2}{64 H_0 H_3^2}
 =\frac1{64}\left(\frac{h_1^2 h_2}{h_0h_3^2}\right)^p
 >2^{235p-6}>2 .
\]
The full unpinned table therefore fails on the proper slice \(ab=00\), and \(x=0\) fails. By reflection, \(y=0\) also fails and \(y=1\) winds. Both pins leave a binary, a unary and a binary on disjoint exterior coordinates. An adaptive tree may stop as soon as \(x=1\), and otherwise branch on \(y\). The two single-pin failures exclude every two-leaf tree and each fixed one-bit pin set.

For \(k\) paths required to pass their respective local tests, each allowed leaf subcube contains at most one word of the set \(\{00,01,10\}^k\) on their internal bits. This gives a \(3^k\) lower bound even if the trees interleave their queries. Testing paths independently attains it. The fixed-pin cost is \(4^k\). The same packing lower bound applies to fractional covers by permitted internal-pin subcubes, because each subcube covers at most one of the displayed words.

## A matched pair of promises

On YES print nine copies of each of the seven base clauses. On NO print each base clause once together with all eight forbidden corners on the same scope for that occurrence. The multiset of scopes is identical, with \(27,9,27\) clauses from left to right. For each NO batch, the extra eight clauses fail exactly once at every word. They multiply the local thermal factor by the same scalar \(h_0h_1^3h_2^3h_3\). Thus the path powers are nine on YES and one on NO, with identical winding behavior and the original positive microscopic weights. At fixed source bits each printer attains exactly the source loss on a best private completion. The two 63-clause instances therefore have native minima zero and seven, and \(7>3\cdot63/32\). Each minimum is attained on 34 source words. The checker parses the signed rows, tests the four actual native path tables and their fixed-pin minima, and verifies the determinant comparisons directly at additional powers. [Exact checks](../experiments/check_all_powers_adaptive_winding.py)

    python3 -B experiments/check_all_powers_adaptive_winding.py
