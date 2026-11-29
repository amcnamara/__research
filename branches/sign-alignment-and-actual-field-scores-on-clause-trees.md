# Sign alignment and the actual projective score on clause trees

On \(N\) Boolean sites choose independent activities uniformly from \(\mathbb P^1(\mathbb F_q)\), represented by \((1,z)\) for \(z\in\mathbb F_q\) or \((0,1)\). Write \(K=q+1\), \(\theta=q/K\), and \(Z=\sum_{x:F(x)}\prod_i u_i(x_i)\). The choice of representative preserves whether \(Z\) vanishes. This note applies to every prime power \(q\). A site is pinned to a Boolean value when the activity of the other value is zero. We compare the event \(Z\ne0\) with its necessary condition \(H\) that no row is fully pinned to its falsifying word. [Projective support bounds](typical-zero-field-scores-after-separating-shared-variables.md)

**Sign alignment maximizes \(\Pr(H)\) on every fixed proper scope system.** Fix all activities except the one at \(v\). If a row missing \(v\) has already failed, the conditional chance is zero regardless of signs at \(v\). Otherwise the rows through \(v\) with every other literal pinned false forbid a set \(S\) of at most two values at \(v\). The conditional chance of \(H\) is exactly \(1-|S|/K\). Making every occurrence of \(v\) positive leaves the set of waiting rows unchanged and reduces \(|S|\) to one if it was two. Iterate over sites. In particular, a monotone estimate for this event on all-positive scopes bounds the score support on **all** signings. Applying the same alignment to the score itself can change the inequality in the opposite direction.

## The smallest simple example

Consider \((x,y,z),(x,y,w)\). Negate zero, one, or both shared literals in the second clause. Let \(r_1,r_2\) count the private activity assignments for which the \(2\times2\) table on \(x,y\), after summing \(z,w\), has rank one or two. Integrating \(x,y\) gives support \((r_1\theta^2+r_2\theta)/K^2\). A nonzero linear form has one projective zero. For a rank-two matrix every first point gives a nonzero linear form in the second.

| Negations | Rank zero | \(r_1\) | \(r_2\) |
|---:|---:|---:|---:|
| Zero | 2 | \(3q-2\) | \(q^2-q+1\) |
| One | 1 | \(3q\) | \(q^2-q\) |
| Two | 1 | \(3q-1\) | \(q^2-q+1\) |

For a private literal use the projective coordinate \(s=\text{satisfying activity}/\text{sum of both activities}\), and \(t\) for the other private literal. This is a bijective change of coordinates. At finite \(s,t\) the normalized matrix has all entries one except a single \(st\) in the first case, two adjacent entries \(s,t\) in the second, or two opposite entries \(s,t\) in the third. Rank one occurs for \(st=1,\ s=t,\ st=1\), respectively. With one coordinate infinite, only its exceptional entry can survive, and in the aligned case it also requires the other coordinate to be nonzero. With both infinite, only the aligned exceptional entry survives. This gives the table. Switching just one sign increases the support by \(q(q-1)/K^4\), and switching both increases it by \(q^2/K^4\), relative to all positive. A single row or three names with distinct proper ternary scopes cannot exhibit this difference.

## Exact ensemble support on any incidence forest

Root each component of the variable–clause incidence forest at a variable. Conditional partition sums sent along an edge form a pair indexed by the parent's bit. Before applying a variable's own activity keep the integer counts of subtree activities for which the pair has support only at zero, only at one, or at both. The all-zero case can be dropped. At a variable the incoming tables multiply coordinatewise, since the child subtrees are independent. The number of choices with a specified coordinate present is the product of the corresponding counts; the number with both present is also a product. Subtract the latter from each coordinate count to obtain its singleton count. Empty child lists give one both-supported table.

At a clause orient each child variable's counts as \(a_i,b_i,c_i\), for the child literal false only, true only, and both. After applying the variable's own activity, write \(U_i\) for the sum of its two entries and \(F_i\) for the entry on its false bit. If both entries had been nonzero then their independent scaling by a *single* uniform projective point gives a uniform projective direction. The change of coordinates to \((U_i,F_i)\) is invertible. The counts with \(U_i\ne0,\ F_i\ne0,\ U_iF_i\ne0\), respectively, are
\[
 u_i=q(a_i+b_i+c_i),\qquad f_i=q(a_i+c_i),\qquad h_i=q a_i+(q-1)c_i.
\]
Among those with both nonzero, the ratio \(F_i/U_i\) has unnormalized measure \(t_i\delta_1+c_i\,\mathbf1_{\mathbb F_q^*}\) with \(t_i=q a_i\). Under products of independent ratios the term with only point masses has weight \(\prod_i t_i\). Every summand with a uniform factor is uniform on the multiplicative group. Hence the count with \(\prod U_i=\prod F_i\ne0\) is
\[
 J=\frac{\prod_i h_i+(q-2)\prod_i t_i}{q-1}.
\]
The two clause outputs on the parent's false and true literal are \(\prod U_i-\prod F_i\) and \(\prod U_i\). Their false-only, true-only, and both-supported counts are therefore \(\prod f_i-\prod h_i,\ J,\ \prod u_i-J\). These formulas include unit clauses. At a root with counts \(a,b,c\), the scalar survives on exactly \(q(a+b+c)\) activities counted with their subtree multiplicity. Multiply over components and divide by \(K^N\). Isolated variables give the expected factor \(\theta\). Thus computing the exact ensemble probability requires only linearly many integer arithmetic operations in the size of the incidence forest. Integer lengths are \(O((N+1)\log K)\). The algorithm uses \(q\) itself and works without constructing the field. [Forest counter](../experiments/projective_score_support_on_clause_forests.py)

## A connected degree-two family with opposite exponential comparisons

One cell has nine sites and four proper rows
\[
 (1,2,3),\quad(1,4,5),\quad(2,6,7),\quad(\pm3,8,9).
\]
Let \(+\) and \(-\) select the indicated signs. Even the direction of the single-cell comparison depends on the field. The flipped-minus-aligned difference in **numbers** of surviving activities is
\[
 -q^3(q-1)(q^3-5q^2+2q-1).
\]
To see this, the two free leaves on each outer row give its central variable the preliminary counts \(a=2q-1,\ b=q-1,\ c=q^2-q+1\) relative to the aligned center. A central sign reversal interchanges \(a,b\). In the central row the surviving count is \(\prod f_i-\prod h_i+\prod u_i-J\). Substitution gives the displayed polynomial. It is positive at \(q=2,3,4\) and negative at every \(q\ge5\).

Now use \(q=2\), join site 6 of each cell to site 4 of the next, and keep all other names distinct. There are \(8m+1\) variables and \(4m\) clauses. The incidence graph remains a tree and every variable has occurrence at most two. At each cut the nonzero boundary message is \((1,0),(0,1)\), or \((1,1)\) in that order. Summing the seven internal names with fixed left and right bits gives a binary \(2\times2\) matrix \(M\). For incoming row \(v\) and left activity \(u\), the outgoing message is \((v_0u_0,v_1u_1)M\). Counting the \(3^8\) activity tuples for each incoming state, including the left port and excluding the right, gives the two integer kernels
\[
 A=\begin{pmatrix}426&198&642\\348&196&492\\471&241&795\end{pmatrix},
 \qquad
 B=\begin{pmatrix}482&206&602\\364&180&444\\555&253&735\end{pmatrix}.
\]
For \(T=A,B\), the support probability is \((2/3)e_3^\top(T/3^8)^m\mathbf1\). The initial vector is the both-supported boundary and exactly two of the three final activities give a nonzero scalar for any live message. At one cell there are 3014 and 3086 surviving assignments, respectively, out of \(3^9\). For all \(m\ge2\), put \(u=A^2\mathbf1=(1711938,1385068,2044027)^\top\) and \(v=B^2\mathbf1=(1754194,1332492,2100019)^\top\). Direct integer multiplication gives \(Au<1353u\) and \(Bv>1358v\) entrywise. Positivity and induction bound the actual support ratio by
\[
 \frac{\Pr_-(Z\ne0)}{\Pr_+(Z\ne0)}
 \ \ge\ \frac{2100019}{2044027}\left(\frac{1358}{1353}\right)^{m-2}.
\]

The pin test reverses this comparison by an exponential factor on the **same** words of scopes. Hold the two port activities fixed, ordered as pinned zero, pinned one, and unrestricted. The matrices counting the seven internal activities with no fully false pinned row are
\[
 H_+=\begin{pmatrix}1632&1824&1824\\1824&2034&2034\\1824&2034&2034\end{pmatrix},
 \qquad
 H_-=\begin{pmatrix}1628&1818&1818\\1818&2025&2025\\1818&2025&2025\end{pmatrix}.
\]
Each entry is obtained by checking the four given rows on \(3^7\) partial assignments. Products sum over the shared port once, so \(\Pr_\pm(H)=\mathbf1^\top H_\pm^m\mathbf1/3^{8m+1}\). Since \(H_+\ge(408/407)H_-\) entrywise, the all-positive pin-avoidance probability exceeds the flipped one by at least \((408/407)^m\). These opposite bounds explain why a pin-based upper estimate can be uniform in the signing even when exact error probabilities require the signed rows. [Boundary kernels](../experiments/sign_alignment_of_projective_field_scores.py) · [Literal and forest checks](../experiments/check_sign_alignment_of_projective_field_scores.py)
