# Forcing source parities by positive clause balancing

At a signed five-row junction, the printed ordinary source clauses themselves can force a system of affine equations before any parity packet is visible. The certificate below is deterministic and polynomial-time. It finds the largest support of nonnegative clause weights that cancel all six lower Walsh terms on the current affine fiber. Each positive weight forces that clause to have an odd number of true literals in every perfect assignment. Repeating the operation can expose further forced parities. A connected pair with 2,048 clauses, each on a distinct scope, has exact minima 0 and 192 on identical scopes. This construction measures a different operation from optimizing the residual on an already supplied fiber. [Residual source-gap algorithms](affine-residuals-for-the-original-five-row-source-promise.md)

## Constructing the fiber

Let a proper ordinary clause have three distinct named variables and truth bits \(l_1,l_2,l_3\), including its displayed negations. Write \(e_i=(-1)^{l_i}\), let \(f_C\) be its failure indicator and let \(E_C\) indicate even truth parity. The literal identity is
\[
  8 f_C = (1+e_1)(1+e_2)(1+e_3)
        = 2E_C + L_C,
  \qquad
  L_C = e_1+e_2+e_3+e_1e_2+e_1e_3+e_2e_3.
\]
On the full cube, each summand of \(L_C\) is a signed unary or pair character. On an affine fiber write \(x=o+By\) over \(\mathbb F_2\), with independent free coordinates \(y\). Substitute in all six character terms and collect their signed coefficients, including the constant character when it occurs. Let the resulting column be \(A_C\). There are at most six entries before collection. The orthogonality of distinct characters makes \(Aw=0\) equivalent to exact cancellation at every point of the fiber.

Starting with the entire cube (or any already justified affine restriction), solve the rational linear program
\[
 \max \sum_C z_C,\qquad Aw=0,\qquad w_C\ge z_C,\qquad 0\le z_C\le1.
\]
Let \(I\) be the union of supports of all nonnegative kernel vectors. A finite sum of feasible vectors realizes their union, since nonnegative coordinates cannot cancel. Scale the sum until every positive coordinate is at least one. This achieves objective \(|I|\); no vector can exceed it. At any optimum the positive coordinates of \(w\) are exactly \(I\). All coefficients are small signed integers, and standard polynomial-time rational LP yields a polynomial-bit solution. The checker uses equal-weight and one-sign certificates before invoking exact rational simplex on its small remaining test system.

At a perfect assignment inside the fiber, \(0=8\sum w_Cf_C=2\sum w_CE_C\). Each positive row therefore requires \(l_1\oplus l_2\oplus l_3=1\). Add all these equations by binary elimination, drop those clauses (odd truth parity satisfies them identically), and repeat on the remaining rows. Every previously perfect word survives. Inconsistency certifies that there is no perfect word; on a promised input this decides NO. If the final fiber is nonempty, a witness satisfying its residual is a witness for the full source. Each productive round removes a clause, so there are at most \(s\) productive rounds on \(s\) clauses. This computes maximal support for the specified cancellation operation at each stage; it makes no completeness claim for all logical consequences.

On a nonempty terminal fiber the false corner of a residual clause is the simultaneous system \(l_1=l_2=l_3=0\). Its uniform probability is zero when these three equations are inconsistent. Otherwise it is \(2^{-r_C}\), with \(r_C\) the rank of the three restricted linear forms. Sum these exact probabilities. Pin free bits successively to the choice with smaller conditional total, recomputing the ranks and consistency. This returns an actual word whose number of failed original clauses is no more than the initial mean. A verified word below \(3s/32\) decides YES on the original source promise. Without a witness or an inconsistency certificate, the outcome can be unresolved.

## Distinct scopes that force an entire affine system

Start with a ternary XOR system on distinct unordered triples of distinct variable names. Give each name \(a\) two Boolean variables \(a_0,a_1\). For the equation \(a\oplus b\oplus c=p\), print eight ordinary clauses, indexed by \(i,j,k\in\{0,1\}\), with literal truth bits
\[
   a_i\oplus j\oplus1\oplus p,\qquad b_j\oplus k,\qquad c_k\oplus i .
\]
These are eight different scopes, and scopes remain distinct between gadgets. Within a gadget the sum of the eight lower columns is zero. For the unary terms fix the named rail and sum over the index that toggles its sign. For the \(a_i b_j\) pair that index is \(k\), for the \(b_j c_k\) pair it is \(i\), and for \(c_k a_i\) it is \(j\). Thus unit weights force an odd truth parity in all eight clauses. Equivalently,
\[
    (a_i\oplus i)\oplus(b_j\oplus j)\oplus(c_k\oplus k)=p
\]
on every required index triple. In a single gadget all pairs of rails are complementary, and exactly four of the 64 assignments are perfect.

There is also an exact loss comparison with the underlying XOR problem. For **any** fixed assignment to all rails choose an independent uniform index \(I_a\) once per base variable and decode \(a=a_{I_a}\oplus I_a\). On one check, parity fails precisely for the indices giving an even number of true printed literals. Their count is four times the number of failed printed clauses in its gadget, by the summed Walsh identity. Hence the expected number of failed base checks is one half the number of failed ordinary clauses. Conversely coherent rails \(a_i=a\oplus i\) duplicate the truth of each base check across all eight odd-parity conditions so that the ordinary loss is exactly twice the base loss. Taking optima gives
\[
   \min V_{\rm ordinary}=2\min V_{\rm XOR}.
\]

For two connected sources on identical scopes take one base equation on each \((a_u,b_v,c)\), \(u,v\in\mathbb F_2^4\). All-zero right sides are satisfiable. For the other input use \(p_{uv}=u\cdot v\). The \(16\times16\) sign matrix \(H_{uv}=(-1)^{u\cdot v}\) satisfies \(H^T H=16I\). For sign vectors \(A,B\), the absolute signed correlation sum is \(|A^T H B|\le 64\) by Cauchy–Schwarz, also allowing the global bit \(c\). Thus at least \((256-64)/2=96\) XOR checks fail. Equality is attained with \(a_u=b_u=u_0u_1\oplus u_2u_3\) and \(c=0\): the transform of this sign vector is four times itself, by multiplying the two elementary two-bit sums. These sources each have 66 variables and 2,048 ordinary clauses. Their minima are 0 and \(192=3s/32\). The positive-balance scan of the original clauses forces every triple, and elimination separates the two inputs. The construction grows by using any even dimension \(d\ge4\) in place of four; the normalized maximal signed correlation is then \(2^{-d/2}\) by the same transform. The XOR instance is used to construct and analyze the family. The decoder receives ordinary signed clauses alone.

## Obstruction, readout and checks

On the unrestricted source cube, a named pair occurring only in clause \(C\) yields a character row supported at exactly \(C\), with coefficient \(+1\) or \(-1\). It forces \(w_C=0\). If every clause has even one private variable pair, every weight vanishes. Connected linear ternary hypergraphs give such examples for arbitrary signings. Their initial uniform residual loss is \(s/8>3s/32\). A separate structural argument or witness operation is needed there; this scoped obstruction applies on the initial cube.

For the bare and NAE-decorated five-row native printers, normalize the full partition by \(2^{s+1}L^s\), with \(L=18,36\) respectively. A perfect source word gives normalized \(Z'\ge1\). When every word fails at least \(3s/32\), the literal conditional table bound gives \(Z'<2^{q+3s-256(3s/32)}\le 2^{-18s}\), as \(q\le3s\). An estimate within \(9s\) bits of \(\log_2 Z'\) falls at or above \(-9s\) on YES, strictly below on NO. The affine procedure decides covered sources directly; it does not compute this accurate partition estimator on arbitrary sources. A uniform BQP decision on the complete promise would imply \(\mathrm P=\mathrm{NP}\) under the external premise \(\mathrm P=\mathrm{BQP}\). Both requested implications remain open. [Native tables, normalization and source reduction](sat-loss-at-five-row-private-junctions.md)

The exact checker verifies all 64 single-gadget assignments, 160 restricted false-corner probabilities, a nonuniform positive solution after duplicating a clause, and the losses of explicit words on the 2,048-clause pair. On a 12-clause control the first round forces eight equations and the second discovers the remaining four only after substitution. All 256 words there agree with the resulting affine classifier. A four-clause connected linear source certifies the empty-support outcome. Run the [checker](../experiments/check_positive_clause_balancing.py) with Python 3.10+ and SymPy.

    python3 -B experiments/check_positive_clause_balancing.py
