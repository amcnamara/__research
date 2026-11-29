# When a proper 3-CNF has a typically zero field score

Let \(F\) be a CNF of width at most three on \(N\) named Boolean bits. Give every bit an independently uniform projective activity \(u_i=(1,z)\) or \((0,1)\) over the binary field \(\mathbb F_q\), and write \(K=q+1\). Its score is the full field scalar \(Z_F(u)=\sum_{x:F(x)=1}\prod_i u_i(x_i)\).

* For every signed formula, \(\Pr[Z_F\ne0]\le\exp[-N/(5K^6)]\). Returning zero gives a uniform deterministic scorer correct on two thirds of activities once \(N\ge 5K^6\log 3\). A second algorithm uses the actual clauses and works at any prescribed error \(2^{-b}\) in time \(2^{O(K^5b)}\operatorname{poly}(|F|,q,b)\).
* At maximum occurrence \(\Delta\ge1\), the support probability is at most \(\exp[-N/(9\Delta K^3)]\). In the other direction, on connected proper 3-CNFs of maximum occurrence eight, a uniform two-thirds-correct quantum scorer already puts \(\oplus\mathrm P\) in \(\mathrm{BQP}\) at sufficiently large constant times \(N^{1/3}\). Thus the cube-root exponent separates a uniform zero-score guarantee from parity-counting hardness on that bounded-occurrence class. The exact constant at the transition is open.
* The hardness construction uses ordinary ternary clauses with all named activities sampled. A consecutive not-all-equal path of \(d\) bits and three zero pads has a computable padding scalar with zero probability at most \(16/K+130d/K^3\). The previous no-adjacent-ones path required a square-root field order for this use. [Product-score model and curve decoder](field-size-for-product-queries-to-sat-witnesses.md)

## Fully pinned clauses and bounded-width recursion

Simplify any repeated literals and delete tautological clauses. An empty clause gives score zero. In a signed clause of width at most \(w\), pinning all its bits to their falsifying pattern forces the whole score to vanish. Each required pin is one of the \(K\) projective points. On \(t\) variable-disjoint clauses these events are independent. Thus
\[
 \Pr[Z_F\ne0]\le (1-K^{-w})^t\le e^{-t/K^w}. \tag{1}
\]
Choose a maximal disjoint collection, with union \(H\) of size \(h\le wt\). Every clause meets \(H\). After fixing its bits, all surviving clauses have width at most \(w-1\). All remaining names count even when a clause disappears. If the original score is nonzero at some activities, at least one restricted formula on \(N-h\) names has nonzero score there. A union bound over all \(2^h\) assignments to \(H\) applies to the independent activities outside \(H\).

At width one a feasible formula has a product with one nonzero linear form on each named site. Each vanishes at exactly one projective point, including \(u_i(0)+u_i(1)\) for a free site. This gives support \((1-1/K)^N\le e^{-N/K}\). If \(e^{-N/B}\) bounds support at width \(w-1\), the two bounds at width \(w\) are \(e^{-t/K^w}\) and \(\exp[-N/B+wt(\log 2+1/B)]\). Their minimum is at most \(e^{-N/B_w}\), where
\[
 B_1=K,\qquad B_w=B_{w-1}+wK^w(1+B_{w-1}\log 2). \tag{2}
\]
This follows by equating the two linear exponents in \(t\). With \(K\ge3\) and \(\log 2<7/10\), \(B_2\le(11/5)K^3\) and \(B_3<5K^6\). This proves the general support bound, regardless of occurrence degrees. For bounded occurrence, if \(A\) names appear in the simplified clauses, there are at most \(3\Delta t\) clauses, since each meets \(H\). Thus \(A\le9\Delta t\). Multiply (1) by the independent free-site survival factor \((1-1/K)^{N-A}\) to get the stated bound. The case of a formula with no active clauses follows from its free-site product.

For the adaptive-accuracy scorer, test the size of a greedy matching without consulting any activities. If it is at least \(K^wb\), return zero by (1). Otherwise enumerate the \(2^h\) cover assignments and sum their weighted residual scores, each computed at error budget \(2^{-(b+h)}\). Width one is exact. If all residual scores are correct the recombination is exact. Summing their error probabilities gives the required guarantee, even when different residual formulas see the same activities. A branch with zero coefficient can be omitted. The first enumeration uses fewer than \(3K^3b\) bits and the next fewer than \(2K^2(b+3K^3b)\), proving the running time. The code also uses (2) to return zero immediately at eligible sizes. A deliberate rare error occurs when all disjoint positive clauses happen to receive satisfying pins. Over the binary field one ternary positive clause has score support \(14/27\), so the exact error on \(27b\) disjoint copies in the zero-return branch is \((14/27)^{27b}\). [Scorer and literal controls](../experiments/check_typical_projective_scores_of_three_cnf.py)

## A ternary path with live two-bit boundaries

Forbid both constant words on every three consecutive path bits. In the terminal pair order \(00,01,10,11\), independent activities \((a,b)\) of a new bit give the map
\[
 T(a,b)(A,B,C,D)=(aC,\ b(A+C),\ a(B+D),\ bB). \tag{3}
\]
It follows directly by summing the permitted predecessor words. The initial four entries are products of the first two site weights. The terminal score sums all four entries. When \(ab\ne0\) the map is invertible. At \((1,0)\) a live vector is killed if \(C=B+D=0\). At \((0,1)\) it is killed if \(A+C=B=0\). The two kernel probabilities need a uniform estimate before summing over a long path.

For a binary subspace \(S\subseteq\mathbb F_2^4\) of row vectors, \(p_t(S)\) is the probability that the pair vector at time \(t\) is nonzero and annihilates every row in \(S\), using \(\mathbb F_q\) arithmetic. The four component names have integer masks \(1,2,4,8\) in the displayed order. Let \(A_0,A_1\) be the two transpose maps from \(T(1,0),T(0,1)\). Their images occupy independent two-dimensional binary spaces. On the four basis masks they take the values \((4,0,10,0)\) and \((0,5,0,2)\), respectively. Put
\[
 S_0=A_0S,\quad S_1=A_1S,\quad J=S_0+S_1,\qquad
 P=A_0(S\cap\langle1,4\rangle)+A_1(S\cap\langle2,8\rangle).
\]
Here \(P\) consists of the required earlier normals that involve just one weight coordinate on substitution. The following recurrence gives an upper bound on \(p_t(S)\), with all probabilities on its right at time \(t-1\).
\[
 p_t(S)\le p_{t-1}(J)+K^{-1}
 \left(
 [\dim S_0<2]p_{t-1}(S_0)+[\dim S_1<2]p_{t-1}(S_1)
 +[\dim P<\dim S]p_{t-1}(P)\right). \tag{4}
\]
For each pinned activity, annihilating \(S\) requires its corresponding preimage conditions. If the transpose image has dimension two, those conditions would force the entire new vector to be zero, so this pinned case contributes no live mass. With both activities nonzero, all the equations have the form \(a\alpha_i+b\beta_i=0\). If all coefficients vanish, the previous state annihilates \(J\). Otherwise there is at most one projective solution, and all earlier pure conditions in \(P\) must hold. When \(S\) is generated by its pure rows, generic solutions already require all coefficients to vanish. This is exactly \(\dim P=\dim S\), since the two maps are injective on the corresponding pure coordinate spaces and have disjoint images. These facts prove (4), including arbitrary earlier distributions.

For reproducibility, start any finite backward expansion with bound 1 at all non-full subspaces, use 0 at the full space, and cap the zero-normal space by 1 at every step. Apply (4) to the other spaces with \(z=1/K\). The resulting integer coefficients can be calculated using at most 67 binary subspaces. For either \(S=\langle4,10\rangle\) or \(S=\langle5,2\rangle\), the polynomials on successive depths are
\[
\begin{array}{c|l}
1&1+2z\\
2&1+4z+5z^2\\
3&5z+16z^2+8z^3\\
4&4z+25z^2+36z^3+13z^4\\
5&27z^2+85z^3+76z^4+21z^5 .
\end{array}
\]
For the terminal sum, \(S=\langle15\rangle\) gives \(1+3z\) and \(4z+6z^2\) at depths one and two. A direct way to reproduce each step is to enumerate each row mask of \(S\), span its two images, and also span the images of masks supported on \(5\) or \(10\). Add the predecessor polynomials with the coefficients in (4). The degree-five bound is at most \(65/K^2\) for \(K\ge3\). Therefore each addition after the first seven sites has fresh kill probability at most \(130/K^3\), including both pinned activities. The live terminal-cancellation probability is at most \(6/K\) after two transitions. [Finite recurrence and path contraction](../experiments/typical_projective_scores_of_three_cnf.py)

The nonzero first-seven-site truth tensor survives a projective product evaluation with probability at least \((1-1/K)^7\). A nonzero prefix scalar implies a live pair state, and hence the probability of extinction by that time is at most \(7/K\). For shorter paths apply the same support bound at their own length. Three fixed-zero connector pads cost at most \(3/K\). Combining these estimates gives
\[
 \Pr[D=0]\le16/K+130d/K^3. \tag{5}
\]
Conversely, disjoint consecutive triples each have probability \(2/K^3\) of pinning either forbidden word. Thus path survival is at most \((1-2/K^3)^{\lfloor d/3\rfloor}\). The scale in (5) has the right power. One finite comparison takes \(q=2^{22}\), \(d=128q^2\). Equation (5) gives survival above \(0.996\), while disjoint two-site clauses in the earlier independent-set padding force its survival below \(e^{-63}<2^{-90}\).

## Connected bounded-occurrence reduction

Start from the parity of satisfying assignments of an arbitrary proper 3-CNF. Give each occurrence its own clone. For two or more clones of the same original variable add a cycle of directed implications around them. A binary implication is padded with a fresh variable fixed zero by a private triple of seven proper clauses. All clones then agree and the extension is unique. Retain one name for every unused original variable. Join one clone per original variable into a chain by clauses \((x_i\lor\neg h_i\lor x_{i+1})\) with fresh fixed-zero \(h_i\). These joins hold on every allowed word. A clone occurs at most once in a work row, twice in its clone cycle, and twice in the joins. Each pad occurs at most eight times. The resulting connected proper core has \(n\) names, polynomially many in the old input, and exactly the original witness count.

Append the NAE path with its two proper clauses per triple. One tautological cross-edge \((x_*\lor\neg h\lor y_1)\) joins it to a designated core clone, using the three new fixed-zero pads in (5). The whole formula is connected, has maximum occurrence eight, and its full field score is exactly the product of the core score and the computed \(D\). In particular every clone, gate pad and path bit receives its own activity. With total width \(N=n+d+3\), choose polynomially many new bits with
\[
 q(N)\ge256(n+1),\qquad q(N)^3\ge16384 N. \tag{6}
\]
This is possible, for example, at any uniformly specified polynomially bounded schedule \(q(N)\ge26N^{1/3}\) eventually, by taking a sufficiently large polynomial \(N\) in the core size. Finite starting lengths admit direct computation.

The previously proved quadratic-curve decoder samples each core vector uniformly in the affine chart and each padding activity projectively. Divide an average-case correct score by \(D\) whenever \(D\ne0\). The full scorer errors, zero denominators and conditioning on the core affine chart give per-symbol error at most
\[
 \frac{1}{3(1-n/K)}+\frac{16}{K}+\frac{130N}{K^3}<\frac38
\]
by (6), also when \(n=1\). Distinct parameters give pairwise independent symbols. The same \(64(n+1)\) evaluations and bounded-distance decoding return the core parity with probability greater than \(2/3\). All components and amplifications take polynomial time. Conversely each bit of any prescribed scalar lies in \(\oplus\mathrm P\), giving the equivalence for quantum and, separately, classical randomized scorers on this promised class. [Curve, decoder and reverse inclusion](field-size-for-product-queries-to-sat-witnesses.md)

Small fields give a full scalar that is typically zero on NO and YES alike. A fixed nonempty matching can still require exponentially many product queries to find a nonzero answer in the cube-root regime. The input-side score algorithm and parity reduction address correctness at uniformly supplied activities. General bounded-error quantum computation of parity-P remains open. Subsequent graded packings improved the unrestricted denominator to $224K^3$, the scorer exponent to $O(K^3b)$, and closed the interval between the earlier powers $1/6$ and $1/3$. [Unrestricted support theorem](the-cube-root-field-threshold-at-unrestricted-clause-occurrence.md)

The archive checker exhausts 45,895 one-step live-subspace inequalities on all 67 binary normal spaces in three fields, 19,345 literal ternary path contractions, 1,030 recursive field scores and 270 small truth sets. It checks 55,432 core row/word evaluations, both printer degree and connectivity, and two complete noisy \(\mathbb F_{1024}\) parity reductions with 510 full-score calls. At 24 path bits and \(q=2,4,8,16\), the final conditional one-step kill probabilities times \(K^3\) were \(3.384,4.979,6.649,8.073\). These finite measurements are independent of the uniform estimates in (4) and (5). [Signed finite controls](../experiments/check_typical_projective_scores_of_three_cnf.py)
