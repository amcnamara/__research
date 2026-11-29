# Guarded syntactic proofs for piecewise polynomial gate names

On the expanding single-corner gap and both native prints, a polynomial number of affine decision-tree leaves can replace the global degree bound on shared Boolean gate names. On each leaf every name may have a different bounded-degree polynomial representation. The resulting fixed-degree syntactic resolution proofs are still exponentially large. Over \(\mathbb F_2\) the tests may be arbitrary affine parities. At any fixed odd prime the result below uses signed coordinate queries. Leaf depth can be linear, and one gate-defining row can require every guard in a long path. The proof charges the depth in the number of transferred proof nodes. A degree bound on the polynomial equations suffices to keep the width of the initial axioms independent of that depth. [Global-degree predecessor](shared-gate-names-in-native-polynomial-resolution.md) · [EXT-PC-SIZE, Pang v2, October 24, Theorem 1.1 and Remark 1.2](https://arxiv.org/html/2610.00837v2)

## The projected proof

Let \(F\) have \(N\) old Boolean variables and clause width at most \(w\). Assume its ordinary clause-failure and Boolean axioms have no PC refutation of degree \(L\) over a fixed prime field \(\mathbb F_p\). Add any number of acyclic Boolean gate names with all their defining clauses, each of width at most \(w\), and take \(w\ge2\). Suppose a binary decision tree on the old bits has \(K\) leaves and depth \(H\). On each leaf the true value of every new name agrees with an ordinary polynomial in the old names of degree at most \(k\ge1\). These representatives are chosen for the whole leaf and used consistently at every reference to that name. They may take arbitrary field values outside the leaf. Use the identity on original names. All polynomial substitutions in the proof rules are performed in the ordinary polynomial ring.

For the affine queries just described, the following parameters work:

\[
 d=kw,\qquad R=\max(kr,d),\qquad W=p(p-1)d .
\]

If \(L\ge\max(32(p-1)^2R,8W)\), then any \(S\)-node syntactic \(\operatorname{Res}(\mathrm{PC}_r/\mathbb F_p)\) refutation of the augmented CNF satisfies

\[
 \ln\!\big(Cp K(S+1)(H+2)\big)\ \ge\
       {L\over32p^2R}\left({L\over16N}\right)^{(p-1)R}                 \tag{1}
\]

for an absolute constant \(C\). Thus for fixed \(p,r,w,k\), linear \(L\) gives exponential size in \(N\) whenever \(\ln K=o(N)\), using \(H\le K-1\) in a full binary tree. This includes polynomial-size partitions and unrestricted gate counts. For a conclusion superpolynomial in the bit length of the augmented input, that length must also have logarithm smaller in order than the remaining exponent. The dependence on the external preprint is the conversion of the original PC degree bound to a syntactic proof-size bound.

For a fixed leaf, write \(e_j\) for its affine mismatch at the \(j\)th query. It equals zero on the chosen branch and one on the other. Its guard disjunction is \(G=\bigvee_j(e_j-1=0)\). On every proof line substitute the leaf representatives, then add \(G\) as a disjunct. Original input clauses can be weakened. Projecting an algebraic inference commutes with its formal linear combination or multiplication, and its displayed degrees are at most \(kr\). Carry the guard in the side disjunction. Contraction, deletion of a false constant and weakening project as well. Set-valued clauses can need a weakening if a projected principal disjunct coincides with another projected disjunct. The inherited side disjunct remains available in the desired conclusion by that weakening. The same applies to a collision with the guard. A multiset presentation can contract duplicate copies of the path guards in \(O(H+1)\) steps per inference.

It remains to derive a guarded projected initial gate clause or the guarded default Boolean disjunction of a gate. Each has the form \(G\lor A\), with \(A=\bigvee_i(f_i=0)\) and \(\sum_i\deg f_i\le d\). On the leaf, some \(f_i\) vanishes at every word. Write \(P=\prod_i f_i\). Although \(P\) vanishes on the leaf, its Boolean multilinearization can be nonzero on the old cube. Supplying \(A\) itself as a true input axiom would be unsound in that case.

### A low-degree identity for every leaf

Over \(\mathbb F_2\), take a basis from the linear parts of the path constraints and extend it to a full basis of linear forms. Use the corresponding selected mismatches \(e_j\) as the first affine coordinates and complete them to a bijection of the old Boolean cube. On a consistent path the remaining constraints follow from the selected ones, including their constants. At odd primes select the distinct signed coordinate pins and permute or complement coordinates. These operations also give a bijection of the Boolean cube and preserve degree up to multilinearization.

In the new coordinates the multilinear representative of \(P\) has degree at most \(d\). Setting its selected coordinates to zero makes the polynomial identically zero on the free cube. By uniqueness of Boolean multilinear representations, each nonzero monomial contains a selected coordinate. Group monomials by their first selected coordinate and divide each group by that coordinate. Substituting the old affine coordinates back gives polynomials \(U_j\) of degree at most \(d-1\), with the following equality **on the entire old cube**:

\[
                         P(x)=B(x),\qquad B(x)=\sum_j e_j(x)U_j(x).
                                                               \tag{2}
\]

Use the globally true two-equation clauses \((e_j-1=0)\lor(e_j=0)\) as initial polynomial clauses. From each, multiply the second disjunct by \(U_j\), then add these selected disjuncts by the linear-combination rule, retaining their accumulated guards. Weaken to \(G\lor(B=0)\). Zero cofactors may be skipped. If all vanish use the default \(0=0\). The ordinary polynomial \(B\) has degree at most \(d\). An inconsistent path already gives its own guard clause by the same procedure with an affine linear combination of its mismatches equal to one, followed by deletion of the false constant. For odd-prime signed coordinate paths an inconsistent pair of pins on a single bit provides this combination.

Add the following polynomial clause to the projected **input**:

\[
             \bigvee_{v\in\mathbb F_p^\times}(B-v=0)\ \lor\ A .
\]

It holds everywhere. At \(B=0\), identity (2) implies that at least one factor of \(P\) vanishes. This clause has sum of degrees at most \((p-1)d+d=pd\), even for arbitrarily deep leaves. Eliminate the \(p-1\) nonzero-value disjuncts in succession against \(G\lor(B=0)\) by linear combination, obtaining a nonzero constant and deleting it each time. This yields \(G\lor A\) with actual syntactic rules. Every auxiliary input just used is globally true on the old cube, so its multilinearized product is zero in Pang's Remark 1.2. The projected PC base is the original base with copies of zero, and its input parameter is at most \(W\). The theorem does not charge how many globally true input clauses have been supplied.

Each leaf proof finishes with its guard \(G\). Siblings have the same parent guard plus opposite affine equations. Their linear combination produces a nonzero constant, and deleting it derives the parent guard. Repetition through the tree gives the empty clause. For each initial node and each leaf, constructing the sum (2) uses at most \(H\) multiplications and \(H\) additions. Each summand starts with its own single guard, so only the guards already accumulated occur in intermediate sum clauses. Weakening to the full guard and the \(p-1\) disjunct eliminations cost \(O(p(H+1))\) nodes even with individual contractions of repeated guards. The remaining projected nodes and the \(K-1\) sibling joins fit the node count in (1). Applying the external theorem to this one assembled refutation proves (1). [Syntactic rules and weighted input width](https://arxiv.org/html/2610.00837v2)

### When a few guards suffice

Suppose each projected defining or Boolean disjunction is already true whenever at most \(b\) specified tests from its leaf take their designated values. The subset can depend on the leaf and disjunction. Supply the disjunction with just those opposite guards as a true polynomial-clause axiom, then weaken to the whole path. This gives (1) with the smaller parameters \(R=kr,\ W=(p-1)(b+kw)\). This version also works for arbitrary globally Boolean affine-valued queries over the prime field when all leaves meet the stated short-guard condition. Default old Boolean clauses and \(0=0\) remain available.

A bounded-arity circuit over \(\mathbb F_2\) with arbitrarily many affine gates and \(g\) genuinely nonlinear gates of arity at most \(a\ge2\) has such a partition with \(k=1,\ b\le a-1,\ H\le(a-1)g,\ K\le2^{(a-1)g}\). Maintain affine representatives. At a nonlinear gate query the affine representatives of at most \(a-1\) parents. With those argument bits fixed the remaining univariate truth function is affine, so use it as the new representative. The truth-table relation on all its chosen representatives now follows just from those current tests. Earlier correctness is only needed to show that the representatives give the true circuit values on the entire leaf. Dependent queries may be retained, with empty branches joined by the inconsistency argument, and global constants may be evaluated directly. In particular \(g=o(N)\) leaves the exponential size bound at fixed \(a,p=2,r\). The quantitative inequality also tolerates a sufficiently small linear \(g\).

## Three controls for the scope

* A length-\(h\) AND prefix chain on distinct old bits has a name of composed degree \(h\) over every prime. Test the first \(h-1\) bits in order up to the first zero. The new prefix at position \(i\) is represented by \(x_i\) if all preceding tests were one and by zero after a preceding failure. In each defining relation the previous representative is either zero or \(x_{i-1}\), so its truth follows globally or from the single test on \(x_{i-1}\). Every Boolean disjunction holds globally. Thus \(K=h,\ b=k=1\), including intermediate names. The proof bound remains exponential through arbitrary reuse of these names by the proof.
* A deliberately different choice of representatives shows why the long-guard argument is needed. On the all-zero leaf of an \(h\)-coordinate decision list, represent a copy of \(y=x_1+\cdots+x_h\) by zero, with \(y\) computed by actual binary affine gates over \(\mathbb F_2\). Elsewhere use \(y\) itself. A projected copy row then fails precisely when the parity is one. Each proper subset of the all-zero decisions leaves a single-one witness. Formula (2) uses \(h\) linear summands with constant cofactors, and its bridge has bounded degree regardless of \(h\).
* For \(t\) disjoint named pairs \(u_iv_i\) over \(\mathbb F_2\), every affine cell on which all these names are affine has dimension at most \(t\) in the \(2t\) input bits. If the cell projects surjectively onto one pair, an affine right inverse of that projection within the cell would make the two-bit product affine, which its mixed derivative disproves. Summing the projection dimensions gives the bound. A partition therefore needs at least \(2^t\) such cells. Fixing every \(u_i\) attains it. Put these pair names beside a prefix AND on the same \(2t\) bits. Now the largest global degree grows and a purely affine partition costs exponentially many leaves, while \(2t\) leaves with degree **two** suffice for all names at once.

For the native application on a raw negative, substitute the common true section with relative path \(0,u,u\lor v,1\) and a fixed anchor. Use the same original native coordinate polynomials on every leaf. They have degree at most two. Take their original projected clauses as inputs to the assembled proof. Their multilinearized products are zero or the actual raw clause failures, with one survivor per source clause. Hence the ordinary PC premise holds on the raw variable count, and the leaf argument applies to any extension whose names have bounded degree on each part of that section. The two printed modes and both anchor orientations support the mixed prefix/pair example. An application to arbitrary SAT decision would additionally require an efficient simulation of an unrestricted decider with the indicated leaf count, degree and proof size. [Raw and native degree premise](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## Reproduction

    python3 -B experiments/check_guarded_gate_projection_on_affine_cells.py

The checker constructs 720 certificates over three prime fields, including 640 projected products that are nonzero before adding guards. It tests 69,120 guarded multiplication and addition assignments, 53,760 nonzero-value eliminations and all 4,365 proper subguards in the three long-copy controls. It evaluates both actual native printers, 2,176 defining rows on their cells and 640 full extended native words. It exhausts 26,705 affine cosets in the one-, two- and three-pair controls, checking their restricted output vectors and the projection-rank criterion. [Calculator](../experiments/guarded_gate_projection_on_affine_cells.py) · [Exact checker](../experiments/check_guarded_gate_projection_on_affine_cells.py)
