# Exponential accuracy gaps for cubics of bounded occurrence

There are absolute constants c>0 and D such that estimating the normalized fourth Walsh moment Z(f) within two-sided multiplicative factor 2^{cN} on the following family is NP-hard. The N-variable binary polynomial f has only squarefree monomials of degrees two and three, each variable appears in at most D monomials, and a given partition into three groups meets each monomial at most once per group. The monomial list has linear length in N. The exponent is linear because the source verification has a constant fraction of failures in the NO case. The use of lower-degree monomials is explicit. [General cubic moment and its counting converse](cubic-fourier-accuracy.md)

## BO-GAP. A bounded-occurrence system of affine and product checks

Use the established PCP theorem in Dinur's constraint-graph formulation. For fixed finite alphabet Σ and absolute constants d, α>0, a deterministic polynomial-time reduction sends SAT to a graph of maximum degree d with a binary relation on each edge. A YES input admits a labeling satisfying every edge. On a NO input every labeling rejects at least an α fraction of the edges. Specifically, the proof of Theorem 1.2 obtains a constant-alphabet two-variable gap, and one final application of Preprocessing Lemma 1.7 gives bounded degree at a constant-factor loss in the gap and a linear increase in size. In the proof of the short PCP, Theorem 8.1, the constraint graph already has a constant gap and size at most s(log s)^{O(1)} for a source SAT description of size s, before optional sampling to reach error one-half. These reductions permit loops and parallel edges. [Irit Dinur, *The PCP Theorem by Gap Amplification*, JACM 54(3), 2007, author publication record](https://www.wisdom.weizmann.ac.il/~dinuri/pubs.html) · [Manuscript, Lemma 1.7 and proofs of Theorems 1.2 and 8.1](https://www.cs.umd.edu/users/gasarch/TOPICS/pcp/dinur.pdf)

Write L=|Σ| and use a Boolean variable w_{va} for every vertex v and symbol a. Impose one affine test 1+Σ_a w_{va}=0 per vertex. For every edge uv and every forbidden ordered pair (a,b) impose w_{ua}w_{vb}=0. Fix an order for the endpoints of each relation, including self-loops. A repeated factor evaluates to its bit. Let V and E denote the vertex and edge counts, F the number of listed forbidden pairs, M=V+F the number of tests, and m=LV the number of proof bits. Isolated vertices can be removed, and the hard inputs have E>0.

On a satisfying labeling, activate precisely the chosen symbols. Conversely, from any Boolean word choose one active symbol at each nonempty vertex and an arbitrary symbol at an empty one. A rejected edge with two nonempty endpoints has its specific forbidden product equal to one. Edges touching an empty endpoint number at most d times the number of empty vertices, and every such vertex violates its affine test. Thus every labeling produced by rounding violates at most max(1,d) times the number of failed tests. Since M≤(2+L²)E and m≤LM, there is a fixed rational δ>0 such that all NO words violate at least δM tests. Each proof bit occurs in one affine test and at most dL product-factor positions; an occurrence at a loop is charged to its endpoint incidence. This construction permits arbitrary nonempty active supports in the rounding argument and requires no gate auxiliaries.

## BO-MOMENT. One local kernel dimension per passed test

Write S(w) for the number of passed tests. For each affine test q(w)=0 form the scalar matrix [q(w)]. For a product test ab=0 use the matrix
$$
 B_{ab}(w)=\begin{pmatrix}1&a\\ b&0\end{pmatrix}.
$$
Each matrix has nullity one when its test passes and zero when it fails. For the second matrix its first column is nonzero and its determinant is ab. A product with a=b still satisfies this calculation. Fix a positive integer k. Form the block diagonal A(w) containing k copies of every local matrix. It is square of dimension B=k(V+2F) and has nullity kS(w). Define n=m+B and the quadratic map
$$
 \pi(w,x)=(w,A(w)x),\quad x\in\mathbb F_2^B.
$$
The cubic is f(u,w,x)=u·π(w,x), with u of length n, so N=2n. A proof bit w enters its own tag and at most k(1+dL) more monomials. Every u or x bit enters at most max(L+1,3) monomials. All terms contain one u and at most one bit from each of the w,x groups. Each local block is printed by listing its entries, so the work and number of monomials after the PCP step are O(kM) at fixed alphabet and d.

Every nonempty fiber over a tagged w is an affine subspace of size 2^{kS(w)}. To obtain the fourth moment, average the phase against a Walsh character and sum over u. The normalized Fourier coefficient at (a,b) becomes 2^{-n} times the signed character sum on the fiber π^{-1}(a). Summing its fourth power over b gives 2^{-3n} times the number of ordered zero-sum quadruples in that fiber. An affine fiber of size s contributes s³ such quadruples. Regrouping by first point in each quadruple yields the exact identity
$$
                  Z(f)=2^{-2n}\mathbb E_w 4^{k S(w)} .
$$
This positive enumerator records the whole satisfaction histogram at a fixed parameter. In particular the rank average of the untagged, separately affine phase u'·A(w)x also has the simpler exact expression 2^{-B} E_w 2^{kS(w)} by summing over u' of length B.

A YES input has Z at least 2^{-2n-m+2kM}. A NO input has Z at most 2^{-2n+2k(1−δ)M}. Choose a fixed k with 2kδ≥L+2. The logarithms of these thresholds differ by at least 2M, and N≤2(L+2k)M. Choosing rational c>0 with 2cN<2M leaves disjoint approximation intervals. For example compare the logarithm returned to the integer exponent −2n−m+2kM−M, which is at distance at least M from either true threshold. The same gap argument applies to the ordinary rank average with a larger fixed k and the adjusted thresholds. Polynomial-time estimation on all of these bounded-occurrence cubics within 2^{cN} therefore implies P=NP. The converse follows from the positive #P fourth-moment predicate and Stockmeyer approximate counting under P=NP. The constants need only be fixed once from the PCP parameters. The number of bits is O(s(log s)^{O(1)}) using the short-PCP construction above. [General counting predicate and converse](cubic-fourier-accuracy.md#fa-accuracy-exact-arithmetic-approximation-and-an-equivalent-target)

## Finite checks

The [checker](../experiments/bounded_occurrence_fourier.py) constructs the actual squarefree monomial list and checks its group partition. For 50 local systems with affine and product checks it enumerates 3,678 realized fibers, including systems with repeated product inputs, zero affine tests and overlapping variable scopes. Fifteen independent full Walsh transforms verify the moment identity. The rounding and variable-occurrence bounds hold on 7,168 Boolean words over 40 small constraint graphs, including all two-symbol relations on one edge, parallel constraints and loops. The PCP gap and its asymptotic cost are theorem dependencies.
