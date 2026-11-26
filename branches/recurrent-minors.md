# Repeated minors force a finite-state recurrence

## REP-K4. Bounded branch-width without syndrome alignment

Fix the surplus δ of a binary affine-clause core whose nonempty witness set is one affine flat. There is a constant depending only on δ that bounds the branch-width of its binary direction matroid. There is no alignment hypothesis on the syndrome and cycle spaces, and no alternating-rank bound. The proof first excludes a direct sum of sufficiently many copies of the K₄ cycle matroid. Its local step is a finite lemma with an exhaustive binary linear-algebra proof.

We use the syndrome certificate and its minor transfer. For a minor with binary code K there is a binary space H of syndrome words and an affine vector a on H with dim H ≥ dim K−δ. Every nonzero e in H supports a nonzero word of K with dot product one against a(e). Equivalently, the linear equations indexed by the ones of e are inconsistent. These are the results of the previous iteration. [Minor transfer](orbit-geometry.md)

Suppose K is a direct sum of t K₄ cycle spaces. Order the six positions in each block so its words are (w,Fw), with w a three-bit vector and the three rows of F equal to 011, 101, 110. For example take the chords of a spanning star as systematic coordinates and its three tree edges as the remaining coordinates. Each tree edge of a fundamental cycle is incident with the corresponding chord endpoint.

The systematic coordinates v₁,…,v_t of e determine it uniquely. A syndrome with every v_i zero cannot support any nonzero codeword, so it must be zero. Their permissible tuples form a linear subspace L of codimension at most δ in the space of 3t bits. Write its parity check as ∑ Q_i v_i=0 with δ rows, padding by zero if necessary. Extend each of the other three syndrome coordinates per block linearly to the full systematic cube. Likewise extend the three affine functions r_i obtained by taking the dot products of a(e) with the three systematic cycle generators in block i. Then

    e_i = (v_i, ∑ E_ij v_j),       r_i = c_i + ∑ A_ij v_j .

Here the matrices E_ij,A_ij are binary 3-by-3 matrices, and c_i has three bits. A local certificate in block i is some nonzero w supported on v_i, with Fw supported on the last three bits of e_i, and with w·r_i=1. A global certificate exists exactly when at least one block supplies a local one, by direct-sum decomposition and additivity of the pairing.

Colour vertex i by (Q_i,E_ii,A_ii,c_i). Colour pair i<j by (E_ij,E_ji,A_ij,A_ji). There are at most 2^(3δ+21) vertex colours and 2^36 pair colours. The finite Ramsey theorem and pigeonhole principle ensure that, for sufficiently large t depending only on δ, eight vertices in their original order have a common vertex colour and a common pair colour. For instance t=2^(3δ+21) R_(2^36)(8) suffices, where R_c(8) is the c-colour clique Ramsey number. Set v_i=0 off this subsequence and impose ∑v_i=0 on it. This suffices for membership in L. All inactive blocks have zero systematic part, hence cannot supply any nonzero supported word, including when their other coordinates change.

At a selected block put s equal to the sum of the preceding v's, and write v for the current input. The following v's sum to s+v. The common colours now give the same linear three-vector Z(s,v) for the last three syndrome bits at every chosen block, and the same affine three-vector R(s,v) for r_i. The state changes from s to s+v. Call the transition allowed if the local block has no certificate, namely if

    w·R(s,v)=0 whenever supp(w)⊆supp(v) and supp(Fw)⊆supp(Z(s,v)).

All self-loops are allowed. The lemma below gives an allowed nonconstant closed walk from zero using at most eight edges. Fill spare positions with zero-input loops at zero. Its eight inputs give a nonzero e in H with no certificate in any block. This contradicts the defining property. Thus the proposed direct sum is excluded.

## The eight-state lemma

For all linear Z and affine R as above the allowed graph has a nonconstant directed cycle through zero. If it has none, take U to be the nonzero states reachable from zero. Every nonloop transition s→s+v with s in {0}∪U and s+v outside U must be forbidden. This includes every return from U to zero. Conversely such a cut excludes a nonconstant return. If any nonconstant return exists, a shortest one is a cycle of length at most eight.

Here is the complete finite decision procedure for these putative cuts. It uses no solver and checks all 128 subsets of the seven nonzero states.

1. For each forbidden transition form the six-bit argument u=(v,s). A linear coordinate of Z is its binary scalar product with one of 64 row vectors. When v is a unit vector, w=v is the only possible witness. If (Fv)_j=1, keep only candidates for row j with row·u=1. Enumerate the Cartesian product of the three surviving row lists.
2. For each remaining Z and required forbidden transition, enumerate the at most seven nonzero w supported on v with Fw supported on Z(s,v). If there is none, discard Z for this cut.
3. When exactly one w survives, forbidding the transition requires w·R(s,v)=1. This is one affine equation in 21 binary coefficients, seven for each of the three affine rows of R. Ignore transitions with multiple supported choices. Eliminate the resulting equations over F₂. If their sum forces 0=1, this Z is impossible.

Across all cuts, 19,720 cut/map pairs surviving step 1 were discarded in step 2. The remaining 2,424 all forced 0=1 in step 3. Even the discarded multiple-choice requirements were unnecessary. The accompanying short program enumerates the masks, builds the equations, and raises an error on any unresolved system. This exhaustive finite calculation is a load-bearing part of the proof. [Verifier](../experiments/recurrent_k4.py)

## REP-SEARCH. Algorithmic consequence

The cycle matroid of K₄ is self-dual. A disjoint union of t copies is a planar graph and hence a minor of a sufficiently large planar grid. Geelen, Gerards and Whittle's Theorem 1.1 now bounds the branch-width of the represented matroid M* by a constant k(δ). Matroid duality preserves this width. This is the only external width theorem used here. [Published grid theorem](https://www.math.uwaterloo.ca/~jfgeelen/Publications/grid.pdf)

The hidden-tree hitting theorem COUPLED-TREE takes only the number of sites and a width upper bound. Its depth-logarithmic recursion costs (m+2)^O((k+1) log(m+2)). Combining it with FIXED-SURPLUS gives an unconditional deterministic quasipolynomial-time witness algorithm for each fixed δ under the empty-or-one-affine-flat promise. For a union of a fixed s flats use the private-point slice and monomial filters of ISO-UNION, applying this structural theorem with surplus at most δ+s−1. The same corollary covers the existence of an unknown codimension-h slice with nonempty affine satisfying intersection for fixed h. Neither a tree nor the defining affine equations of the witness set are supplied. The grid theorem gives a fixed-δ width bound. This calculation does not extract a practical numerical bound for variable δ. The remaining step to polynomial time by this route is a polynomial hitting construction at fixed hidden branch-width. Arbitrary SAT with unrestricted witnesses and deficiency remains beyond these guarantees. [Tree hitting theorem](coupled.md) · [Elementary numerical evaluator](fixed-surplus.md) · [Slice reduction](isotropic-flat.md)

## REP-TEST. A dichotomy for any fixed repeated code

The Ramsey argument applies to a fixed k-dimensional code in systematic form (w,Fw) of any fixed length n. Replace three by k in the systematic and label dimensions, use n−k coordinates for Z, and use 2^k states and selected blocks. Whether every resulting pair of linear Z and affine R has a nontrivial return to zero is decidable by a finite computation depending only on the code. If all have a return, the number of disjoint copies in any minor is bounded at each fixed δ.

Conversely, if some such local graph has no nonconstant return to zero, construct matched inputs realizing t copies for every t at surplus k. Take v₁,…,v_t with ∑v_i=0, use their prefix sums as states, and define e_i=(v_i,Z(s_i,v_i)). For local right-hand sides put a_i=(R(s_i,v_i),0). Choose a full-rank n-by-(n−k) matrix G generating the component code's orthogonal complement as column space. Use separate x_i of dimension n−k per block. At site j the truth pair is

    (1+(e_i)_j, 1+(G x_i)_j+(a_i)_j).

For any fixed v, the active equations on each x_i are consistent exactly on the allowed transitions. Thus the only feasible v tuple is all zero, for which all x_i are free. Its site direction is exactly the direct sum of t copies of the column representation with dual code (w,Fw). The remaining n−k nonsystematic rows of G are independent by orthogonality to a systematic code. Select the second literal on these rows in every block and the first on the k systematic positions of the first t−1 blocks. These (n−k)t+k(t−1)=nt−k normals are independent, by restriction first to the x variables and then the v variables. Consequently the entire family attains the maximal deficiency k. This proves both directions of the dichotomy, including realizability on actual affine clauses. It asserts a fixed-surplus realization in the negative case, without claiming that k is minimal.
