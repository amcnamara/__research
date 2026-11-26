# Which lists and third occurrences survive surface contraction?

Fix a finite group \(G\). A face accepts a specified subset of the possible products of its cyclically ordered signed edge occurrences, evaluated at a specified starting corner. Each edge occurs twice with opposite signs and may have its own admissible list. Declare a set of edges to cut, containing every edge with a proper list. Erase their darts, retain the order of surviving darts, and find components of faces joined by the remaining edges. Call these the free components. Assume each face has a surviving dart and each free component has orientable genus at least the commutator width \(c(G)\). Both properties are checkable from the presentation.

For this class, the complexity of feasibility depends on \(|G/G'|\), while the complexity of the exact count depends on \(|G|\). The distinction persists on a bipartite graph of free components of maximum degree three.

| Task for a fixed group | Polynomial side | Hard side |
|---|---|---|
| Construct a witness or certify emptiness | \(\lvert G/G'\rvert \le 2\) | NP-complete decision for \(\lvert G/G'\rvert \ge 3\) |
| Count exactly | \(\lvert G\rvert \le 2\) | #P-complete under deterministic polynomial-time Turing reductions for \(\lvert G\rvert \ge 3\) |
| Count modulo a fixed prime \(p>\lvert G\rvert \) | \(\lvert G\rvert \le 2\) | A linear-size transformation preserves the Boolean circuit count modulo \(p\) for \(\lvert G\rvert \ge 3\) |

The lower bounds use Boolean predicates. Every nontrivial perfect group gives an extreme case. All choices of nonempty face supports and nonempty edge lists on the stated class admit a witness, yet for each prime \(p>|G|\) the count can take the residue of an arbitrary circuit's accepting count.

## Feasibility on the graph of free components

Recognition needs no supplied choice among the full-domain edges. If some declared cut succeeds, cutting just the proper lists succeeds. To see this, reinsert one free pair of darts at a time. If the darts are on different free components, they splice two vertex circuits into one. The edge count rises by one, the face count stays fixed, and Euler's formula adds the two old genera. Within one component the pair either splits one vertex circuit or joins two, so the genus stays fixed or rises by one. Reinsertion also preserves the presence of a surviving dart on every face. Thus the canonical choice witnesses membership whenever any admissible cut could.

Write \(A=G/G'\) additively, with projection \(\pi\). Let \(S_f\) be the face support and \(D_e\) the edge list. Empty supports or lists certify emptiness. Place one node per free component \(C\), with demand set \(T_C=\sum_{f\in C}\pi(S_f)\), subtracting the sum of any original signed fixed constants. For a cut edge with its occurrences in different components, make one oriented edge with list \(\pi(D_e)\) and incidence signs inherited from its two darts. Then the original instance has a witness exactly when there are values \(q_e\in\pi(D_e)\) satisfying

\[
              \sum_{e\in\delta C}\epsilon_{Ce}q_e\in T_C
              \quad\text{at each }C.
\]

To prove this, temporarily fix all cut-edge values and insert the corresponding constants in their two face words. In each free component the surface formula at genus \(g\ge c(G)\) gives existence exactly when the chosen face outputs can balance the constants in \(A\). Every cut edge internal to a free component cancels from that component's equation. Conversely, lift each crossing value to any element of its actual list and take any allowed value on each internal cut edge. The surface criterion completes each free component independently. The quotient demand sets require only repeated set addition in the finite group. After a quotient solution is chosen, pin free edges one at a time using the exact unrestricted surface solver with constants, which applies to the residual networks at every genus. [Surface formula, high-genus criterion and pinning procedure](group-surface-fibers.md)

If \(|A|\le 2\), every nonempty list or demand is a singleton or the entire group and Gaussian elimination solves the quotient problem. For arbitrary \(A\), a forest of crossing edges suffices as well. From each rooted subtree, pass the feasible values of its single parent edge and use subset addition to combine child demands. These two algorithms permit arbitrarily many cut edges, including arbitrarily many internal to each component.

There is a further polynomial test on arbitrary crossing graphs. Suppose each computed demand \(T_C\) is a coset of \(H_C\le A\). For an edge \(e=CD\) put \(J_e=H_C\cap H_D\). Its quotient list \(L_e=\pi(D_e)\) may be enlarged to \(L_e+J_e\) without changing feasibility, since each enlarged choice has a representative in \(L_e\) indistinguishable at both ends. If all enlarged lists are cosets, the resulting membership conditions are linear equations with subgroup slack variables over a finite abelian group. Express each slack in subgroup generators and solve the resulting integer congruences by Smith normal form. Thus the individual face supports and even the original crossing lists may be noncosets. All the required coset tests use the computed sets in \(A\).

Conversely take any directed graph with edge lists \(L_e\subseteq A\) and node demand sets \(T_v\subseteq A\). Use one face per node, with the incident cut edges in any order, then append \(h=\max(1,c(G))\) private commutators \([a_1,b_1]\cdots[a_h,b_h]\) to that face. Use lists \(\pi^{-1}(L_e)\) and supports \(\pi^{-1}(T_v)\). After erasure each face is the usual genus-\(h\) polygon. Given a quotient solution, each ordinary edge has \(|G'|\) lifts and every free handle assignment is legal. The exact number upstairs equals the quotient count multiplied by

\[
                     |G'|^{|E|}|G|^{2h|V|}.
\]

## A parsimonious verifier on a subcubic graph

Every finite abelian group \(A\) of order at least three admits the following linear-size circuit compiler. Its edges go from sources to sinks and each edge of type \(u\ne0\) has list \(\{0,u\}\), carrying the bit \(b\) as \(bu\). A source has demand zero and three outgoing types \(u,v,-u-v\), all nonzero. Their only zero-sum subsets are the empty and full subsets, so the three bits agree. A sink joining any two nonzero types \(r,s\) has demand set \(\{0,r+s\}\) when it is used to copy a bit. The unequal assignments give \(r\) or \(s\), neither of which is allowed.

Use one such source per occurrence of a signal and reserve one port for the original occurrence. Join successive sources for that signal by copy sinks, using their other two ports. Send spare ports to unconstrained unary sinks. An unused input can be represented by one source feeding three such sinks. Each signal has exactly one assignment to all its edges for each of its possible bits. It remains to realize the actual gate sinks.

* If \(A\) has an element \(a\) of order at least three, take source types \(a,a,-2a\) and reserve a type-\(a\) port at each occurrence. A sink requiring sum \(a\) on at most three reserved ports enforces exactly one true bit, since the integer number of true inputs is between zero and three. Two ports implement complementation, and one port can require the output true. To impose \(z=x\mathbin{\land}y\), use three fresh bits \(t_{00},t_{01},t_{10}\) and the exact-one constraints

  \[
       t_{00}+t_{01}+x=1,\qquad
       t_{10}+z+\bar x=1,\qquad
       t_{01}+z+\bar y=1.
  \]

  The first two equalities choose exactly one of the four entries of a two-by-two table with bottom-right entry \(z\), in the row indexed by \(x\). The third forces the column indexed by \(y\). Every valid gate input gives one extension.
* Otherwise \(A\) contains independent involutions \(e,f\). Use source types \(e,f,e+f\) and reserve whichever type the occurrence needs. A sink on types \(e,f\) realizes every two-bit predicate by listing its accepted sums. A sink on three occurrences of type \(e\) with zero demand enforces XOR. Compute \(u=x\oplus z,v=y\oplus z\), impose \(z\le x,z\le y\), and forbid \(u=v=1\). These conditions force \(z=x\land y\) with unique auxiliary bits. Binary sinks also implement NOT.

Thus arbitrary AND/NOT circuits with their output pinned have exactly their Boolean witness count in this list-flow problem. The result extends to every finite group \(|G|\ge3\) before handle padding. Such a group contains a cyclic subgroup of order at least three, or has exponent two and is abelian with a Klein four subgroup. Place every listed value in that subgroup and use the source and sink demand sets as product supports. All possible incoming group values in each face then commute.

This also gives a sharp occurrence boundary with no declared edge lists. Append to each wire its two-value list as **one unary face**. Now each variable ranges over all of \(G\), occurs once at its source, once at its sink and once in the unary face. Every product predicate has arity at most three. Removing all these unary occurrences leaves an ordinary unrestricted two-occurrence surface. At two occurrences the fixed-group surface algorithm counts exactly, including same-sign pairings via the nonorientable version and single occurrences via an unconstrained second face. At three occurrences the compiler preserves zero, one and every higher witness count for \(|G|\ge3\). For \(|G|\le2\) the original Boolean-support product language has an affine system at arbitrary occurrence bound. For every fixed group the compiler also has a linear-size bounded-width CNF encoding by the forbidden tuples on each scope, using unique binary codes for group elements. The occurrence count refers to group factors before that CNF expansion. [Two-occurrence algorithm](group-surface-fibers.md)

## Why the count retains what feasibility discards

Start with the parsimonious subgroup construction, with one face per source or sink and all its inter-face wires listed. Append \(h=p-1\) independent free commutators to every face, for a prime \(p>|G|\). Each resulting free component has genus \(h\ge c(G)\). In the group algebra let

\[
       K=|G|^{-2}\sum_{a,b\in G}[aba^{-1}b^{-1}].
\]

On an irreducible complex representation of dimension \(d\), this central element acts as \(d^{-2}I\). The regular representation is faithful, so \(K\) satisfies the rational polynomial \(P(X)=\prod_{d=1}^{\lfloor\sqrt{|G|}\rfloor}(X-d^{-2})\). All denominators in \(K\) and \(P\) are invertible modulo \(p\). The squares \(d^2\le |G|\) are pairwise distinct modulo \(p\), so every root of \(P\) in the prime field is distinct and nonzero. It follows that \(P\) divides \(X^{p-1}-1\) over that field. Therefore \(K^{p-1}=[1]\) in \(\mathbb F_p[G]\). Fermat's theorem gives the same identity for the unnormalized commutator sum to power \(p-1\). [Commutator eigenvalue derivation](group-surface-fibers.md)

Consequently, for **each assignment of listed wires**, the number of handle assignments accepting a face is congruent modulo \(p\) to its original zero-one acceptance. The new handles belong to separate faces. Multiplication over faces and summation over the listed edges give the original circuit count modulo \(p\), in one query with constant overhead for fixed \(G,p\). For exact #P-hardness use sufficiently many distinct primes greater than \(|G|\) that their product exceeds \(2^n\), where \(n\) is the circuit's input count, and reconstruct by the Chinese remainder theorem. The first \(O_G(n+1)\) primes of size \(O_G((n+1)\log(n+2))\) suffice, keeping the total construction polynomial. Membership in #P follows by guessing the uniquely encoded group labels and checking the face products and lists. When \(|G|\le2\), every original list and face condition is affine or empty and the nullity gives the exact count.

For a perfect group there is an explicit relative estimate, even with arbitrary crossing lists. Let \(E_0\) be the number of free edges, \(F\) the number of faces, \(g_C\) the free-component genera, and \(B\) the following quantity computed from cardinalities alone:

\[
  B=|G|^{E_0-F}\prod_f |S_f|\prod_{e\ {\rm cut}}|D_e|,
  \qquad \eta_C=(|G|-1)4^{-g_C}.
\]

The count belongs to \([B\prod_C\max(0,1-\eta_C),\,B\prod_C(1+\eta_C)]\). Indeed, perfection makes every nontrivial irrep have dimension at least two. In the regular character expansion of the coefficient of any element in \(K^g\), the trivial representation supplies \(1/|G|\). The other terms have total absolute value at most \(|G|^{-1}\sum_{\rho\ne1}d_\rho^2\,4^{-g}=(1-|G|^{-1})4^{-g}\). Fix the cut edges. All remaining factors in the positive surface formula have nonnegative coefficients and their joint mass in component \(C\) is \(\prod_{f\in C}|S_f|\). Substitution of the uniform kernel in that formula gives exactly \(|G|^{E_C-F_C}\prod_{f\in C}|S_f|\). The multiplicative interval survives products over components and the sum over cut-edge assignments, giving the stated bounds. [Normalization of the surface count](group-surface-fibers.md)

For \(k\) free components and \(0<\varepsilon\le1\), requiring \((|G|-1)4^{-g_C}\le\varepsilon/(3k)\) gives \(|S-B|\le\varepsilon B\) for the total count \(S\). The modular compiler accepts any positive multiple of \(p-1\) as its handle count, since \(K^{p-1}=[1]\) modulo \(p\). Taking a multiple linear in the circuit size leaves the hard residue intact even when the displayed bound gives exponentially small relative error. A positive baseline of this precision therefore coexists with arbitrary residues on a class where feasibility itself is immediate.

Exact counting hardness can also be confined to a single **fixed genus per free component**, even over the different primes in the reconstruction. For nonabelian \(G\), set \(h_0=\max(1,c(G))\), use \((p-1)h_0\) handles per original face, and split its word into \(p-1\) successive pieces \(w_j\), each with \(h_0\) handles. Introduce partial products \(y_j\) by the faces \(y_{j-1}w_j y_j^{-1}=1\), starting with \(y_0=1\) and testing the final product in the original support. The unique partial products preserve the count. To keep them out of the canonical free graph, choose a nontrivial proper subgroup \(U<G\) and a right-coset transversal \(T\), so every \(y\) factors uniquely as \(ut\). Replace each \(y_j\) by the adjacent pair \(u_jt_j\), with proper lists \(U,T\), and each inverse by the reverse inverse pair. After all proper lists are erased, every new face is a genus-\(h_0\) polygon. The crossing graph has maximum degree five, counting parallel edges. For abelian groups of order at least three the earlier quotient lift already gives fixed genus one and a known count factor.

For comparison, Cai–Szabó's nonnegative fixed-language counting dichotomy obtains bounded-degree hardness with a degree bound depending on the language. The construction above specifies degree three, a distinguished unary third occurrence, and the effect of adding enough free handles to erase the nonabelian part of the feasibility test. The surface commutator identity is classical. The two SAT transfers here use the copy constraints and its modular specialization. [Cai and Szabó, MFCS 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.27) · [Klug, surface homomorphism counts](https://doi.org/10.4153/S0008439524000420)

Direct finite checks confirmed the copy and AND constraints for cyclic orders 3, 4, 5, 7 and 8 and for the Klein four group. Integer convolution reduced modulo \(p\) gave the identity point mass for the unnormalized \((p-1)\)-handle kernel on \(S_3,A_4,A_5\) at primes \(7,13,61\), respectively. For \(A_5\) the unreduced single-commutator support was already all 60 group elements.
