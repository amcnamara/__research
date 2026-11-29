# Finding matching tapes on complete physical energy queries

An affine writer into the numbered physical helper signs admits an exact maximal coupling in polynomial time. It can draw a pair conditional on equality even when independent trials, or even the best marginal-preserving joint trial, would almost never match. Two quadratic functions per proper clause already make finding a single matching pair NP search-hard at rare intersections. A different obstruction holds at **identical** public laws. For cubic writers, producing a joint pair with the correct marginals and inverse-polynomial agreement on every such input would solve isomorphism of binary three-tensors. All-zero tapes coincide on every one of those inputs, including nonisomorphic ones. A polynomial-time rank test gives a variant with exponentially close laws on isomorphic inputs in which **every** matching pair recovers an isomorphism.

The two printers are the actual bare and decorated energy templates. Their full signed clauses, both input writers and the two adjacent SAT restrictions are available to the algorithm. These are computational reductions to finding tapes. The thermal decision and the ordinary SAT word on this signed-cycle family have independent polynomial-time algorithms. The all-SAT writer and pair procedure needed for the project's conditional implication remain open. [Adjacent SAT restrictions and the noisy decoding theorem](sat-restrictions-with-uncalibrated-matching-energy-queries.md)

## Carrying the input into a legal restriction

Use a signed equality cycle on \(k\) bits with edge signs \(s\), followed by a free pad. Its two implications per edge with both pad signs give \(4k\) proper ternary clauses. Encode a binary data string by appending, for each bit, a copy of the first or second original clause as dictated by the bit. Redundancy preserves every restricted satisfiability bit. For a prefix, append the fixed four clauses per old variable used in the parent theorem. Their signs recover the prefix. The remaining actual clauses give the cycle signs and the entire data string. Sizes of the data fields can be supplied publicly or prefix-coded. For each pair of graphs or tensors, both objects are data on the same original input. The even and odd depths use the first and second objects, respectively.

On both numbered printers, the two packet signs encode the left- and right-half parities of \(s\) with two private fair pads \(u,v\). The physical low bit reports equality of the packet signs. The decoder is constant on a prefix whose cycle status is already determined, and otherwise XORs the two pads with that physical bit. Each further tag bit switches the sign of a designated private helper. These switches biject all microscopic assignments, preserving the loss of each corresponding assignment. Specific numbered rows recover both packet signs and all tag bits. Consequently equality of the two packet fields and tags is equivalent to equality of **complete lists**, with the same threshold. The entire signed list is polynomial in \(k\) and the tag length. In the growing constructions one may take \(k\) at least the tag width plus three, supplying enough private helpers. Synchronize \(u,v\) on the two roles. An arbitrary matching pair must still match its tags. [Literal readouts and original physical bit](hiding-one-masked-physical-gibbs-query.md#a-reversible-mask-on-both-original-printers)

## Exact affine transport

Let the two tags be \(a+A x\) and \(b+B y\) for uniform binary tapes of respective lengths \(h,k'\). Write \(U,V\) for the two affine images and \(u_0,v_0\) for their dimensions. If the images intersect in an affine space of dimension \(i\), the maximal agreement probability is
\[
       \gamma=\sum_w\min(\Pr[W_L=w],\Pr[W_R=w])
              =2^{i-\max(u_0,v_0)}.
\]
It is zero for disjoint images. Gaussian elimination constructs an attaining joint map from exactly \(\max(h,k')\) fair bits, and gives the dimension and all tape coordinates.

Solve \(A x+B y=a+b\) for a pair of origins. Project a basis of the homogeneous solution space onto the common public directions, retaining independent images and both of their tape lifts. Extend each side from these \(i\) directions to a basis of its own public image using original tape columns. Finally append a basis of the private kernel. Each side now has a full private coordinate system with its first \(i\) directions producing identical public changes. Use the same independent fair coordinate string on each side, truncating at its own tape length. The first \(i\) public bits synchronize. Equality holds exactly when the next \(\max(u_0,v_0)-i\) common tape bits are all zero, since the two complementary public subspaces intersect trivially modulo the common subspace. Both tape marginals are uniform because both coordinate systems are bases. At equal tape lengths this is an affine bijection between the private tapes. Disjoint images require no comparison to produce uniform marginals.

Setting the indicated bits to zero directly samples this joint procedure **conditioned on equality**. Thus a promised exact decoder can use a conditional pair even at exponential codimension. For noisy decoders, a bound on the error under that conditional law is still required. Composing both public maps with a common injective efficiently computable encoding preserves the entire construction and requires only its forward evaluation.

## Rare quadratic intersections encode SAT and its count

Given an arbitrary proper ternary CNF \(C\) with \(n\) variables and \(m\) clauses, put its signed literal data in the redundant cycle rows. For a clause let \(a,b,c\) be the three affine literal-failure bits of an old trial word \(x\). Use one independent auxiliary tape bit \(y\) and emit two tag bits
\[
                               y+ab,\qquad yc
\]
over \(\mathbb F_2\). The other role emits a zero tag of the same length. A match forces \(y=ab\) and \(abc=0\) in every clause. Conversely a satisfying \(x\) extends to exactly one auxiliary word. A single match gives a satisfying assignment that can be checked against \(C\). Deciding whether any match exists is NP-complete. A polynomial finder that succeeds on every nonempty instance decides SAT, since its claims on a NO input can be directly verified and rejected.

This same construction has maximal agreement \(\#\mathrm{SAT}(C)/2^{n+m}\). Computing the exact agreement recovers the count for proper ternary CNF. For a parsimonious conversion from Boolean circuits if needed, use a private wire for each deterministic gate and encode its truth table, forcing the output. Clauses of width one or two can be padded to triples of distinct variables with all sign patterns on fresh shared pad variables. Their known multiplicity is a power of two and can be divided out. The computational distinctions here are explicit. Ordinary uniform private tapes, with the two packet pads synchronized, already attain maximal agreement because the right tag is fixed. Conditional draws and the value of that success probability carry the hard information. One can also add a common flagged sentinel of any positive dyadic mass \(d\). There is then an immediate matching pair for every \(C\), and the exact agreement is \(d+(1-d)\#\mathrm{SAT}(C)/2^{n+m}\).

## Exact graph marginals with finite fair tapes

For a graph with binary adjacency matrix \(A\) on \(m\) named vertices, draw independent uniform columns \(x_j\in\mathbb F_2^{d}\) with \(d=m+c\), collected as \(X\). Emit the ordinary **ordered binary entries** of
\[
             H(X)=\sum_j x_j\otimes x_j\otimes x_j,\qquad
             J_A(X)=X A X^\top .
\]
The maps have Boolean degree at most three. Renaming the graph vertices permutes entire columns of the private tape. For isomorphic graphs this is a bijection between the two full uniform tape spaces, so the physical query laws are exactly equal, including on singular inputs.

If \(X\) has full column rank, the tensor \(H(X)\) determines the **unordered set of columns**. Its contractions in one index form exactly
\[
                  \{X\operatorname{diag}(b)X^\top:b\in\mathbb F_2^m\},
\]
since \(X^\top\) is surjective. Such a matrix has rank \(|b|\), so its nonzero rank-one members are precisely the distinct \(x_jx_j^\top\). Their diagonals recover \(x_j\). The dimension of this contraction space is \(m\), forcing any other \(m\)-column representation \(H(Y)=H(X)\) to have full rank as well. On receiving two matching tapes, just compare their columns and read off the vertex permutation. Equality of the adjacency tags forces this permutation to be an isomorphism by applying a left inverse of \(X\). This extraction takes polynomial time without enumerating the contraction space.

The probability of a singular \(X\) is
\[
         s=1-\prod_{j=0}^{m-1}(1-2^{j-d})<2^{m-d}.
\]
Every matched tape pair on nonisomorphic inputs must have singular left frame. For isomorphic inputs, any uniform-marginal coupling with agreement \(\gamma>s\) returns a verified isomorphism with probability at least \(\gamma-s\). With a known vertex isomorphism the column transport just described matches with probability one. With the two graphs on the input, Babai's quasipolynomial-time algorithm and vertex individualization also give such a transport in quasipolynomial time. The ordinary graph orbit protocol supplies the classical precedent for equal public laws under a hidden isomorphism. [Goldreich, Micali and Wigderson, JACM 1991](https://www.wisdom.weizmann.ac.il/~oded/annot/node29.html) · [Babai, *Graph Isomorphism in Quasipolynomial Time*](https://arxiv.org/abs/1512.03547)

For a small independent finite-fair control, use 32 tapes on four vertices. Twenty-four ranks give the lexicographically indexed permutations and eight ranks give a common sentinel. Isomorphic graphs have identical public laws. Nonisomorphic graphs have agreement \(1/4\), entirely at the sentinel. This construction also exhibits why merely producing some matching pair can be trivial.

## An isomorphism of three binary vector spaces from one informative draw

Let \(T,S\) be binary tensors of identical dimensions \((n_1,n_2,n_3)\). First assume each mode flattening has full row rank, a condition often called conciseness. Tensor isomorphism asks for three invertible binary linear maps sending \(S\) to \(T\). Draw independent uniform rectangular matrices \(X_j\) with \(n_j\) columns and \(d_j=n_j+c\) rows. Emit the entire tensor of physical helper signs
\[
                      w_T(X)=(X_1\otimes X_2\otimes X_3)T .
\]
This is a uniform polynomial-size cubic circuit on an ordinary fixed-length fair tape. Under a supplied isomorphism \(T=(M_1\otimes M_2\otimes M_3)S\), use the second tape \(Y_j=X_jM_j\). It is exactly uniform, and every public tag agrees on every tape.

Suppose instead that an algorithm reports matching private frames and all \(X_j\) have full rank. The column space of mode \(j\) of \(w_T(X)\) is precisely \(\operatorname{im}X_j\). Indeed the other two full-rank factors preserve the full mode rank of \(T\). The same public tensor given by \(S,Y\) therefore has rank \(n_j\) in mode \(j\) and image contained in \(\operatorname{im}Y_j\), which has dimension at most \(n_j\). Hence the two images coincide. Compute the unique invertible \(M_j\) satisfying \(X_j M_j=Y_j\). Left inverses in the three modes prove \(T=(\bigotimes_j M_j)S\). The recovered changes can be verified by direct contraction. Conciseness can be removed by first comparing the mode ranks, choosing bases for the three mode spaces of each input, and expressing each tensor in those bases. Equal-dimensional isomorphisms of the concise cores extend to the unused complements. A zero tensor is handled directly. Binary three-tensor isomorphism is the underlying established isomorphism problem. [Grochow and Qiao, *On the Complexity of Isomorphism Problems for Tensors, Groups, and Polynomials I*, SICOMP](https://epubs.siam.org/doi/10.1137/21M1441110)

Let \(s=\Pr[\text{some }X_j\text{ singular}]<3\cdot2^{-c}\). On nonisomorphic inputs the total common probability mass of the two physical laws is at most \(s\). On isomorphic inputs those laws coincide. Even for this exact-equality promise, a joint tape sampler with the correct marginals and agreement at least \(\gamma\) extracts a verified isomorphism with probability at least \(\gamma-s\). Choosing \(c\) linear in the explicit input length dominates any inverse-polynomial success loss and keeps the construction polynomial size. With inverse-polynomial \(\gamma\), repetition yields a bounded-error decision algorithm for binary tensor isomorphism in the sampler's computational model. Incorrectly returned transformations can always be rejected on nonisomorphic inputs. The same reduction works if the left tape marginal is within total variation \(\xi\) of uniform and \(\gamma-s-\xi\) is inverse polynomial. A search method that only returns the all-zero tapes passes exact equality on both promises.

There are two stronger pair controls under different writer assumptions.

- **Fixed finite tapes and arbitrarily close marginals.** Add two helper bits giving code \(00\) on full-rank frames and distinct nonzero codes for the two roles on singular frames. The rank check is a polynomial-time circuit. For isomorphic tensors the common mass is exactly \(1-s\), since a basis change preserves ranks and the two singular branches are disjoint. For nonisomorphic inputs the supports are disjoint. Now *any* matching pair certifies a change of bases, regardless of its probability or the method used to find it. The unguarded map is the degree-three control.
- **Exact marginals and expected-time tapes.** Sample frames until they are all full rank, then emit the unguarded tag. For \(c\ge3\) this costs fewer than two trials on average. The public laws of isomorphic inputs are exactly equal, and every possible match gives an isomorphism. The random-bit consumption of this writer is variable. The guarded construction above supplies the strictly bounded fair-tape version.

The unguarded laws also price coherent preparation. For distinct isomorphism classes their total variation distance is at least \(1-s\), so their positive square-root states have inner product at most \(\sqrt{1-(1-s)^2}\). This follows by Cauchy–Schwarz on the sum and difference of the square-root vectors. On equal classes the states coincide. A constant number of SWAP tests after accurate uniform preparation would therefore decide binary tensor isomorphism for any sufficiently large constant \(c\). This uses the complete query states with their private sampling tapes erased. [Aharonov and Ta-Shma, *Adiabatic Quantum State Generation and Statistical Zero Knowledge*](https://arxiv.org/abs/quant-ph/0301023)

## Finite controls

The checker exercised 756 affine systems, 12,159 coupled seeds and direct conditional sampling at agreement \(2^{-96}\). All 52,488 quadratic tapes over the 256 proper three-variable clause sets gave one zero tag per satisfying assignment. It checked all 4,096 ordered four-vertex graph pairs with the permutation/sentinel bank and 32,768 cubic graph tags on three vertices with four output coordinates. The latter gave 3,024 verified graph transports, full rank probability \(315/512\), and largest common mass \(289/1024\) between nonisomorphic graphs.

For tensor tags the checker covered all 174 concise \(2\times2\times2\) tensors. The three orbits supplied 648 recovered changes, 12,288 complete small-tape evaluations, and exact guarded common masses on all orbit pairs. A further 238 changes acted on \(5\times4\times3\) tensors at rectangular slack six. Both printers parsed the actual signed SAT restrictions, including equal-sized satisfiable and unsatisfiable clause payloads used by the quadratic writer. They gave 504 correct restriction decisions, four passing original words, 1,072 decoded graph/tensor fields and 790,160 indexed literal reads including the rank guards. The full lengths were 47,563,840 and 62,584,000 microscopic rows. These indexed tests read each affected literal and its address without expanding every other row.

    python3.13 -B experiments/check_matching_tapes_for_printed_energy_queries.py
    python3.13 -B experiments/check_intersecting_physical_queries_on_sat_restrictions.py
    python3.13 -B experiments/check_masked_gibbs_bits_on_a_common_query_distribution.py
