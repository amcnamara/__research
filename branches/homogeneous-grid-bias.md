# Homogeneous trilinear bias has the approximation complexity of counting SAT

For an explicit binary homogeneous trilinear tensor \(T:X\times Y\times Z\to\mathbb F_2\), let \(B(T)=\mathbb E_{x,y,z}(-1)^{T(x,y,z)}\) and \(N=\dim X+\dim Y+\dim Z\). Approximating \(B(T)\) to relative accuracy is equivalent to approximating #CircuitSAT by deterministic polynomial-time one-query approximation-preserving reductions. This remains true when **each third-group variable occurs in at most two monomials**, and those two monomials have disjoint first- and second-group indices. If each occurs in at most one monomial, the problem is precisely bipartite independent-set counting up to a known positive normalization.

Consequently, for every fixed \(0<\epsilon<1\), deterministic polynomial-time two-sided factor \(2^{N^{1-\epsilon}}\) approximation on this homogeneous family is equivalent to \(\mathrm P=\mathrm{NP}\). In terms of analytic rank \(-\log_2 B(T)\), the corresponding accuracy is additive \(N^{1-\epsilon}\). The transfer uses the positive count of common invariant subspaces as the multiplicative prefactor of an ordinary homogeneous bias. It never divides a small difference of two estimates. [Affine-chart predecessor](cubic-fourier-accuracy.md)

## The homogeneous grid and its multiplicative prefactor

For square binary matrices \(A_1,\ldots,A_g\) on \(V=\mathbb F_2^d\), assume their span contains the identity. Let \(C\) count subspaces of \(V\) preserved by every matrix. Use independent vectors \(x_1,\ldots,x_s\), covectors \(y_1,\ldots,y_s\), and scalar bits \(z_{ijk}\), and form
\[
              T_s=\sum_{i=1}^s\sum_{j=1}^s\sum_{k=1}^g
                         z_{ijk}\,y_j A_k x_i.
\]
Averaging over the third group counts precisely the pairs of tuples annihilating every displayed bilinear expression. For \(U\le V\) write \(i(U)=\dim U\), \(j(U)=\dim\sum_k A_k U\). Since the identity is in the span, \(j(U)\ge i(U)\), with equality exactly when \(U\) is invariant. For \(s\ge d\), grouping the first tuple by its span gives
\[
       2^{sd} B(T_s)=
         \sum_{U\le V}2^{-s(j(U)-i(U))}
          \prod_{t=0}^{i(U)-1}(1-2^{t-s}).
\]
There are \(\prod_{t<i}(2^s-2^t)\) surjections from \(\mathbb F_2^s\) to a fixed \(i\)-space, and each right covector must belong to the annihilator of \(\sum_k A_kU\). Every invariant term has weight between \(1-2^{d-s}\) and one. Every remaining term is at most \(2^{-s}\). There are at most \(2^{d^2}\) subspaces, by their zero-padded reduced echelon matrices. In particular
\[
          C(1-2^{d-s})\le 2^{sd}B(T_s)\le C+2^{d^2-s}.
\]
Taking \(s=d^2+\lceil\log_2(1/\delta)\rceil+1\) gives relative error at most \(\delta\) because \(C\ge1\). Multiplication by \(2^{sd}\) is exact and involves polynomially many bits. The zero tuple and the coordinate axes have already been included in the sum.

## A two-dimensional subspace implements an antiferromagnetic edge

For each vertex of a loopless undirected graph put a one-dimensional binary vector space. Its subspace choice is a bit, zero for the zero space and one for the whole space. For an oriented edge from vertex \(a\) to vertex \(b\), introduce a separate two-dimensional space \(D=\mathbb F_2^2\). Add a map from \(a\) to \(D\) sending one to \((1,0)\), and a map from \(D\) to \(b\) extracting its second coordinate. Their image and kernel are the same line \(L\). For fixed endpoint choices, count the subspaces \(U\le D\) respected by both arrows. The interaction matrix, with source bit indexing rows and target bit indexing columns, is
\[
                             \begin{pmatrix}2&5\\1&2\end{pmatrix}.
\]
For \((0,0)\) one needs \(U\subseteq L\); for \((0,1)\) all five subspaces work; for \((1,0)\) only \(L\) works; for \((1,1)\) one needs \(L\subseteq U\). Put in a fresh such space for the reverse orientation too. Their contributions multiply entrywise after transposition, giving the symmetric edge weight four for agreement and five for disagreement.

Take the direct sum of all vertex and auxiliary spaces. Include the projector onto each local space and each individual arrow as an endomorphism, zero on its other blocks. The projectors sum to the identity. An invariant subspace splits into its local subspaces by the projectors, and the arrows impose exactly the containments just counted. With \(L_e\) copies of each bidirectional edge gadget, the common invariant-subspace count is therefore
\[
             C=4^{\sum_e L_e}\sum_{b\in\{0,1\}^{V(G)}}
                              (5/4)^{\sum_{e\in\delta(b)}L_e}.
\]
Every arrow has just one nonzero matrix entry. Every projector has one or two diagonal entries. Consequently the coefficient of a single third-group variable in the homogeneous tensor is either one coordinate product or a sum of two disjoint coordinate products. With one product per third-group bit throughout, annihilation only forbids pairs \(x_i=y_j=1\). The resulting pair count is exactly the number of independent sets in the bipartite constraint graph with the first and second coordinates as vertices. Conversely any bipartite graph gives this one-product tensor by introducing one third-group bit per edge.

### An acyclic presentation with its complete direct-sum decomposition

Fix a total order on the spin vertices, and orient all edges increasingly. For every copy of an edge from a bit \(b\) to a bit \(c\), use two fresh auxiliary spaces in that same orientation. The new edge matrix is the entrywise square of the displayed directed interaction. Its entries are \(S(b,c)5^{c-b}\), where \(S\) is the symmetric agreement/disagreement matrix above. Let \(\Delta_v\) be indegree minus outdegree in the oriented spin multigraph, counted with the replicated edge multiplicities. The extra factor is \(\prod_v5^{\Delta_v b_v}\).

For \(\Delta_v<0\), add \(-\Delta_v\) private paths of four one-dimensional nodes with all identity arrows pointing along the path to \(v\). Their subspaces are four nondecreasing bits ending at the fixed bit \(b_v\), with one choice if \(b_v=0\) and five if \(b_v=1\). For \(\Delta_v>0\), use \(\Delta_v\) such paths with arrows pointing outward from \(v\), giving \(5^{1-b_v}\) per path. The count on this directed acyclic graph equals \(C\) times the known positive integer \(5^{\sum_v\max(\Delta_v,0)}\). There are no parallel arrows. In the rescaling below one divides out this known factor as well.

The supplied quiver representation even comes with a complete decomposition into indecomposable summands. Give spin \(v\) its own coordinate, its incident compensation paths, the first auxiliary coordinate on each outgoing edge copy, and the second auxiliary coordinate on each incoming edge copy. Each arrow with nonzero action lies in precisely one such collection. Its summand has a one-dimensional space at each vertex of a connected tree and identity along the edges of this tree. Any endomorphism of the summand is a scalar, so the displayed summands are indecomposable. Distinct summands can occupy separate lines of the same auxiliary space. Counting simultaneous subspaces still permits any of the five subspaces there.

### Linear grid size for these quiver presentations

Let \(d_v\le2\) be the local dimensions and \(d=\sum_vd_v\). At each vertex \(v\) take the separate spans \(U_v,V_v\) of its projected first tuple and projected covector tuple. The projector condition is \(V_v\subseteq U_v^\perp\). An arrow \(A:a\to b\) requires \(V_b\) to annihilate \(AU_a\). For fixed compatible spans of dimensions \(r_v,t_v\), the contribution to \(2^{sd}B(T_s)\) is
\[
  2^{-s\sum_v(d_v-r_v-t_v)}
  \prod_v f_s(r_v)f_s(t_v),\qquad
  f_s(r)=\prod_{i=0}^{r-1}(1-2^{i-s}).
\]
The tuple choices in the local spaces are independent after their spans are fixed. A zero exponent is equivalent to \(V_v=U_v^\perp\) everywhere, and these terms are in one-to-one correspondence with the submodules. Each such product is at least \(1-2d\,2^{-s}\), by the union bound and \((2^{r_v}-1)+(2^{t_v}-1)\le 2^{d_v}-1\le2d_v\). The numbers of projector-compatible local span pairs in dimensions one and two are three and twelve, respectively. Their product is at most \(2^{2d}\). Hence
\[
   C(1-2d\,2^{-s})\le 2^{sd}B(T_s)\le C+2^{2d-s}.
\]
Here \(C\) denotes the actual submodule count of the chosen presentation, including its known factor in the acyclic version. In particular \(s=2d+\lceil\log_2(1/\delta)\rceil+1\) already suffices for this reduction.

Already \(L_e=L\) larger than a sufficiently large constant times \(|V(G)|\) makes the maximal cut weight dominate up to a known factor, giving the fixed-accuracy decision hardness. The next reduction keeps the count of all optimal assignments as well.

## A single relative-accuracy transfer in both directions

Use a parsimonious circuit encoding with input bits and one bit per gate, using AND and NOT. Put a nonnegative integer penalty on each gate violation. The AND gate \(z=ab\) has penalty \(ab-2az-2bz+3z\); the NOT gate \(z=1-a\) has penalty \((z+a-1)^2\) on Boolean inputs. Add \(1-z_{\rm out}\) to require acceptance. Each penalty vanishes exactly on the intended relation. The sum \(P\) is a quadratic integer polynomial of polynomial total absolute coefficient weight, and exactly \(S=\#\mathrm{CircuitSAT}\) assignments have \(P=0\).

Use a reference spin, decoding each Boolean variable by its disagreement with that reference. From \(2ab=a+b-(a\oplus b)\), obtain an integer constant \(c_0\) and integer signed edge weights \(c_e\) such that
\[
                            -2P=c_0+\sum_e c_e[b_u\ne b_v].
\]
Linear terms use the reference endpoint, and Boolean squares are first reduced. Let \(D=\sum_e|c_e|\). Add a complement vertex for each spin, and between each complementary pair put an edge of weight \(M=D+|c_0|+1\). Convert a negative edge of weight \(-q\) to a positive edge of weight \(q\) to the complement of one endpoint. Write \(v_0\) for the number of original spins, including the reference, and \(v=2v_0\) for the final number. With all complements respected the cut score is exactly
\[
            K-2P,\qquad K=Mv_0+\sum_{c_e<0}|c_e|-c_0 .
\]
With a violated complement the score is at most \(M(v_0-1)+D<K\). Thus the maximum possible score is at most the known \(K\), and exactly \(2S\) spin assignments achieve it. All weights are integral and their sum is polynomial, so unary replication has polynomial cost.

Given desired relative tolerance \(0<\eta\le1/2\), take \(\delta=\eta/16\) and choose an integer \(L\) with \(2^v(4/5)^L\le\delta\); for example \(L=4(v+\lceil\log_2(1/\delta)\rceil+1)\) works. For each positive integer edge weight \(w_e\), use \(L_e=Lw_e\). Dividing \(C\) by the known positive rational \(4^{\sum L_e}(5/4)^{LK}\) yields a number in \([2S,2S+\delta]\). The homogeneous grid approximates \(C\) to relative error \(\delta\) after the exact power-of-two scaling. Query a relative-\(\delta\) approximation to its bias, then perform those two positive rescalings. On \(S=0\) the result is less than one. On \(S\ge1\) it exceeds one, and half of it lies within relative error \(\eta\) of \(S\). The stated slack follows from the multiplicative factors \((1\pm\delta)^2\) and \(2S\ge2\). All graph dimensions, numbers of monomials and binary lengths of the rational scalings are polynomial in the circuit length and \(\log(1/\eta)\). This is a deterministic approximation-preserving reduction with one estimator call, preserving its success probability. Conversely \(2^{\dim X+\dim Y}B(T)\) is the #P count of pairs \((x,y)\) for which all third-group coefficients vanish. Testing these bilinear equations gives the reverse parsimonious circuit before an exact positive rescaling.

For coarse accuracy take a direct sum of \(t\) disjoint copies of the tensor. Its number of variables is \(tN\) and its bias equals \(B(T)^t\). Taking the \(t\)-th root of a factor \(2^{(tN)^{1-\epsilon}}\) estimate gives factor \(2^{N^{1-\epsilon}/t^\epsilon}\). For fixed \(\epsilon>0\), a polynomial \(t\) makes this any prescribed constant greater than one. For rational comparisons one may raise the known decision threshold to the \(t\)-th power, with polynomial bit length. Fixed-accuracy hardness follows from the preceding reduction. Conversely if \(\mathrm P=\mathrm{NP}\), Stockmeyer's deterministic approximate-counting procedure with a polynomial-hierarchy oracle supplies the required constant-factor approximation to the underlying #P count. A constant factor suffices for the coarser accuracy. [Stockmeyer, SIAM Journal on Computing 1985](https://epubs.siam.org/doi/10.1137/0214060)

The classification applies to explicit tensor input. It gives an equivalent approximation target for P versus NP and leaves open which side holds.

## Finite verification

The checker reconstructs subspaces by echelon bases, compares 108 exact grid counts with tuple enumeration, and verifies a literal signed tensor average. Full subspace enumeration in dimensions four and six gives the directed table \((2,5;1,2)\) and the symmetric table \((4,5;5,4)\). It checks the path compensation on 11,892 spin assignments of oriented weighted graphs through four vertices, and the signed-to-positive cut encoding on 3,728 assignments from eight circuits, including an unsatisfiable one and a repeated gate input. All calculations use integers or exact fractions. [Checker](../experiments/homogeneous_grid_bias.py)
