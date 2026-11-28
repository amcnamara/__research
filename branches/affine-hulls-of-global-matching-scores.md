# Recovering the full affine hull of a marked matching score

A common signed Pfaffian can expose all affine equations on its finite-field Walsh support even if that support contains exponentially many words, every small projection is full and some mask replies are exponentially rare. Two access models give different algorithms. Coherent scalar-mask queries suffice under a translation-disagreement promise; a symbolic weighted Pfaffian removes that promise classically. On binary symmetric rank-one terminal determinants, all affine equations on the accepting words are deterministically recoverable within Hamming radius two of one feasible point. A family of coupled nonlinear tests below has a unique live word and permits every low-order terminal pattern in each individual test.

## Coherent access to a three-valued mark

Let \(f:\mathbb F_2^n\to\mathbb F_3\) have Walsh expansion \(f(h)=\sum_x c_x(-1)^{h\cdot x}\) **over the ternary field**. In a uniform superposition over \(h,t\), compute the three-valued label \(Y(h,t)=(-1)^t f(h)\) coherently. Uncompute temporary work and retain the label. Apply Hadamards to \(h,t\) and measure the resulting \(n+1\) bits \(Z\). There is no postselection on a nonzero reply.

The binary linear span of all possible \(Z\) is exactly
\[
                  H=\operatorname{span}_2\{(x,1):c_x\ne0\}.
\]
Indeed a shift \((a,b)\) fixes the label everywhere precisely when \(f(h+a)=(-1)^b f(h)\) for all \(h\). Ternary character independence identifies these shifts with \(H^\perp\). On the quantum state, the translation inner product is the probability that the two labels agree. Consequently
\[
      \Pr[Z\cdot(a,b)=1]
           =\tfrac12\Pr_h[f(h+a)\ne(-1)^b f(h)] .
\]
This includes an identically zero label and shifts with \(b=1\). It proves the span claim in both directions. If every shift outside \(H^\perp\) has disagreement at least \(\delta\), \(O((n+\log(1/\eta))/\delta)\) independent measurements span \(H\) with probability \(1-\eta\), by a union bound over the shifts. The slice \(\{x:(x,1)\in H\}\) is precisely the affine hull of the ternary modes, empty when \(f=0\). Individual probabilities of the modes play no role. The [native determinant-anchor construction](coherent-periods-of-rank-three-private-pencils.md) gives a related global period readout on a genuinely correlated guard system.

## A classical symbolic bypass for signed Pfaffians

Suppose a common signing on the [site-switch graph](reading-one-spin-parity-from-a-matching-norm.md), or another explicitly supplied multiaffine evaluation circuit, computes
\[
                        G(z)=\sum_h f(h)z^h.
\]
For a switch graph give each marked collector edge weight \(z_i\) and evaluate one Pfaffian. The sign words on which \(G((-1)^x)\ne0\) are exactly the ternary modes. For any parity test with normal \(a\) define \(z^{(a)}_i=z_i^{-1}\) if \(a_i=1\), and \(z_i\) otherwise. The expression \(z^aG(z^{(a)})\) is a multiaffine polynomial, since it toggles precisely the selected exponents in each monomial. For nonzero field inputs it costs one evaluation of \(G\) and a product. On the sign cube it equals \((-1)^{a\cdot x}G((-1)^x)\). Thus the polynomial
\[
                 \frac{G(z)+(-1)^b z^aG(z^{(a)})}{2}
\]
retains exactly the supported words on the affine hyperplane \(a\cdot x=b\). This operation takes two symbolic evaluations independently of the weight of \(a\).

Test any such polynomial for zero by random evaluation at nonzero points of an extension field. A nonzero multiaffine polynomial has failure probability at most \(n/(q-1)\) per evaluation in a field of order \(q\). It is zero on the entire sign cube precisely when it is the zero polynomial, by two-point interpolation. A sequence of prefix tests therefore produces a supported sign word whenever the polynomial is nonzero. Choose a large enough polynomial-size field to bound the total error, or repeat the tests. This is the [prefix support procedure](listing-live-walsh-modes-of-a-signed-pfaffian.md) applied to **one parity at a time**, including constraints involving all the sites.

Find a supported \(x_0\) and initially set \(D=0\). For a basis of \(D^\perp\), test whether the original support intersects \(a\cdot x=1+a\cdot x_0\). If it does, extract such a word \(y\), check its nonzero value and add \(y+x_0\) to \(D\). If all the tests are negative, the full support is contained in \(x_0+D\); the collected words prove the reverse inclusion for its affine hull. There are at most \(n\) enlargements and \(O(n^2)\) identity tests including all prefix searches, each using only polynomially many operations. A missed nonzero branch can cause an undersized hull, so the bounded-error statement and final native verification are substantive. There is no bound on total support, polar rank or translation disagreement. If several input-derived scores have a common accepting word in their respective affine hulls, intersect the recovered global affine systems. Logarithmic residual dimension allows enumeration and verification; known tractable residual relations can also be used.

A single alternating cycle illustrates the difference between the access assumptions. Give one of its two perfect matchings product weight one and give the other product weight \(\pm\prod_{i\in A}z_i\) using distinct edges. A suitable skew signing supplies the resulting polynomial \(1\pm z^A\). Its sign support is a whole affine hyperplane. For any other translation of its two-point mask support that is disjoint, the three-valued scalar labels disagree on only \(4/2^n\) inputs. Symbolic testing still recovers the whole hyperplane. This is a paired-port scoring graph; it does not assert a planar single-leg realization of a many-terminal equality signature.

## A deterministic radius-two formula in characteristic two

Consider the [binary symmetric terminal table](which-terminal-tables-survive-symmetric-rank-two-elimination.md) \(p(x)=\det(B_0+\sum_i x_i u_i u_i^\top)\). The rank-increase procedure in that note returns a feasible \(w\) or certifies emptiness. At \(w\) set \(K=U^\top B(w)^{-1}U,\ J=I+K\). Then
\[
                        p(w+1_S)=\det J[S,S].
\]
Form the graph on the terminals with edges \(ij\) for \(i\ne j,\ J_{ij}=1\), and mark vertices with \(J_{ii}=1\). Each connected component with **no** marked vertex gives exactly one affine equation, preserving its total parity from \(w\). Components with a marked vertex give none. These equations together define the exact affine hull.

To prove this, each marked vertex gives a feasible singleton move. A graph edge gives a feasible pair move when the endpoint diagonals are not both one, by the two-by-two determinant. If both are one, the pair vector is already the sum of two feasible singleton moves. Conversely a nonzero principal determinant has at least one contributing tiling by loops and edges: all permutations having a cycle of length greater than two cancel with their reversals in the symmetric determinant over characteristic two. One may pair them by reversing the long cycle containing the least vertex on any long cycle. Therefore the disagreement vector of any feasible word is a sum of the displayed generators. Within a connected component the edge vectors span the even-weight subspace, and one singleton fills the remaining direction. Equivalently one may just test all singletons and pairs at \(w\) and take their span. Radius two determines the hull at this one feasible point. This does not require any move at a different point.

## A global private word invisible to small separate terminal tests

Let \(n\) be even and large. For every \(j\) make one bank on all terminals, with active set \(S_j=[n]\setminus\{j\}\). Its site \(j\) is free. Partition \(S_j\) into sides of sizes \(d=\lfloor(n-1)/2\rfloor\) and \(n-1-d\). On them use the symmetric matrix \(J\) whose off-diagonal rectangular blocks are \(C,C^\top\) and whose other entries there are zero. Use the isolated marked diagonal on the free site. Choose the first row and column of \(C\) all ones so the graph on \(S_j\) is connected. A flipped left/right pair of subsets \(P,Q\) is feasible exactly when \(|P|=|Q|\) and \(C[P,Q]\) is nonsingular. Equivalently \((\text{left}\setminus P)\cup Q\) is a column basis of \([I\mid C]\), as expansion on the untouched identity columns shows. This support is nonaffine: two chosen left vertices without any right vertices pass its affine parity test but fail the determinant.

The remaining entries of \(C\) can be chosen so each bank projects onto **all** words on every set of at most \(\lfloor(n-1)/20\rfloor\) terminal sites. Here is the existence proof. For independent fair interior entries, a fixed nonzero column dependence using a nonfirst column of \(C\) has probability at most \(2^{-(d-1)}\), using all but the fixed first row. If its only nonbasis column is the fixed all-ones column, its weight is \(d+1\). A putative dependence of identity columns alone is impossible. Apply the same bound to the dual representation \([C^\top\mid I]\) with the two side sizes interchanged and the corresponding column ordering. There are at most \(2^{(n-1)H_2(1/20)}\) possible small supports, where binary entropy \(H_2(1/20)<1/2\). A union bound over primal and dual dependencies, then all \(n\) banks, tends exponentially to zero. With no such short dependencies or dual dependencies, any small set of prescribed columns can be partitioned into required and forbidden ones. The required columns are independent. Deleting the forbidden columns preserves the full rank: a rank drop would produce a nonzero row-space word supported on those columns, a dependence of the dual representation. Extend the required columns to a basis after deletion. This realizes every prescribed bit pattern. The arbitrary translations used next preserve these projection properties.

Choose any desired word \(x_*\). In each bank independently choose a feasible disagreement \(v_j\), then translate its basepoint to \(w_j=x_*+v_j\). These are parameters of the instance generator. The decoder is given just the resulting determinant matrices. Every such table is realized by the symmetric rank-one construction from \(K=I+J\); explicitly use
\[
                    B_j(x)=\begin{pmatrix}
                         \operatorname{diag}(x+w_j)&I\\ I&K
                    \end{pmatrix}.
\]
One can apply an independent invertible congruence throughout each displayed pencil. The decoder finds its own feasible point using rank-increase and derives its equations. Bank \(j\) gives exactly the total parity on \(S_j\), equal to \(x_*\)'s parity there. Across the banks the binary coefficient matrix is \(I+\mathbf1\mathbf1^\top\); it squares to \(I\) since \(n\) is even. The full word is recovered and checked against the original nonlinear determinants. No bank needs to supply a small support or a nontrivial low-order terminal projection.

One direct private-equation presentation sets the right side at each singular bank to a vector outside its image found by elimination, and to zero otherwise. This uses an efficiently evaluable guard-dependent right side. Share each occurrence by a separate leaf and impose equality trees with scalar right side one. Each leaf now has rank at most two and tree interiors at most three. The full accepting guard word and private completion are unique. Alternatively one may verify the determinant bits as ordinary Boolean computations and use the existing fixed-right-side rank-three circuit compiler, retaining the named banks for the readout. An input without the bank interface needs a way to recover it. The high-distance projection guarantee is probabilistic for the constructed family; the extraction algorithm does not need to certify those distances.

The checker verifies 25 global paired-port Pfaffian hulls against full enumeration, 40 coherent three-label distributions with all shift escape identities, and all 1,098 symmetric binary matrices through order four. It recovers the 14-bit word \(4358\) from 14 congruence-mixed nonlinear banks by finding a fresh seed in each and using only its singleton/pair tests. It then checks the actual determinants. [Exact controls](../experiments/affine_hulls_of_global_matching_scores.py)
