# A uniform minority count and an isolated ground eigenspace on the full native gap

A bounded-occurrence signed ternary NAE gap instance can be reduced to a regular one with a known scalar minority count. Every perfect word is in a public ground eigenspace, separated from the rest of the spectrum by a positive constant on both YES and NO. Finding a low-loss sign word still solves the original gap problem. There are also arbitrarily large connected satisfiable examples where signing every individual column of that projector misses a fixed fraction of the rows. This last statement concerns that specific rounding operation.

## Regularizing the four-face equations

Start with a proper signed NAE formula with \(m\) rows, \(n\) used sites, maximum occurrence \(D\), and signed row matrix \(C\). Form \(B=[C\mid I_m]\). Each of its four-literal rows prints the four signed ternary faces on those literals. In a block with signed values \(z_1,\ldots,z_4\), the number of failed faces is \((\sum z_i)^2/4\), by counting the positive signs. A passing block is balanced two against two, and each site is the minority on exactly one of its faces. Minimizing the failed faces over the private fourth sign gives precisely the original row failure. This four-face compiler and the conditioning of its rectangular matrix are earlier project results. [Four-face compiler](opposite-sheet-words-on-flat-nae-bases.md) · [Projector and flatness](complex-phases-on-the-opposite-sheet-kernel.md) · [Minority equation and tractable kernel charts](signs-in-a-public-minority-kernel.md)

Write \(d_i\) for a site's block degree in \(B\), so \(1\le d_i\le D\), and put \(K=D+3\), \(q\ge K\). A fixed bound in place of the actual \(D\) gives one common \(K\) for a bounded-degree family. Take \(4q\) identical layers, grouped in \(q\) pairs on a left side and \(q\) pairs on a right side. Each pair has layers \(+\) and \(-\). On the two sets of pairs choose a connected simple cubic bipartite graph \(J\). Its remaining edges in the complete bipartite graph split into perfect matchings, by repeated bipartite matching. For each site \(i\), augment \(J\) by the first \(K-d_i-3\) of those matchings to form \(J_i\). For an edge \(ab\) of \(J_i\) print the four faces of the block
\[
            (x_{i,a,+},-x_{i,a,-},x_{i,b,+},-x_{i,b,-}).
\]
For the deterministic reduction take \(q=K\) and shifts \(0,1,2\) between cyclically numbered sides for \(J\); all remaining shifts are the matchings. No growing expander is needed for the reduction.

Every output site belongs to \(K\) blocks and occurs in \(3K\) rows. The \(N=4q(n+m)\) sites support exactly \(KN\) rows. Every perfect word has the same minority count \(K\) at every site. Projecting each layer onto its source costs at most its number of failed internal faces. Conversely repeat an optimal source word, with optimal private values, in every layer; all padding passes. Thus the minimum number of output failures is exactly \(4q\,\mathrm{OPT}_{\rm source}\). If every source word loses fraction \(g\), every output word loses at least \(gm/[K(n+m)]\ge g/(4K)\). Output scopes are distinct if the source scopes are distinct: internal source-only faces inherit their old scope, private faces identify their own internal block, and a padding triple identifies its site and its layer edge. Connected sources give connected outputs. For a complete distinct-scope source one can use the bounded-occurrence native lift at additive error smaller than the starting soundness. Disconnected components can first be joined in a chain by a row on one site in each neighboring component and one fresh free site. These rows can all pass on every old word, add at most two occurrences to any old site and at most double the old row count. [Bounded-occurrence gap](two-plane-projection-choice.md) · [Distinct-scope gap lift](lifting-native-nae-with-small-pair-correlation-error.md)

## What the projector exposes

Let \(H\) be the signed block matrix of the regular construction and \(A\) the signed site comparison matrix of the actual output triples, with zero diagonal. Each pair in a block occurs in two faces, hence
\[
              A+2K I=2H^\top H,\qquad 4V(x)=\|Hx\|^2
\]
for every sign word \(x\). The kernel and its orthogonal projector have polynomial bit complexity by rational elimination.

Let \(U\) be the layer subspace in which the plus-minus layer differences are constant across all left pairs and the opposite constant across all right pairs. Then \(\dim U=2q+1\). The padding at each site has precisely kernel \(U\), because the connected graph \(J\) enforces these differences on all its edges. If \(\lambda_J\) is the first positive eigenvalue of its ordinary combinatorial Laplacian, the padding quadratic form is at least \(2\lambda_J\) times squared norm on \(U^\perp\). In fact the pair-difference map multiplies norms by \(\sqrt2\) on antisymmetric pair coordinates, and changing the signs of the right differences gives the usual edge differences. Extra matching edges only add squares.

The internal block form on all layers is \(I_{4q}\otimes B^\top B\), and \(BB^\top=I_m+CC^\top\succeq I_m\). In layer-first order this proves
\[
 \ker H=U\otimes\ker B,\qquad \dim\ker H=(2q+1)n,\qquad
 \lambda_{\min}^{+}(A+2K I)\ge2\min(1,2\lambda_J).
\]
For fixed \(q=K\) this is a positive constant. Also \(\|H\|^2\le4K\) by its absolute row and column sums. For any sign word \(x\),
\[
        V(x)/(KN)\le \operatorname{dist}(x,\ker H)^2/N .
\]
In particular on NO every sign word has normalized squared distance at least \(g/(4K)\); on YES it can be zero. Equivalently, with \(P\) the real kernel projector, the maximum of \(x^\top P x/N\) over signs is one on YES and bounded below one by the same gap on NO. This is an instance of the positive semidefinite Grothendieck objective with a projector explicitly obtainable from a regular native comparison matrix. Existing approximation guarantees for that objective do not supply the required near-one threshold. [Bandeira, Kennedy and Singer](https://arxiv.org/abs/1308.5207)

## A satisfiable control on which every projector column fails

Use the six-site connected source below, with a minus sign denoting a negated literal. There are fifteen different scopes.
\[
\begin{array}{rrrrr}
 (-3,4,6)&(-1,5,6)&(-1,2,3)&(1,3,-6)&(1,4,-6)\\
 (4,-5,6)&(3,4,-5)&(2,-4,5)&(2,3,-4)&(-1,2,5)\\
 (1,-2,4)&(-1,4,5)&(-2,4,6)&(1,3,-4)&(3,5,-6).
\end{array}
\]
Its two constant words pass all rows. The kernel of \(B\) is the range of \(W=[I_n;-C]\), with projector \(P_B=W(I+C^\top C)^{-1}W^\top\). Calculate the six original-site entries in each of its 21 columns. All are nonzero. Their signs have original losses, in site order followed by the printed row order,
\[
        (1,3,3,3,2,3,\ 1,2,3,3,1,2,3,2,3,3,2,2,2,1,2).
\]
An independent integer determinant calculation gives \(\det(I+C^\top C)=111940\) and minimum absolute numerator ten among the 126 original-site entries at that common denominator. The regular projector is \(P_U\otimes P_B\). The first factor projects onto the pair means and the one additional unit vector of normalized left-right alternating pair differences. Its entries are the pair-mean projector plus \(\pm 1/(4q)\), and none vanish. Consequently signing *any* column, with any choices at zero private coordinates, loses at least one internal face in every layer. Its full native loss fraction is at least \(1/[21K]\), here \(1/273\). Permutations and site sign switches preserve the conclusion. The same source is satisfiable at every layer count. Taking arbitrarily large cubic bipartite Ramanujan graphs for \(J\) keeps \(\lambda_J\ge3-2\sqrt2\) and the spectral separation uniform as well. Only existence of this family is used. [Marcus, Spielman and Srivastava](https://arxiv.org/abs/1304.4132) · [Exact calculation](../experiments/regular_native_minority_kernel.py)

The public value of the shift, a constant spectral separation and exact access to every projector entry are compatible with a complete SAT gap. In another transitive family the signs of a single, nonflat ground-projector column do recover the word. The two controls distinguish finding a useful vector *within* a known subspace from locating that subspace. A proposed way of combining its directions must still yield a word that beats the native NO threshold on the original coupled instances. [Positive column control](minority-counts-on-transitive-native-clauses.md)

## Four projector columns recover the word on the hostile family

The same counterexample separates one-column rounding from a polynomial construction that combines columns. Let \(e_j\) index the basis in *one-based* order in the six-site, fifteen-row fixture. Exact arithmetic gives
\[
           v=P_B(2e_4-e_{20}),\qquad
           v_1,\ldots,v_6>0,\quad v_7,\ldots,v_{21}<0,\qquad
           \min_j|v_j|=1929/111940 .
\]
Thus the signs of \(v\) form a perfect base word, including all private sites. Pick one left layer pair with labels \(a+,a-\) and set \(w\) to \(+1,-1\) within every left pair and \(-1,+1\) within every right pair. The projection of \(e_{a+}-e_{a-}\) onto \(U\) is \(w/(2q)\). By the tensor formula,
\[
   P\big[(e_{a+}-e_{a-})\otimes(2e_4-e_{20})\big]
                           =w\otimes v/(2q).
\]
Its signs pass every internal row because each layer gets a perfect word or its complement. Every padding block is balanced because the pair differences are opposite on its two sides. The minimum absolute entry is inverse polynomial even as the number of layers grows.

This gives a clause-input algorithm on all permutations and sign switches of the family, without its layer labels or a supplied word. Compute the rational projector from \(A+2KI\), enumerate at most \(O(N^4)\) ordered choices of four distinct columns with coefficient magnitudes \(2,2,1,1\), try the sixteen sign choices, and verify each resulting sign word on the original triples. Permutations reorder the seeds, and a changed site sign multiplies its seed coefficient by that sign. This finite search therefore includes the displayed combination on every such instance. It gives a useful test for other inputs with a known shift. Its coverage on unrestricted YES instances remains open. In particular the complete-gap construction proves that a universal polynomial-time guarantee for this search would imply \(P=NP\).

## Testing sparse combinations on the original rows

There is a direct way to run this test before constructing any regular padding. Define \(b_k\) to be the smallest *number of original violations* obtained by taking the signs of the \(n\) original coordinates of a vector in the span of at most \(k\) columns of \(P_B\). Require all those \(n\) coordinates to be nonzero; an empty search has value \(+\infty\). At fixed \(k\) this is a polynomial-time finite test on rational input. For each column subset, the old coordinates are homogeneous linear forms in at most \(k\) coefficients. Enumerate their full-dimensional sign cells incrementally, retaining a proposed sign prefix exactly when its strict inequalities are feasible. Rescale to right-hand side one for a rational linear feasibility test. The fixed-dimensional hyperplane arrangement has polynomially many cells. An identically zero form makes that subset ineligible.

Every regular projected seed on at most \(k\) sites restricts, in each layer, to a linear combination of at most \(k\) columns of \(P_B\). The coefficients are multiplied by the corresponding entries of \(P_U\). Consequently if all its original-site coordinates are nonzero in every layer, its native loss is at least \(4q b_k\) failed rows, even after arbitrary choices of the private signs.

Conversely, take a base seed \(a\) attaining finite \(b_k\). Use \((e_{j+}-e_{j-})\otimes a\) on a left layer pair \(j\). The projected vector has in each layer the same old signs up to the common multiplier \(w_\ell\). Set the private fourth sign in each base block to the negative majority of its three signed original values. This deterministic completion commutes with common sign reversal. Every padding block passes, and the \(2k\)-sparse seed followed by this completion incurs exactly \(4q b_k\) failures. The supplied layer map is used for this transfer; the four-column enumeration in the preceding section needs no such map on its specific control.

Thus a lower bound on \(b_k/m\) tests the proposed sign generator on the surviving source equations without paying for the duplicated sites. A small \(b_k\) supplies an actual word and its loss. On the six-site fixture \(b_1=1\) and \(b_2=0\). A subsequent connected ring construction has \(16b\) original clauses and \(b_k\ge 2(b-k)\) for \(k\le b\). A sublinear seed budget therefore fails any fixed threshold below \(1/8\) for sufficiently many blocks. [Two-port counterexample and exact response](sparse-projector-seeds-on-a-native-ring.md)
