# Isolating a measured word in coupled binary SAT pairs

Working record for family 001, December 13 UTC. [Reader and evaluator](../experiments/one_observation_on_coupled_binary_pairs.py) · [Literal controls](../experiments/check_one_observation_on_coupled_binary_pairs.py) · [Lean box lemma](../lean/OriginLineParity.lean)

## Scope

Take the [signed clause join and recovered polar factors](linear-coupling-between-recovered-quadratic-sat-factors.md). Require a residual with \(n>0\) scalar factors on two bits each. In factor coordinates its equations are
\[
  a_i b_i + L_i(a,b)=c_i,\qquad 1\le i\le n,
\]
for arbitrary binary linear forms \(L_i\). This follows from the nonzero local polar and zero cross polars. Permit **one extra observation** on an arbitrary affine form of these \(2n\) inputs. In the literal API pass an XOR of original boundary names and a target bit. We check that its mask annihilates all stored radical directions, so it reads the reduced affine chart including its origin, independently of subsequent restoration. Failure of this sufficient test is out of scope. Empty or purely affine cores can be handled directly.

The [Schur construction](quadratic-pair-dichotomy.md) gives an unobserved word. It need not meet the extra bit. Our method returns a verified original word with probability at least \(3/4\) on each feasible observation and never returns one on an infeasible observation. It costs polynomial preprocessing in the signed input and \(O(n^4)\) operations on \(O(\log n)\)-bit field elements, with no bound on the cut ranks. It tests existence only. We make no assertion of uniform sampling or exact counting.

## Why a line product works

Move constants to the target and write the system including the observation as \(\sum_i g_i(z_i)=r\), where \(z_i=(a_i,b_i)\) and \(g_i(0)=0\). In the first \(n\) coordinates
\[
        g_i(1)+g_i(2)+g_i(3)=e_i
\]
using packed two-bit states. Fix any root \(w\). At site \(i\) the three possible lines through \(w_i\) have other endpoints \(v\ne w_i\). The corresponding three difference columns \(g_i(v)+g_i(w_i)\) still sum to \(e_i\) in those first rows. By multilinearity the sum of the base determinants over all choices is one in characteristic two. On a choice of nonzero determinant the restriction is affine on \(n\) binary parameters with a unique base solution \(w\), which meets the observation too.

An indicator of a two-point set \(\{a,b\}\) is the binary sum of the two endpoint-difference indicators with pairs \((0,a),(0,b)\), with repeated endpoints interpreted as the zero indicator. Multiply this identity over sites. An odd solution count in the first box implies an odd count in some product of **origin** lines. [OriginLineParity.origin](../lean/OriginLineParity.lean) proves this step for any finite list of roots and any Boolean weights. Its trust-zero check uses propext and Quot.sound. The determinant argument and complexity estimates are mathematical proofs here.

Give line \(\{0,v\}\) at site \(i\) an independent weight \(t_{iv}\), \(1\le v\le3\). For \(v=(v_i)\), let \(D_v\) have columns \(g_i(v_i)\). Form
\[
   P(t)=\sum_v\left(\prod_i t_{iv_i}\right)
                      \sum_{y\in\mathbb F_2^n} [D_v y=r].
\]
Each monomial names a different box. Thus \(P\ne0\) exactly on feasible instances. Each odd box contains a unique solution since the restricted system is affine. The isolation argument permits any additional filtering of roots. Efficient evaluation is the remaining constraint.

## A cubic evaluation for one observation

Set \(b=\mathbf1+r\). For fixed \(D=D_v\), expand \(\prod_p(b_p+\sum_i D_{pi}y_i)\) and sum over all binary \(y\). A surviving monomial contains every coordinate. With \(n+1\) factors there is either one constant or exactly one repeated column. This is the [offset determinant expansion, OD-PAIRS](offset-determinants.md#od-pairs-detecting-a-determinantal-reference-from-the-input-coefficients). Here the formal choices are on the **columns**. Write
\[
 G_i=\sum_v t_{iv}g_i(v),\qquad
 W_{ipq}=\sum_v t_{iv}g_i(v)_p g_i(v)_q.
\]
Then
\[
  P(t)=\det[G\mid b]+
    \sum_i\sum_{p<q} W_{ipq}\det[G_{\widehat i}\mid e_p\mid e_q].
\]
The pair \(p,q\) is unordered and both rows must use the same line at site \(i\). Replacing \(W\) by a product of separate averages would lose this dependence.

One elimination gives \(E\) with the pivot columns of \(EG\) equal to the first unit vectors in order. Multiply all transformed determinants by \(\det(E)^{-1}\). At rank \(n\) the first term reads the last coordinate of \(Eb\). For the term deleting column \(i\) use the two-row minor of \(E\) on rows \(i,n+1\) and columns \(p,q\). At rank \(n-1\) the first term vanishes. Write \(j\) for the unique nonpivot. Use the last two rows of \(E\), multiplied by one for deleting \(j\), or by the coordinate of \(EG_j\) along the deleted pivot otherwise. These factors follow by expanding the surviving columns in the pivot basis. At smaller rank every determinant vanishes. The evaluator sums the needed minor entries over each option's binary support by prefix sums.

Use a binary extension field of size \(q=2^{\lceil\log_2(4n)\rceil}\), found by polynomial search over the \(O(n)\) candidate moduli. A nonzero total-degree-\(n\) polynomial vanishes on a uniform independent evaluation with probability at most \(n/q\). Indeed the leading coefficient of degree \(d\) in one variable has remaining degree at most \(n-d\), so induction and the univariate root bound give this inequality. At a nonzero evaluation replace each triple successively by a unit vector keeping the value nonzero. Such a vector exists by linearity. After at most \(3n\) further evaluations solve the remaining binary linear system. Undo the factor basis, restore eliminated names and private coordinates, and verify all clauses and the observation. One initial trial uses \(3n\log_2 q\) random bits.

Under the external premise **P = BQP**, identity testing for each specialization is deterministic polynomial time since its complement is in RP and hence in BQP. The same unit-vector search using nonidentity instead of a point evaluation returns a deterministic word. Consequently the [finite arithmetic sign](cyclotomic-sign-density.md#gluing-formula-blocks-across-shared-variables) of the augmented SAT instance has its usual \(1/8\) approximation, using 0 on NO and \(3/8\) on YES. An observed XOR can be printed by a functional parity chain. The analytic interpretation retains the parent’s provisional AZ-DIR premise. The unmeasured arithmetic sign does not decide the observed sign. No reduction of general SAT to these supported observations is established.

**Fixed excess.** With \(k\) affine observations the same proof costs \(n^{O(k+1)}\) for fixed \(k\). In each surviving term mark the constant rows and the disjoint row sets of the repeated columns. There are at most \(k\) such columns, and at most \(2k\) marked rows, since the number of constants plus the total column overuse equals \(k\). Enumerate these choices once each. A repeated column uses a single weighted average of the product on its row set. The other sites use an ordinary determinant of the remaining square submatrix of \(G\). A fixed-degree Boolean filter in explicit algebraic normal form works too. Sum over its monomials, each imposing at most its degree many linear bit tests, and perform the same evaluation and specialization on the sum. This extension concerns the combined indicator of the desired outcomes. A growing product of low-degree filters may have high degree.

## Checks and limitation

* Direct enumeration on 140 systems through five pairs tested 10,164 boxes and 280 weighted evaluations, including 128 feasible systems. The randomized decision can miss on one draw. An initial one-draw test missed an eleven-site slice. The archived regression draws three times per signed target and verifies every returned word.
* With odd \(n\) and equations \(a_i b_i=a_{i+1}\) cyclically, observing the XOR of the \(a_i\) selects either the sole all-one solution or the entire \(a=0\) cube. On the latter every product moment of degree below \(n\) on the input bits has even sum. Fixing \(a\) and requiring invertibility on \(b\) misses this side. Both signs were recovered after mixing both bases, through 19 sites with a 12-name measurement on 3,554 triples. The older cut count on the unobserved cycle is \(2^n+1\).
* On a square grid use \(a_i b_i+\sum_{j\sim i}(1+a_j)=1\) and measure parity of \(U=\{i:a_i=0\}\). Each member of \(U\) has odd induced degree, forcing even size. Changing one right side admits the singleton at that vertex. Both targets admit the all-active sector. This family has a cheap direct parity argument. It also forces growing two-way cut rank. In any binary leaf tree a balanced cut has at least a third of all sites on each side. For side length \(s\), either at least \(s/3\) rows are mixed or there are whole rows of each color and every column is mixed. At least \(s/3\) crossing edges therefore survive. Greedily keeping one crossing edge and excluding edges incident to the neighbors of either endpoint removes at most 32 at a time. The induced matching gives an identity submatrix in each direction. The 25-site signed checks used 6,674 triples, width 16 in the returned order, and no cut table.
* A single arbitrary **eliminated** boundary bit already makes the problem NP-complete. For a simple graph with at least two vertices give each vertex two color bits \(x_i,y_i\) and buddies \(b_i,c_i\), with \(x_i b_i=y_i c_i=0\). Compute the invalid vertex flag \(x_i y_i\) and each equality flag \((1+x_i+x_j)(1+y_i+y_j)\) by functional gates. The final bit is the AND of all negated flags. Expose all gate outputs as boundary names. Before imposing this bit, affine elimination substitutes the XOR wires. The remaining gate equations have independent quadratic parts. Each edge has its own cross monomial \(x_i y_j\), each buddy or vertex has a private product after removing those, and each conjunction uses its own pair of output variables. Every not-yet-consumed final gate output occurs only linearly as its defining value. Removing those radical directions from the top down leaves exactly the independent buddy products. More explicitly, the buddy forms force all vertex and buddy components of a common radical vector to vanish. Each remaining AND forces its two input components to vanish, leaving just the gate outputs with no remaining consumer. Hence the unmeasured system has width zero and \(3^{2|V|}\) words. Setting the final bit to one asks for a proper three-coloring, with the all-zero buddies always available. To see the SAT reduction, use a palette triangle, opposite Boolean vertices per variable adjacent to the third color, and split each clause into \(\mathrm{NAE}(a,b,s)\) and \(\mathrm{NAE}(\neg s,c,\mathrm{false})\) with fresh \(s\). Each NAE is a new triangle with one edge from each vertex to its respective Boolean argument. It is colorable exactly for nonconstant arguments. The verified signed inputs gave 96 of 729 words at the high bit for the triangle and 0 of 6,561 for the four-clique. The affine reader rejected both taps as out of scope.
