# Finding low-dimensional spectral subspaces that contain a passing word

A diagonal dual of the native signed NAE quadratic can be searched for by a **single convex program** that also controls the dimension needed for rounding. On an $n$-variable, $m$-row source of occurrence at most $D_0$, use the symmetric zero-diagonal matrix $H$ with off-diagonal entries $J_{ij}/2$ from the [source Laplacian](spectral-source-phases-for-exact-regular-sampling.md). Then $x^{\mathsf T}Hx=4V(x)-m$ for every sign word. Let $g$ be the fixed original rejection fraction. No reference sign word, coordinates of a subspace, or clause partition is input to the algorithm.

Fix $a>0$, a dimension budget $k$, and an energy allowance $E\le agm/(100D_0)$. Suppose there exists a diagonal shift $S=H-\operatorname{diag}(y)$ satisfying
$$
    S\succeq0,\qquad \sum_i y_i\ge -m-E,\qquad
    \sum_i (a-\lambda_i(S))_+\le ka .
$$
If the source is satisfiable, one can deterministically return an original word with fewer than $gm$ failures in time $\operatorname{poly}(n)(C\sqrt{D_0/g})^{O(k)}$ for fixed rational $a$. In particular $k=O(\log n)$ permits polynomial time for fixed source parameters. On any input one can check the returned word directly. An efficient proof that all YES outputs of the gap frontend satisfy this promise or another covered case would suffice for $P=NP$. The promise has explicit failures on satisfiable inputs.

To find a usable shift, introduce a second symmetric matrix $Q$ constrained by $Q\succeq0$ and $Q\succeq aI-S$, and minimize its trace with the energy and positivity requirements. For any fixed $S$ the optimum is exactly the positive spectral part's trace: testing any feasible $Q$ against the positive spectral projector gives the lower bound, and the positive part itself attains it. This searches over the orientations of the subspace as well as the dual bounds. In particular, existence of *any* nearly tight shift with all but $k$ eigenvalues at least $a$ suffices.

Polynomial-precision SDP is enough including when the certificate is on the boundary. One implementation relaxes the matrix inequalities and scalar bounds by an inverse polynomial $\xi$, retaining a slack of order $\xi$ around the promised point. The original feasible variables can be bounded by a polynomial in $m,n,k,a,E$: each $y_i\le0$, its sum is lower bounded and the positive $Q$ has bounded trace. Use a containing box with a margin of one. If necessary decrease all the computed $y_i$ by $O(\xi)$ to restore exact positivity and increase $Q$ by $O(\xi)I$ to restore both inequalities. This adds $O(n\xi)$ to the trace and energy budgets and can be made smaller than any fixed fraction of $a$ and $agm/D_0$. Terms of this size are covered by the slack in the rounding constants.

Take the eigenspace $U$ below a cutoff between $a/3$ and $a/2$. Its dimension is at most $2k+1$ by the trace certificate. Choose a cutoff separated from the spectrum by $\Omega(a/n)$ inside this interval, which is possible by pigeonhole. The orthogonal projector and a basis can then be approximated to inverse-polynomial accuracy. For a perfect word $w$, $w^{\mathsf T} S w=-m-\sum_i y_i\le E+O(n\xi)$. Hence the squared Euclidean distance of $w$ from $U$ is at most $3(E+O(n\xi))/a$. This guarantee holds simultaneously for all perfect words.

Enumerate a net for the ball of radius $\sqrt n$ in $U$, with Euclidean covering radius $r=\sqrt{gm/(32D_0)}$. In dimension $d>0$ use lattice spacing $r/\sqrt d$ and enumerate lattice points of norm at most $\sqrt n+r$. Rounding each coordinate gives the cover. Disjoint lattice cubes and the volume bound for a Euclidean ball show that there are at most $(C(1+\sqrt n/r))^d$ points. A recursive prefix enumeration inside the same ball takes at most a polynomial factor more, since each retained prefix extends by zeros. For $d=0$ inspect the single origin. One net point $z$ obeys
$$
       \|z-w\|_2\le \sqrt{3(E+O(n\xi))/a}+r+o(1).
$$
Rounding each coordinate to its nearest sign disagrees with $w$ at at most $\|z-w\|_2^2$ sites. Each such site can spoil at most $D_0$ clauses, so the displayed constants leave a strict margin below $gm$. Rational approximations to the net vectors can be rounded with the same bound by allowing their small Euclidean error before the sign decision. Use $n\le 3m$ after removing unused variables for the stated time estimate.

## Unknown connecting rows and a failure of the certificate

Build $k$ source blocks with the [three forbidden-pattern construction](spectral-source-phases-for-exact-regular-sampling.md) and bounded-degree expanding pair graphs. The natural tight diagonal shift on their disjoint union is a direct sum of planted Laplacians divided by two and conjugated by the planted signs. It has $k$ zero modes and all other eigenvalues at least a fixed $a$. Add $r_0$ arbitrary signed rows, which may join the blocks. For one new row on three sites with embedded signed incidence vector $p$ and scope diagonal $I_c$, the new matrix contribution is $(pp^{\mathsf T}-I_c)/2$. Subtracting $1/2$ from the dual shift at each of these sites adds only the positive matrix $pp^{\mathsf T}/2$ to $S$. Thus the new spectral trace budget is no larger than $ka$ and the admissible energy deficit is $r_0/2$ relative to the new $-m$. For $r_0/2\le agm/(100D_0)$ the constructive result holds on every satisfiable such source, even when the rows linking the blocks are hidden and their number grows linearly. The proof requires the final occurrence bound. The SDP and rounding act on the printed rows.

For a limitation, take a scaffold with three site colors and one site of each color on every row. Use all positive signs, or switch them by an arbitrary hidden variable word. A sign that is constant on each color before switching and differs on two colors passes every row. But assigning the three color classes planar unit vectors $120$ degrees apart, with the matching switches, gives the vector objective $-3m/2$. For every positive shift $S$, weak duality implies $\sum y_i\le-3m/2$, so the near-tightness test fails whenever $E<m/2$. These correlated vector assignments themselves round perfectly by any generic diameter of the circle. This example separates the utility of a primal rounding from spectral tightness of the lower bound. [Finite controls](../experiments/finding_small_spectral_subspaces_for_nae.py)

## Searching over signed clause weights removes the limit on connecting rows

The SDP can also select the quadratic form itself. Let $H_c$ be the zero-diagonal matrix of row $c$, as in the preceding construction. Add variables $t_c\in[-1,1]$ to the same convex program and use
$$
 S=\sum_c t_c H_c-\operatorname{diag}(y),\qquad
 -\sum_c t_c-\sum_i y_i\le E .
$$
Keep $S,Q\succeq0$, $Q\succeq aI-S$ and the same trace budget. Every perfect word has $w^{\mathsf T}H_c w=-1$ separately on each row. Thus the displayed scalar is its **exact** quadratic energy for every signed choice of the multipliers. Feasibility and the complete deterministic net decoder above carry over. In particular negative multipliers are legitimate here. At zero allowance, positivity puts all perfect sign words in the kernel of this one matrix. The output check always counts failures in the original unweighted clauses.

Suppose an unknown subcollection includes the stiff blocks covering the source variables as above and there are $O(\log n)$ blocks. Set the multipliers of their rows to one and all others to zero in the existence proof. This gives $E=0$, and permits **arbitrarily many** additional signed rows consistent with some joint solution, subject to the original bounded-occurrence condition. The program does not need the planting, subcollection, or block partition. Even partial blocks can be retained if the dimension of the remaining uncontrolled coordinates fits into the budget. More generally any polynomial list of efficiently verified quadratic identities valid on every perfect word can supply extra bounded multipliers and their known constant values.

There is also an obstruction to the stronger certificate on the three-color example. Choose uniformly one of the three colors. Give its sites independent fair signs and assign opposite fixed signs to the other two color classes, with the prescribed switches restored. Every draw is a perfect word. Its second moment $M=\mathbb E ww^{\mathsf T}$ satisfies $M\succeq I/3$, since the conditional covariance on the fair class is its coordinate projector and the outer products of conditional means are positive. Thus any admissible $S$ has
$$
               E\ \ge\ \operatorname{tr}(SM)
                 \ \ge\ \operatorname{tr}(S)/3
                 \ \ge\ a(n-k)/3 .
$$
This applies to every valid identity chosen to construct $S$. Since $m\le D_0 n/3$, the rounding allowance forces $k$ to be linear in $n$ at fixed $g<1$. This family can be connected. Its many different satisfying words explain why recovering one by a low-dimensional cover of all of them is the restrictive step. A useful next target is a computable restriction that preserves at least one solution while removing such free directions.

## Listing every exact solution at zero allowance

In the zero-allowance case with polynomially bounded inverse $a$, one can list the actual perfect words in $\operatorname{poly}(n)2^{2k+1}$ time, including when the tight dual is unknown. Solve the relaxed convex program to sufficient inverse-polynomial error that all perfect words lie within $\epsilon=1/(16(n+1))$ in Euclidean distance of the computed rational subspace $U$. Indeed their residual energy after repairing the inequalities is $O(n\xi)$, the spectral cutoff is at least $a/3$, and the basis approximation contributes arbitrarily small inverse-polynomial error. The dimension bound $d\le2k+1$ still holds. In the weighted program coordinatewise rounding of $t_c$ back into the interval changes matrix norm and scalar budget by at most $O(m\xi)$, absorbed in this choice of precision.

In a rational full-column-rank basis matrix $B$ for $U$ choose $d$ independent anchor rows. Whenever replacing one anchor row by another row of $B$ multiplies the determinant's magnitude by more than two, do the swap. Initial and maximal nonzero determinants have polynomial-bit bounds, so there are polynomially many swaps. At termination each row is a combination of the anchors with coefficients of magnitude at most two, by Cramer's rule. For each of the $2^d$ anchor sign patterns extend it by that linear interpolation, round all coordinates to signs and check every original clause. If $w$ is perfect there exists $u\in U$ with $|u_i-w_i|\le\epsilon$ at every site. The interpolation of its *true* anchor signs therefore differs from $w_i$ by at most $(2d+1)\epsilon<1$, so sign rounding recovers it exactly. Distinct anchor patterns yield distinct accepted words. The zero-dimensional case can inspect the one empty anchor pattern. This construction gives an exact uniform satisfying-word sampler whenever the returned list is nonempty. Its law is on the native signed variables; the full physical uniform-perfect-word law also includes nonoptimal native phases.

## Which coordinates need to be recovered?

The large-dimension obstruction can occur on **every YES of a complete bounded-occurrence gap reduction**. Give each of $n$ used original sites three private sites, and print all four positive NAE triples on that group of four sites. These four tests pass exactly when the group has two plus signs. For either value of its original sign there are three private completions. Thus the native minimum failure count on the extended source is exactly the old minimum. With $m'=m+4n\le13m$ the original soundness gap $g$ becomes at least $g/13$. Maximum occurrence increases by at most three. The real signed incidence matrix of the augmented formula has trivial kernel, since these disjoint local four-by-four blocks are $J_4-I_4$, each invertible.

Fix any perfect old word. Complete each block independently and uniformly subject to it. The three private spins have marginal mean of magnitude $1/3$, and their sum is fixed. By permutation invariance their conditional covariance is $4/3$ times the projector onto the private zero-sum plane. Hence the full second moment dominates $(4/3)P$, where $P$ projects onto the direct sum of these planes of dimension $2n$. Any certificate with $S\succeq0$, trace shortfall at most $ka$, and energy at most $E$ on every perfect word must satisfy
$$
 E\ \ge\ \tfrac43\operatorname{tr}(PS)\ \ge\ \tfrac{4a}{3}(2n-k).
$$
The second inequality tests $S\succeq aI-Q$ against $P$ and uses $0\preceq P\preceq I$. At the rounding allowance on $4n$ sites this forces $k=\Omega(n)$. The argument applies even with additional globally valid quadratic identities. The obstruction is to covering **all completed words**. Choosing a completion once the original signs are known is straightforward.

There is a constructive way to keep the useful coordinates in the convex search. Given a set $R$ of sites whose signs suffice for verification or admit efficient completion, use the coordinate projector $P_R$. Require
$$
       0\preceq Q\preceq aP_R,\qquad \operatorname{tr}Q\le ka,\qquad
       S\succeq aP_R-Q .
$$
These are linear matrix inequalities in the same unknown multipliers, shifts and $Q$. The eigenvectors of $Q$ on $R$ with eigenvalue at least $a/2$ span a space of dimension at most $2k$. Outside this space on $R$ the right side is at least $a/2$, and outside $R$ it is zero. The preceding net or tight-anchor decoder therefore applies to the projection of every perfect word on $R$. A cutoff with separation at inverse-polynomial precision can be chosen in $[a/3,a/2]$, allowing dimension at most $3k+O(1)$. On the extension above, certificates on old sites survive unchanged by giving padding rows weight zero and choosing $R$ to be the original sites. The same argument works if the padding is identified from the printed rows.

Even without a supplied $R$, test every pair $(i,j)$ and both signs $p$ by requiring
$$
       S\succeq (e_i-p e_j)(e_i-p e_j)^{\mathsf T},\qquad
       -\sum_c t_c-\sum_i y_i\le 4-\zeta
$$
for a fixed margin $\zeta>0$. Coefficient bounds can be enlarged by any fixed factor in this test. Any perfect word must have $w_i=pw_j$, since the squared sign difference takes only the values zero and four. Accepted equations with slack can therefore be imposed and variables merged on the YES search, keeping at least one perfect solution whenever one existed. In particular any hidden tight spectrally stiff block supplies such a certificate for every internal pair by rescaling its zero-energy shift by a fixed factor depending on its gap. This recovers useful relative signs even with linearly many independent blocks. The residual may still encode an arbitrary signed source on their orientations. For the earlier three-color example a separate exact construction uses a generic vector in the kernel of the signed incidence matrix: vectors constant on the three colors with values summing to zero provide nonzero coordinates everywhere, even after switching. A full-support kernel vector and hence a passing sign word can be found without the coloring by linear algebra. [Native incidence decoder](positive-incidence-balances-for-nae-words.md)
