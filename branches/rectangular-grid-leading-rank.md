# Rectangular grid bias concentrates away from finitely many sample ratios

Let \(\mathcal A\le\mathrm{Hom}(\mathbb F_2^a,\mathbb F_2^b)\) be given by matrices. In its homogeneous grid, take \(pt\) independent domain vectors and \(qt\) independent codomain covectors, with a separate third-group bit for every matrix/vector/covector combination. Write \(B_t\) for its ordinary real character bias. Here \(p,q,t\) are positive integers. The balanced construction can have a #SAT-hard multiplicative prefactor. Across all positive rational ratios \(p/q\) for a fixed \(\mathcal A\), the ratios with prefactor greater than one have an exact dimension-budget characterization. Their number is at most \(\min(a,b,(32ab)^{1/3})\). A deterministic polynomial-time algorithm identifies them and computes the exponential rate. [Balanced grid reduction](homogeneous-grid-bias.md)

## The rate and prefactor

For a domain subspace \(U\), write \(j(U)=\dim\mathcal A U\), \(f(U)=p\dim U-qj(U)\), and \(D=\max_Uf(U)\). Put \(r=pa-D\) and \(H=\#\{U:f(U)=D\}\). Grouping first tuples by their span gives the identity
\[
  2^{tr}B_t=\sum_U 2^{-t(D-f(U))}
          \prod_{i=0}^{\dim U-1}(1-2^{i-pt}).
\]
If \(\dim U>pt\) the product is zero. For \(pt\ge a\), each optimal summand is between \(1-2^{a-pt}\) and one. The contribution of all other terms is at most \(2^{a^2-t}\), because their integral objective deficit is at least one. Consequently \(2^{tr} B_t\) tends to \(H\) with an explicit multiplicative error at most \(\max(2^{a-pt},2^{a^2-t}/H)\).

For every \(t\), the rectangle \(U^{pt}\times((\mathcal A U)^\perp)^{qt}\) for one optimal \(U\) gives \(B_t\ge 2^{-tr}\). All kernel pairs are covered by these rectangles as \(U\) varies over all subspaces, giving \(B_t\le2^{a^2-tr}\). The same union bound may start on the right. The two optima over rectangles agree, since any compatible pair of spans can be enlarged to a rectangle maximal on either prescribed side. Thus the analytic rank lies in \([tr-\min(a^2,b^2),tr]\).

## Deterministic computation and exceptional ratios

Use the matrix family \(\widehat{\mathcal A}=\mathcal A\otimes M_{q,p}(\mathbb F_2)\), whose domain has dimension \(pa\). For \(W\) in that domain let \(U\) span its \(p\) coordinate projections. Then \(W\subseteq U^{\oplus p}\) and \(\widehat{\mathcal A}W=(\mathcal A U)^{\oplus q}\), since each \(q\)-by-\(p\) matrix unit is available. The maximum of \(\dim W-\dim\widehat{\mathcal A}W\) is \(D\). Equality forces \(W=U^{\oplus p}\) for an optimal \(U\). Therefore \(r\) is the noncommutative rank of the rectangular family. Pad with zero rows or columns to make it square. Extra domain coordinates contribute their number to the maximum deficiency and occur in every optimizer. Corollary 1.7(2) of Ivanyos, Qiao and Subrahmanyam, version 6, supplies both this rank and an optimal shrunk subspace over the binary base field in deterministic polynomial time. Projection gives an optimal \(U\). The algorithm is polynomial in \(a,b,p,q\) and the number of input matrices, as appropriate for explicitly supplied grids. [Ivanyos, Qiao and Subrahmanyam, arXiv:1512.03531v6](https://arxiv.org/pdf/1512.03531)

The function \(j\) is submodular, since \(\mathcal A(U+V)=\mathcal A U+\mathcal A V\) and \(\mathcal A(U\cap V)\subseteq\mathcal A U\cap\mathcal A V\). The maximizers of \(f\) are closed under sum and intersection and have a unique least and greatest member \(U_-,U_+\). Compute both by optimizing \((a+2)f(U)-\dim U\) and \((a+2)f(U)+\dim U\) using the same construction. The integer scaling preserves the primary optimum, and the secondary term selects the unique dimension extremum. Thus \(H=1\) is decidable in polynomial time. For \(h=\dim U_+-\dim U_-\), enumerating every subspace of \(U_+/U_-\) and testing \(f\) determines \(H\) in \(2^{h^2}\operatorname{poly}\) time. For \(t\ge a^2+\lceil\log_2(1/\delta)\rceil+1\) this gives a relative approximation to the scaled limiting prefactor with error at most \(\delta\) measured against \(H\); using \(\delta/2\) suffices for relative error \(\delta\le1/2\) against the actual bias.

For a real ratio \(\alpha>0\) write the objective as \(\alpha\dim U-j(U)\). At two ratios \(\alpha<\beta\), every optimum \(U\) for \(\alpha\) lies in every optimum \(V\) for \(\beta\). In fact, with \(k=\dim U-\dim(U\cap V)\), optimality against \(U\cap V\) and \(U+V\) gives
\[
  \alpha k\ \ge\ j(U)-j(U\cap V)
       \ \ge\ j(U+V)-j(V)\ \ge\ \beta k.
\]
Hence \(k=0\). At each ratio with a tie write \(\Delta i=\dim U_+-\dim U_->0\) and \(\Delta j=j(U_+)-j(U_-)=\alpha\Delta i>0\). Both quantities are positive integers. The resulting intervals form a chain with total increments at most \(a\) and \(b\). Thus at most \(\min(a,b)\) positive ratios have more than one optimal subspace. Every such ratio is among the \(ab\) candidates \(\Delta j/\Delta i\) with \(1\le\Delta i\le a\), \(1\le\Delta j\le b\). Two perturbed rank calls per candidate determine the full exceptional list. In particular a reduced numerator exceeding \(b\) or denominator exceeding \(a\) guarantees \(H=1\).

### Exact dimension budget for the exceptional set

Write any exceptional ratio in lowest terms \(p_i/q_i\). The increments just exhibited have \((\Delta i,\Delta j)=k_i(q_i,p_i)\) for some positive integer \(k_i\). It follows that
\[
                         \sum_i q_i\le a,\qquad \sum_i p_i\le b.
\]
Conversely every finite set of distinct positive reduced ratios satisfying these two inequalities is the entire exceptional set of some binary matrix family of size \(b\)-by-\(a\). For each ratio put a domain block of dimension \(q_i\), a codomain block of dimension \(p_i\), and give the family all independent matrix units from that domain block to that codomain block. Pad with unused coordinates in either mode. If \(U\) has nonzero projection on block \(i\), its images span the entire \(p_i\)-block. Maximization at positive \(\alpha\) then requires including the entire corresponding \(q_i\)-block, as well as all unused domain coordinates. Each block independently contributes either zero or \(\alpha q_i-p_i\) to the objective. The two choices tie exactly at its prescribed ratio.

If there are \(m\) exceptional ratios, at least \(m/2\) have both \(q_i\le4a/m\) and \(p_i\le4b/m\) by the two sum bounds. There are at most \(16ab/m^2\) such distinct pairs, so \(m^3\le32ab\). For \(a=b\) the exponent \(2/3\) is sharp. Take all coprime pairs \(p,q\le K\). The number of pairs sharing a divisor is at most \(K^2\sum_{j\ge2}j^{-2}\le3K^2/4\), by the integral bound on the tail after \(j=2\). The remaining \(K^2/4\) or more ratios use at most \(K^3\) dimensions on each side and are simultaneously realized by the block construction.

At a particular exceptional ratio \(p/q\), every optimal intermediate space has dimension difference from \(U_-\) divisible by \(q\). Therefore if the two extremal dimensions differ by exactly \(q\), the prefactor is exactly two regardless of the magnitudes of the ambient dimensions. This follows by applying the objective equality to the intermediate space and \(U_-\).

## A sharp quantitative bound for a square family containing the identity

Take \(a=b=d\), with the identity in the matrix span. At ratio one the optimal spaces are exactly the common invariant subspaces. At ratios less than one the unique optimum is zero. At ratios greater than one it is the full space. More quantitatively, let \(u,v\) be the absolute numbers of domain vectors and covectors, and \(g=|u-v|\). The probability of the larger coordinate axis (all vectors zero on the smaller side) is \(B_0=2^{-d\min(u,v)}\). For every \(g>d\) the actual bias satisfies
\[
             1\le B/B_0\le 1+\frac{2^{d-g}}{1-2^{d-g}}.
\]
Assume \(u\ge v\); the transposed family covers the other case. A codimension-\(c\) space contributes at most \(2^{-gc}\) to the normalized sum by the span formula and \(j(U)\ge\dim U\). The number of such spaces is at most \(2^{dc}\) by spanning its annihilator with \(c\) vectors. Sum the geometric series. Thus \(g\ge d+\lceil\log_2(2/\delta)\rceil\) makes the axis a relative-\(\delta\) estimate for \(0<\delta\le1\).

Already for the single matrix \(I\), the full space and the \(2^d-1\) hyperplanes give
\[
     B/B_0\ge (1-2^{d-u})+
          (2^d-1)\,2^{-g}(1-2^{d-1-u}).
\]
For fixed \(d,g\) one can take \(v\) arbitrarily large. A uniform upper error of at most \(\delta\) relative to \(B_0\) therefore requires \(g\ge\log_2((2^d-1)/\delta)\). The imbalance bound has additive constant slack. In particular the hard balanced prefactor and polynomially computable rate have different sensitivity to changes in the sample counts.

## Finite verification

The checker enumerates 132 two-matrix families of binary shapes \(2\times1,1\times2,2\times2\), tests the nested extrema and exceptional ratio budgets, and independently enumerates all subspaces of 396 weighted matrix blow-ups. It reconstructs 29 prescribed exceptional sets with varying padding and checks 96 axis/hyperplane estimates over exact fractions. [Checker](../experiments/rectangular_grid_leading_rank.py)
