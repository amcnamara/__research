# Direct hyperplane rounding on the 21-row NAE chain

Take the globally optimal signed-triangle Gram and, on its optimal face, the unique Gram of minimum squared Frobenius norm. Round all variables by **one** isotropic Gaussian hyperplane per attempt. On the connected \(k\)-block chain the ordinary loss \(F\) obeys, for every fixed \(\epsilon>0\),
\[
  \Pr\{|F/k-\mu|>\epsilon\}
     \le 2\exp[-c_\epsilon k/\sqrt{\log(k+1)}],\qquad
  \mu=\tfrac12-\tfrac3\pi\arcsin(1/8).
\]
This holds under every literal switch for sufficiently large \(k\). At the project's bounded-occurrence NAE gap the probability of passing is therefore superpolynomially small even with polynomially many trials. A different globally optimal Gram gives a perfect word with constant probability. The tie-break changes the distribution of total loss while preserving every row's marginal failure probability. [Exact optimal face and signed rows](when-the-global-nae-gram-selects-an-odd-cycle.md)

## Loss of one rounded block

Each block has equilateral unit cores \(a,b,c\) with \(a+b+c=0\). A primary row on edge \(ij\) uses \(i,j,z_e\), with \(\langle i,j\rangle=-1/2\) and \(\langle i,z_e\rangle=\langle j,z_e\rangle=-1/8\). The other eighteen rows have literal vectors \(i,-z_e,w\) with \(w=-2(i-z_e)/3\). These identities hold everywhere on the primary optimal face. All projections are nonzero almost surely. The positive linear dependence \(i-z_e+(3/2)w=0\) makes every helper row pass. The core projections cannot all have the same sign, so at most one primary row fails. Each native failure counts one false ordinary clause in its two-clause encoding.

Two unit vectors round differently with probability their angle divided by \(\pi\), by uniform direction in their plane. A nonconstant triple has exactly two opposite pairs. Hence each primary fails with probability \(1-(\arccos(-1/2)+2\arccos(-1/8))/(2\pi)\). Summing the three probabilities gives \(\mu\), so the block loss is Bernoulli with mean \(\mu\) under *every* optimal Gram. This alone allows the different blocks to fail simultaneously. Complementing prescribed literal signs conjugates all Grams by a diagonal sign matrix, preserving both optimization stages and the law of the evaluated literals.

## Cross-block correlations at the specified tie-break

Write \(G_*\) for the minimum-Frobenius Gram on the optimal face. A comparison feasible on the same face has zero cross correlations for blocks at distance at least three. For the successive shared and end cores \(s_i\), take \(s_i=(e_i-e_{i+1})/\sqrt2\), \(0\le i\le k\), in orthonormal coordinates. Block \(i\) uses \(s_{i-1},-s_{i-1}-s_i,s_i\). Set \(z_e=-(i+j)/4+q_e\) on an edge with core vectors \(i,j\), giving each \(q_e\) its own orthogonal axis of squared length \(15/16\). Set all helpers by their required identities. All vectors have norm one. Each block thus uses three consecutive \(e\) coordinates and its own private axes. Since there are 24 sites per block,
\[
                            \|G_*\|_F^2\le 5\cdot24^2 k.               \tag{1}
\]
The entries of the comparison Gram need not equal those of \(G_*\).

There is also an exact variational description across each articulation \(s\). With the left-only and right-only coordinates denoted by \(L,R\), put \(a=G_{L,s}\), \(b=G_{R,s}\), \(P=G_{L,L}-aa^\top\), \(Q=G_{R,R}-bb^\top\). Keeping both side Grams fixed, the feasible cross matrices are
\[
              ab^\top+P^{1/2}KQ^{1/2},\qquad \|K\|_{\rm op}\le1.       \tag{2}
\]
Indeed after projecting off \(s\), the joint residual matrix must be positive semidefinite with diagonal blocks \(P,Q\). Gram factorizations give the displayed contraction, including on singular supports. Conversely such a contraction gives a positive semidefinite block matrix. Each source row lies on one side together with \(s\), so no other constraint couples the sides. The actual \(G_{L,R}\) is the unique nearest matrix to zero in (2) in Frobenius norm. In particular
\[
                   \|G_{L,R}\|_F^2\le\|a\|^2\|b\|^2.
                                                                    \tag{3}
\]
The zero contraction supplies the comparison in (3). Exact rational minimization on two, three and four blocks gives endpoint-core correlations \(1/4,-1/8,5355/99458\), respectively. The fourth value differs from the \(1/16\) obtained by multiplying adjacent correlations.

Here is a consequence controlling a single shared Gaussian direction across the chain. Let \(B_i\) be the 24 sites of block \(i\), retaining the shared site in both adjacent lists. Given any fixed \(0<\beta<1/4\), one can retain at least \((1-2\beta)k\) blocks such that the operator norm of their joint Gram, with the indicated duplication, is \(O_\beta(\sqrt{\log(k+1)})\).

To prove this, put \(D=5\cdot24^2/\beta\). A cut just after block \(i\) is good when the squared norm of its shared core's row in \(G_*\) is at most \(D\). By (1) at most \(\beta k\) cuts are bad. By (3), across a good cut the squared Frobenius norm of the exclusive cross matrix is at most \(D^2\). Restoring the shared row and column and allowing each site to occur twice gives
\[
             \sum_{j\le i<l}\|G_{B_j,B_l}\|_F^2\le4(D^2+2D+1)=C.
\]
Take the blocks just before good cuts, together with the last block. Index this ordered list by \(j=1,\ldots,m'\), abbreviating its blocks as \(B'_j\). Between selected blocks of indices \(j<l\) there are at least \(l-j\) good cuts. Summing the last display over cuts gives \(\sum_{j<l}(l-j)\|G_{B'_j,B'_l}\|_F^2\le Ck\). Remove the at most \(\beta k\) blocks whose full weighted row sum exceeds \(2C/\beta\). For each retained block the sum of the off-diagonal block norms is now at most
\[
         \sqrt{(2C/\beta)\,\cdot\,2(1+\log k)}
\]
by Cauchy–Schwarz with the original ordered indices. A diagonal block has operator norm at most 24. Applying the row-sum bound to the symmetric matrix of block operator norms proves the assertion. This controls collective cross correlations without assuming independent blocks.

## Concentration and the ordinary gap

Fix a downward deviation \(\epsilon k\). Retain the preceding set of blocks using \(\beta=\min(\epsilon/16,1/16)\). Their expected total loss is at least \((\mu-\epsilon/8)k\). For \(\delta=\min(\epsilon/36,1/4)\), set \(u(t)=\min(1,\max(0,t/\delta))\). Replace a primary row's failure indicator by the sum of \(\prod_j u(y_j)\) and \(\prod_j u(-y_j)\), where \(y_j\) are its three Gaussian projections in literal coordinates. This is a lower bound and differs only if some \(|y_j|<\delta\). Since each projection is standard normal, the total mean loss from smoothing is at most \(9\delta k\). The smoothed sum, in the list of projected block coordinates, is \(O(\sqrt{k}/\delta)\)-Lipschitz. Each individual product has three bounded factors and any coordinate of that list occurs in at most three primary rows.

To obtain these projections from independent standard Gaussians, apply a square root of the retained Gram. The resulting function has squared Lipschitz constant \(O_\epsilon(k\sqrt{\log(k+1)})\). Gaussian concentration at a deviation of order \(\epsilon k\) proves the claimed lower tail. For the upper tail apply the same smoothing from below to the six mixed-sign octants of a primary, counting passed primary rows. At most \(2\beta k\) failed rows can be lost on discarded blocks because each block loses at most one. Equivalently the number of passes on the retained blocks is \(3|I|-F_I\), where \(I\) is the retained set and \(F_I\) its failures.

For completeness, the concentration estimate used here follows by rotating two independent Gaussian vectors \(g,g'\). Write \(g_t=g\sin t+g'\cos t\). Then \(g_t'\) is an independent standard Gaussian at fixed \(t\). Jensen's inequality applied to \(\int_0^{\pi/2}\nabla f(g_t)\cdot g_t'\,dt\) bounds \(\mathbb E e^{u(f(g)-f(g'))}\) by \(\exp(\pi^2u^2\operatorname{Lip}(f)^2/8)\). Jensen also bounds the centered moment by this difference moment. Optimizing \(u\) gives both tails; the piecewise Lipschitz ramps may equivalently be smoothed by convolution. [Gaussian concentration theorem and proof](https://elliotpaquette.github.io/high-dimensional-probability/lectures/11-gaussian-concentration.html)

For ordinary gap \(\gamma\) the passing threshold on \(42k\) clauses is \(21\gamma k\). Thus below \(\gamma=\mu/21\) the probability of passing per trial is at most \(\exp[-\Omega_\gamma(k/\sqrt{\log(k+1)})]\). Above it the probability of failing has the same bound for a fixed strict gap. At the project's explicit conversion, the bounded-occurrence proper 3SAT gap \(\gamma_0\le1/8\) gives native NAE gap \(g_F=\gamma_0/(2+4J\Delta)\le1/48\) and ordinary gap \(\gamma=g_F/2\). Consequently \(21\gamma\le7/32\), whereas \(\mu\ge5/16\) by \(\arcsin(1/8)\le\pi/16\). These claims concern the registered numerical separation threshold, even though every source here is satisfiable. [Gap conversion](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

The full physical law has positive mass on raw words that fail a helper. Any proposal supported on rounded words therefore has **infinite** full reverse moment, including with exact physical completion. If fair raw fallbacks are allowed, at most \(T\) attempted words, rounded or fair, give passing probability at most \(T[e^{-c k/\sqrt{\log(k+1)}}+3^{-k}]\) at the registered gap. The physical passing mass is at least \(1-0.55^N\). The squared mass of this event divided by the preceding proposal bound gives a superpolynomial full moment for all polynomial \(T\), even with arbitrary selection among attempts and arbitrary physical completion. [Fair fallback and physical event](when-the-global-nae-gram-selects-an-odd-cycle.md#the-fair-fallback-and-full-physical-cost)

## A globally optimal Gram with simultaneous successes

Use a single equilateral triangle and a common \(q\) perpendicular to its plane for every \(q_e\), in every block. Permute the three core names on successive blocks to match the shared site. This is the rank-three feasible optimum from the dual certificate. Every block now uses exactly the same three primary triples of physical directions, in a possibly different order. Their losses are identical for the same hyperplane. The probability of a perfect word is exactly \(1-\mu\) for every \(k\) and every switch. The source also permits a deterministic repair of any rounded word by keeping its core bits and extending each primary and then its private helpers. These passing guarantees concern the signed ternary source. A Gram on other native four-site variables, or a different cover and its readout, would require its own loss calculation.

For the finite tie-break controls, write every raw vector as a row of a rational coefficient matrix \(T\) in the basis of the \(k+1\) shared or end cores and the \(3k\) private residuals \(q_e\). For the basis Gram \(K\), the core variances and adjacent correlations are \(1,-1/2\). The residual variances are \(15/16\) and their correlations with the two end cores of their block are zero. These are all the linear restrictions. The remaining requirement is \(K\succeq0\). Minimizing \(\operatorname{Tr}(SKSK)\) with \(S=T^\top T\) makes \((SKS)_{ij}=0\) on free entries whenever the unconstrained minimizer is positive definite. The basis vectors are recoverable from the rows, so \(S\) is positive definite. Rational elimination verifies 190 stationarity equations and strict positivity by pivots for lengths one through four. The checker also tests (3) on each of their cuts, the seven-block banded certificate, and 880 nondegenerate directions in the shared palette. [Exact Gram and literal controls](../experiments/direct_hyperplane_odd_cycle_chain.py)

    python3 -B experiments/direct_hyperplane_odd_cycle_chain.py
