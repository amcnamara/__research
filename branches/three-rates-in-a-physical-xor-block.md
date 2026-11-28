# Three output probabilities in a physical XOR block

On the connected path with 24 copies of each of \(k\) XORs, let each proposal component emit the next complete block from a mixture of two product distributions. All 48 site probabilities and the mixing weight can depend on the printed instance and every earlier ordered block. The full proposal may mix \(R\) such policies and use any conditional physical completion. There are fixed compiler-permitted strengths and an explicitly ordered family of physical rings for which
\[
       C_{\rm full}(\pi,Q)\ \ge\ R^{-1}
               \exp\!\left(c_a\,1024^{-4K}k-O_{a,J,K}(1)\right).       \tag{1}
\]
Here \(a\) is the body repetition, \(J\) the selector coupling multiplicity and \(K\) the spacer length. At these fixed strengths the exponent is linear in the path length. With physical probability \(1-\exp[-\Omega_{a,J,K}(k)]\), at least half of the encountered prefixes have a four-copy marginal with matrix rank at least three and a third singular value bounded away from zero. Site odds may differ arbitrarily inside any component. [Path and output-first clauses](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law) · [Earlier symmetric-block test](exchanging-copies-in-physical-xor-blocks.md)

One admissible parameter family is as follows. Fix any allowed \(a\) with \(\lambda=((15\cdot341+3)/(15\cdot341+5))^a\le2^{-96}\). Take a sufficiently large **fixed** integer \(J\) and \(K=\lceil\log_{1024}(10^8(a+1)J)\rceil\). These choices satisfy all original compiler bounds. More generally the proof works for all sufficiently large \(J\) and admissible \(K\) with \(K\le b_aJ\) for a fixed \(b_a>0\) specified below. The length \(k\) then tends to infinity with every coupling and spacer fixed. Existence of this regime rules out a polynomial guarantee over all permissible instances. The proof does not establish (1) for every previously prescribed pair \(J,K\).

## An existing tail clause records the parent pair

Each edge output \(o\) has four XOR clauses. The clause indexed by \((u,v)\) forbids \((o,x,y)=(1\oplus u\oplus v,u,v)\). At active selectors its gate must equal \({\bf1}\{o=1\oplus u\oplus v\}\). Its four guard clauses charge one failure if the gate is wrong. Its tail clause fails if the gate is one and the actual parents are \((u,v)\). In **every copy** keep two of the \(a\) physical repetitions of the \((0,0)\) tail adjacent as one unit. Leave all other gate-row and tail repetitions as singles. Use any fixed lexicographic order of these units. Insert at least \(\lfloor J/2\rfloor\) original selector-equality private edges after each unit, including the last one, then append the probe with the exceptional demand on its outgoing bridge. Distribute all other true-in-the-active-sector edges among these intervening runs in a fixed order.

There are at most \(480ak\) units, since each raw XOR output has four compiled clauses of five rows each. The selector graph has at least \(2N\) nonloop edges counting multiplicities, and each provides \(2Ja\) private edges. Here \(N=\lceil\sqrt{121k+1}\rceil^2\) accounts for \(25k+1\) variables and \(96k\) clauses. Thus \(4aJN\) available equality edges suffice. Variable pins and rewards are also true whenever every selector is one. No clauses or physical edges are added. [Square selector graph and degree bound](sign-queries-on-the-fixed-physical-path.md#summing-the-two-charts-with-a-quadratic-minority-correction) · [Compiler layout](interior-selector-marginal.md)

Write \(s=1024^{-K}, A=341,\ W=1024\). Use the true and false transfer matrices \(T,F\), including the outgoing undemanded connector, with a common normalization. If \(D=\operatorname{diag}(1,2,2)\), then
\[
  T=D[(W-s){\bf1}{\bf1}^{\mathsf T}+3sI],\qquad
  F=3D(A{\bf1}+e_0){\bf1}^{\mathsf T}.
\]
On vectors \((x,y,y)\) represented by \((x,y)\), these reduce to
\[
   T=(W-s)vv^{\mathsf T}+3s\operatorname{diag}(1,2),\qquad
   F=3fv^{\mathsf T},\qquad v=(1,2),\quad f=(A+1,2A).
\]
Let \(\Lambda\) be the top eigenvalue of \(T\) and \(u=(1,r)/\sqrt{1+r^2}\) its positive direction in this two-dimensional representation. Its spectral projector on this plane is \(uu^{\mathsf T}\). Put \(t=(u^{\mathsf T}Fu/\Lambda)^a\). For a false marked tail the extra multiplier over the ordinary activity \(t\) is
\[
  \kappa=\frac{u^{\mathsf T}F^2u}{(u^{\mathsf T}Fu)^2},\qquad
  \kappa-1=
    \frac{((A+1)r-2A)(r-2)}{(A+1+2Ar)(1+2r)}.                        \tag{2}
\]
Indeed \(F\) has rank one. Resolve \(v\) and \(f\) along \(u\) and \((r,-1)/\sqrt{1+r^2}\) to obtain (2). The eigenvalue equations give \(r-2=6s/(\Lambda-6s)\). As \(s\downarrow0\), \(\Lambda\to5W\), \(t\to\lambda\), and \(\kappa-1=\Theta(s)>0\).

Let \(P\) denote the scalar output law obtained by replacing each intervening true run, divided by its Perron eigenvalue power, by the true Perron projector. In this law ordinary failures cost \(t\), and the marked failure costs \(t\kappa\). For fixed parents the four private gates sum independently. Three of their tails are automatically true. If \(b=\kappa\) for parents \(00\) and \(b=1\) otherwise, a correct output has weight \((1+t)^3(1+t^2b)\) and an incorrect one has weight \((1+t)^3t(1+b)\). The output sum per copy is \((1+t)^4(1+tb)\). The resulting parent law on the path includes the 24th power of this sum at each edge. Conditional on the parents, the 24 copies in a block have independent Bernoulli probabilities of one given by
\[
   q_1=p=\frac{2t}{(1+t)^2}\quad(11),\qquad
   q_2=\frac{t(1+\kappa)}{(1+t)(1+t\kappa)}\quad(00),\qquad
   q_3=1-p\quad(01\text{ or }10).                                     \tag{3}
\]
In particular \(q_2-p=t(\kappa-1)(1-t)/[(1+t)^2(1+t\kappa)]=\Theta_a(s)\). The other two rate gaps stay bounded below as \(s\downarrow0\). A two-state parent transfer evaluates this three-product reference from any prefix.

## Four copies separate three product components from two

After any whole-block prefix of \(P\), all three parent classes in (3) have posterior probabilities \(w_i\ge c_a>0\) uniformly for small \(s\). To check this, fix all other parents and compare the four settings of the current pair. Only its own edge and at most two neighboring edge factors change. Each factor is a product of 24 positive packet weights for an observed block or 24 positive packet sums for an unobserved block. Their values lie in a compact subinterval of \((0,\infty)\) at fixed \(a\), including the limit \(s=0\). The comparison persists after the exterior parents are summed.

Count the ones at copies 1 and 2 for the row index of a \(3\)-by-\(3\) table and the ones at copies 3 and 4 for its column index. With \(v(q)=((1-q)^2,2q(1-q),q^2)^{\mathsf T}\), the conditional table is \(M=\sum_i w_i v(q_i)v(q_i)^{\mathsf T}\). The Vandermonde determinant gives
\[
           \det M=4w_1w_2w_3\prod_{i<j}(q_j-q_i)^2\ge c_a' s^2.
\]
The table comes from the full four-by-four ordered-pair table by summing its two unequal-word rows and columns. Each aggregation map has operator norm $\sqrt2$, so its third singular value lower bound also bounds that of the full table from below up to a factor of two. The total mass of its nonnegative entries is one, so its two largest singular values are at most one. Its third singular value is therefore at least \(d_s=c_a's^2\). A product law gives a rank-one count table even if all four site probabilities differ. The table of a mixture of two products has rank at most two. Its spectral distance from \(M\) is at least \(d_s\), so the total variation distance of the full block laws is at least \(d_s/2\). Conditional affinity is at most \(\sqrt{1-d_s^2/4}\le e^{-d_s^2/8}\). Multiplying the conditional bounds along the prefix tree bounds the affinity of each policy with \(P\) by \(e^{-kd_s^2/8}\). Mixing \(R\) policies costs at most \(\sqrt R\) in affinity. Since \(C(P,Q)\ge(\sum_w\sqrt{P(w)Q(w)})^{-2}\), the reference moment is at least \(e^{kd_s^2/4}/R\).

## What it costs to retain the actual selectors and ternary ring

In three raw coordinates let \(\Pi\) be the Perron projector of \(T\). It has strictly positive entries uniformly bounded below for small \(s\). The symmetric conjugate of \(T\) is a rank-one positive matrix plus \(3sD\), so its two smaller eigenvalues are between zero and \(6s\). The conjugating diagonal matrix is fixed. Consequently \(\Lambda^{-\ell}T^\ell\) lies entrywise between \((1-C2^{-\ell})\Pi\) and \((1+C2^{-\ell})\Pi\) at small \(s\), with a fixed \(C\). In a circular product of positive matrices these entrywise inequalities multiply. With a projector between units, the trace factors into their scalar Perron matrix elements, as used in (2). The common factors for true units depend only on the layout. Appending the probe with its exceptional bridge changes a body trace by factors between positive constants independent of the word and \(k\), using the terminal connector's within-row ratio. Thus the whole homogeneous active unnormalized output law is within factors \(\exp[\pm O_a(2^{-J/2})k\pm O_{a,J,K}(1)]\) of one common scalar times \(P\). [Probe trace comparison](permuted-private-edges-on-the-physical-cycle.md#the-two-positive-transfer-matrices)

Let \(\pi_A,\pi_D\) be the physical output subprobabilities for the active and passive selector majorities, with a fixed tie rule. The compiler's pointwise comparison at fixed nonselector Boolean word bounds the total active-majority weight between its homogeneous weight and \((1+\zeta)^N\) times that weight, with \(\zeta\le2\lambda^{Jh_0-5}\) for selector expansion \(h_0>0\). This survives summing private variables at each output. The passive-majority mass is at most \([(1+\zeta)1.01(1+\lambda)^2/2]^N\le e^{-\Omega(N)}\) on this satisfiable path. The lower homogeneous active bound uses a satisfying assignment and the free rewards. Together these comparisons, including normalization, give a constant \(D_{a,J,K}\) such that
\[
 e^{-\epsilon_J k-D_{a,J,K}}P(w)\ \le\ \pi_A(w)\
        \le e^{\epsilon_J k+D_{a,J,K}}P(w),\qquad
 \epsilon_J=O_a(2^{-J/2}+\lambda^{Jh_0-5}).                           \tag{4}
\]
The constants in the per-block error are uniform for small \(s\). [Pointwise minority comparison and passive mass](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

For the explicit logarithmic choice of \(K\), the compiler bounds on \(\rho=(1+2s)/(1-s)\) follow from \(\ln\rho\le4s\), \(D_0\le a(7+8J)+1\) and \(D_1\le a(5+16J)+1\). It has \(s=\Theta_a(1/J)\), while \(\epsilon_J\) decreases exponentially in \(J\). More generally put \(c_0=\min\{(\ln2)/2,h_0\ln(1/\lambda)\}\) and \(b_a=c_0/(8\ln W)\). For an admissible spacer with \(K\le b_aJ\), \(s^4\ge e^{-c_0J/2}\). The original \(\rho^{D_0}\le1.01\) and the supply of equality edges force \(s\to0\) as \(J\) grows. Hence \(\epsilon_J<d_s^2/128\) throughout this range for all sufficiently large fixed \(J\). Since \(\pi_{\rm out}\ge\pi_A\), (4) and the reference moment prove (1) after projection of any full proposal. The constants compare to the actual positive-temperature minority weight.

## Rank on physical trajectories

At a physical prefix let \(H_j\) be the affinity between the next full block under \(P\) and under \(\pi_{\rm out}\). If the physical count table has third singular value below \(d_s/2\), its spectral distance from the reference table is at least \(d_s/2\). Thus \(H_j\le\exp(-d_s^2/32)\) at every such prefix. Along a full physical output word the nonnegative random variable
\[
      Z=\frac{\sqrt{P(w)/\pi_{\rm out}(w)}}{\prod_{j=1}^k H_j}
\]
has expectation one by successive conditional normalization. Outside the set where \(\pi_D(w)>\pi_{\rm out}(w)/2\), (4) gives \(\pi_{\rm out}(w)\le 2e^{\epsilon_J k+D_{a,J,K}}P(w)\). That exceptional set has physical probability at most \(2\sum_w\pi_D(w)\), exponentially small. If at least half the prefixes have third singular value below \(d_s/2\) outside this set, then \(Z\ge\exp[k(d_s^2/64-\epsilon_J/2)-O_{a,J,K}(1)]\). Markov's inequality proves the claimed exponential tail on the fixed physical layout.

The checker compares 72 summed literal gate expressions, certifies the linear marker excess at four spacer lengths, and checks 682 prefix tables against both the Gram determinant and asymmetric two-product laws. It also sums every active private gate on three finite four-copy ternary rings with an exceptional connector. Their normalized count determinants are positive by exact integer arithmetic. At \(K=1\) with one true private edge between units, the determinant is about \(4.67\cdot10^{-56}\). The finite rings test the literal transfer at two body repetitions. The asymptotic theorem uses the original admissible repetition and the fixed parameter range above. [Exact experiment](../experiments/three_rates_in_a_physical_xor_block.py)

    python3 -B experiments/three_rates_in_a_physical_xor_block.py
