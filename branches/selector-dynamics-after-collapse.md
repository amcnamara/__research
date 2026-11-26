# Slow relaxation of the named positive spin after collapsing selectors and physical spins

On the constant-gap IS ring, a fair mixture of two explicit Boolean starts leaves the named observable near its midpoint for exponential time on both satisfiable and unsatisfiable inputs. The first result permits exact ternary elimination, arbitrary other Boolean variables in a block, and up to one quarter of the selector sites. A second result permits **every selector** and every ternary site in every transition. It uses a fixed constant-factor padding of the gap-PCP source and quantifies how many of its added Boolean sites a move can leave untouched. The second lower bound holds for any invariant transition with the specified support, followed by an exact joint refresh of all selectors and all physical spins. [Strictly positive compiler and constants](interior-selector-marginal.md) · [Earlier mixing and phase controls](selector-block-mixing.md)

## SD-COLLAPSE. Explicit starts for the original ring

Write \(t\in\{0,1\}^N\) for the selector bits, \(x\) for all nonselector Boolean bits, and \(\pi\) for the full Gibbs law. With the ternary ring integrated out, the weight is proportional to
\[
         \lambda^{J|\partial t|+V_{\rm work}(t,x)}U(t,x).
\]
Here \(J\) is the number of equality pairs per edge, \(h\) the expander edge expansion, and flipping one selector alters at most \(B=5\) work clauses. The integrated bridge ratio for such a change is at most \(\rho^{2D_1}\). Put \(C=\lambda^{-B}\rho^{2D_1}\) and \(\zeta=\lambda^{Jh}C\le1/(100\Delta^2)\). Consider two auxiliary ferromagnetic laws
\[
        \nu^\pm(t)\ \propto\lambda^{J|\partial t|} C^{\pm |t|}.
\]
For a site \(i\) of degree \(d_i\), including edge multiplicities and omitting loops, let \(k_i\) be the number of incident neighbors equal to one. The one-site odds of the integrated target lie between \(\lambda^{J(d_i-2k_i)}C^{-1}\) and \(\lambda^{J(d_i-2k_i)}C\). These are exactly the two comparison odds. The inequalities persist if any subset of \(x\) is conditioned and the rest summed, since they hold term by term at fixed \(x\).

The domination extends to **block heat baths**. If the target's exterior selector values are below those of \(\nu^+\), the two conditional selector laws on any common block admit an ordered coupling. To prove this, evolve auxiliary single-site random-scan heat baths inside that block with common uniform random numbers. Start the target from all zero inside and the upper model from all one. The target conditional probability at its current configuration is bounded by the upper model's probability there, which increases with the other selector values. Order is preserved, and strict positivity gives convergence to the two exact conditional laws. A limiting joint law supplies the coupling. The argument allows the target block to update any chosen subset of \(x\) jointly, by integrating those selected \(x\)-bits and sampling them conditional on its new selectors. Reversing the bounds gives lower domination by \(\nu^-\). The ternary ring may be fully refreshed after every block or marginalized throughout.

Start the target with all selectors zero, and the upper comparison from \(\nu^+\) conditioned on the zero-majority phase \(A_0\), with ties assigned by any fixed deterministic rule. At every time, under any state-independent schedule of the prescribed blocks the target selectors remain below the upper chain in the coupling. For the upper model, a minority set \(S\) in \(A_0\) has weight relative to the all-zero word at most \(\zeta^{|S|}\). A transition changing at most \(N/4\) selectors can leave \(A_0\) only from a configuration with at least \(N/4\) minorities. Relative to the whole phase its mass is at most
\[
                  \beta=2^N\zeta^{N/4}=(2\zeta^{1/4})^N .
\]
This is exponentially small for the original constants. For a \(\nu^+\)-invariant kernel \(K\), stationarity gives
\(\|\nu^+(\cdot\mid A_0)K-\nu^+(\cdot\mid A_0)\|_{\rm TV}
 = Q_K(A_0,A_0^c)/\nu^+(A_0)\le\beta\).
The identity follows by comparing the positive and negative masses on the two sides. Telescoping and contraction give \(T\beta\) for \(T\) successive such kernels, including a state-independent random schedule. Inside the phase, flipping the connected minority component containing any named site gives minority probability at most \(\zeta/(1-\Delta^2\zeta)<1/32\), by the expansion and rooted connected-set count from IS-PHASE. Hence a target started with zero selectors has \(\Pr(t_v=1)\le1/32+T\beta\) for **each** \(v\). From all one selectors the lower comparison gives \(\Pr(t_v=0)\le1/32+T\beta\). The initial nonselector bits may be fixed arbitrarily on each branch.

Use a fair initial choice of the two homogeneous selector words, with all other Boolean values specified, for instance all zero. The initialization is independent of satisfiability. If physical spins are wanted at initialization or readout, their exact conditional law on the one-dimensional ring can be sampled by transfer matrices: sample an initial ternary value with the diagonal product weights and complete the chain with conditional messages. The integer bit lengths are polynomial in the printed chain, and rational draws take polynomial expected bit time. Thus even granting an exact physical refresh at observation, the zero probability of the named spin is within \(g(1/32+T\beta)+1/(64W)\) of \(p_0-g/2\), where \(g=2/(3W)\), \(W=1024\). Its stationary value on every YES or NO input is at distance at least \(7g/16-1/(64W)\) from that midpoint. For \(T\beta\le1/32\) the resulting error exceeds \(1/(8W)\). In particular registering only the original named observable still sees an exponential relaxation time from this explicit start.

The comparison schedule is independent of the observed states. It charges the number of resampled *selector vertices*, even if the remaining block can solve arbitrary computations on the nonselector bits. The slower phase on these instances has exponentially small stationary mass, so a polynomially warm law cannot put constant weight there. The explicit blind initialization here has no such warmth hypothesis.

## SD-WITNESS. Allowing the entire logical selector in a move

Fix \(0<\varepsilon<1\) and put \(\delta=\varepsilon/4\). To a bounded-gap PCP formula with \(m\ge16\) clauses add \(k=\lceil 8m/\delta\rceil\) private variables \(w_j\), each with its own positive unit clause. This preserves satisfiability and an absolute soundness gap \(\gamma m/(m+k)\) for fixed \(\varepsilon\). Apply the same IS compiler to this augmented source, padding each unit by literal repetition in its guard. The resulting selector count \(N\) satisfies \(N\le16(m+k)\le18k\). Use the original fixed-constant selection rule with the new gap, taking \(\lambda\) small enough also that \(5^{18}\lambda^{\delta/2}\le1/10\). All constants may depend on \(\varepsilon\) and the original PCP constants. Physical fields and individual edge weights are unchanged, degrees remain bounded, and the unpinned single ring retains its constant named SAT gap.

There are two explicitly samplable starts. At the passive start take the all-zero Boolean word. At the active start set all selectors and all added \(w\)'s to one, all **old** source bits to zero, all private clause gates to their correct values, and choose the reward bits independently fair. At either start sample the full ternary ring conditional on the Boolean values. Each start is \(\pi\) conditioned on the corresponding Boolean cylinder \(C_b\): the active reward clauses are identically true when every selector is one, so no physical factor depends on the reward bits. In the normalization dropping common factors, their masses satisfy
\[
               Z(C_0)\ge b_-^M,\qquad Z(C_1)\ge b_-^M\,2^N\lambda^m .
\]
Only the old \(m\) clauses can fail at the specified active word. These lower bounds require no satisfying assignment or advice.

Define \(D_b=\#\{j:w_j\ne b\}\) and let \(E\) be the event \(D_b\ge\delta k\) for \(b\) the current selector majority. Its mass obeys
\[
       Z(E)\le 2 b_+^M (1+\zeta)^N 2^{2N}\lambda^{\delta k}.
\]
Indeed at fixed nonselector bits, comparing the selector configurations of majority \(b\) to their homogeneous \(b\) version costs a total factor at most \((1+\zeta)^N\) by IS-PHASE. In the homogeneous configuration each monitor bit different from \(b=0\) violates its own passive pin, and each bit different from \(b=1\) fails its positive unit clause or its local gate, even with an arbitrary auxiliary. The violations are distinct across monitor bits. There are at most \(2^{2N}\) nonselector assignments and two phases. Since \(\rho^M\le1.01^N,\ m\le\delta k/8\), both explicit starting cylinders satisfy
\[
               \pi(E)/\pi(C_b)\le2\,5^{18k}\lambda^{\delta k/2}\le2\,10^{-k}.
\]
In particular this prices the possibly small mass of the specified initial assignment.

Consider any sequence of kernels individually preserving \(\pi\) such that each transition changes at most \((1-\varepsilon)k\) of the added \(w\)-bits. All \(N\) selectors, all old source and auxiliary bits, every reward bit and the entire ternary ring can move simultaneously. For either specified start, the distribution at any step has density relative to \(\pi\) at most \(1/\pi(C_b)\), by invariance and positivity. Therefore the probability of visiting \(E\) by time \(T\) is at most \(2(T+1)10^{-k}\). Outside \(E\) the monitor word lies within \(\delta k\) of its homogeneous selector majority. The two such neighborhoods are separated by more than \((1-\varepsilon)k\) bits, since \(1-2\delta>1-\varepsilon\). Starting from \(C_b\), outside a trajectory that visits \(E\) the selector majority stays \(b\) indefinitely. This argument applies also to nonreversible kernels and to state-dependent transition rules whose overall kernel preserves \(\pi\).

One can grant a final exact Gibbs update of **all selectors and all ternary spins together**, conditional on the nonselector Boolean variables. This update changes zero monitor bits, so the majority conclusion also applies after it. For every fixed nonselector boundary the IS-PHASE minority-component injection gives probability below \(1/32\) that \(t_v\) disagrees with its majority, conditional on either majority. This claim is pointwise in the nonselector bits and hence holds after the final refresh from any distribution. The named physical probe conditional on the resulting Boolean state differs from \(p_{t_v}\) by at most \(1/(64W)\). Consequently the fair mixture of the two explicit starts retains named probability within
\[
      g\,(1/32+2(T+2)10^{-k})+1/(64W)
\]
of the midpoint. Its error relative to the actual stationary marginal exceeds \(1/(8W)\) for exponential time on every YES and NO in this SAT-preserving family. A procedure allowed to recognize and jointly resample all of the specified positive-unit source coordinates can escape this particular support bound. The result charges a second set of logical variables after making the full selector update free; it does not lower-bound unrestricted global sampling.

## SD-SAMPLE. Exact full sampling from the two homogeneous sectors

There is a positive global update if the two-sector **joint** source law can be sampled and the compiler pays for strong enough coupling and bridge isolation. Write \(V_b(x)\) for the work energy with all selectors \(b\), and \(H=\sum_{b,x}\lambda^{V_b(x)}\). No value of \(H\) is needed. Take a positive rational lower bound \(h_0\le h\) on expansion, choose \(J\) with \(Jh_0-B>0\) and \(Jh_0\) integral, and put \(q=\lambda^{Jh_0-B}\). Assume an independent oracle for
\[
           \Pr[b,x]=\lambda^{V_b(x)}/H.
\]
This is a single mixture oracle; separate conditional samplers with unknown relative branch masses would not supply it.

1. Draw \(b,x\) from this law. Select each vertex in \(S\) independently with probability \(q/(1+q)\), and flip those selectors from homogeneous \(b\). Reject if \(b\) is not the resulting word's canonical majority.
2. For the resulting \(t\), accept with probability
\[
  \frac{\lambda^{J|\partial t|+V_{\rm work}(t,x)}U(t,x)}
       {b_+^M\,\lambda^{V_b(x)}q^{|S|}} .
\]
The ideal Peierls comparison at fixed \(x\) and \(U\le b_+^M\) give a valid probability. Compute \(U(t,x)\) by ordinary ring transfer and the known positive isolated normalizers. On acceptance, sample the full ternary ring conditional on \(t,x\).

Every Boolean target word has one proposal via its canonical majority. Its unconditional one-trial mass after acceptance is precisely its unnormalized full weight divided by \(H b_+^M(1+q)^N\). Homogeneous words alone contribute at least \(b_-^M H\) to the full partition. Thus the expected number of trials is at most \(\rho^M(1+q)^N\). Conversely, from an independent full Gibbs draw keep a homogeneous selector word \(b^N,x\) with probability \(b_-^M/U(b^N,x)\), and restart otherwise. The kept law is the desired joint oracle. Its one-trial success probability is \(b_-^M H/Z_{\rm full}\), at least \(1/[\rho^M(1+q)^N]\) by the same global upper envelope. All auxiliary probabilities have polynomial bit length in the printed instance; rational Bernoulli tests can be made exactly with fair bits and polynomial expected cost.

Hence the sampling equivalence has constant expected overhead when \(Nq+MW^{-K}=O(1)\) and polynomial overhead when this sum is \(O(\log L)\) in the printed length. The stronger-coupling IS-WIDTH chart satisfies the first condition with a constant adjustment to \(J\) using \(h_0\). From a supplied source width-\(w\) decomposition, compute both \(Z_b\), draw the branch according to its exact normalized mass, sum-product sample the source word, and complete the private auxiliaries by their local conditional laws. This supplies the mixture oracle in \(2^{w+1}\operatorname{poly}(L)\) expected bit time. The resulting update is an independent **exact** sample on the full, strictly positive physical ring, including the minority configurations and ternary sites. It reaches stationarity in one global update from any start and covers tied branch masses. At logarithmic source width the cost is polynomial although the physical graph contains an expander. This algorithm changes the coupling regime relative to the fixed-occurrence hardness construction. On an arbitrary source it isolates the missing branch-mixture operation and charges the cost of providing it. Independently, the positive polymer expansion gives an efficient joint selector and ternary heat bath at fixed strengths when the remaining source boundary is fixed, and a full sampler for bounded-component sources. [Fixed-strength sampler](positive-selector-polymers.md)

The checker compares 708 conditional probabilities of increasing events for exact block distributions on a finite physical ring and verifies 2,728 violation charges across the private unit padding. The two rejection rules recover all 16 full and four homogeneous masses in a separate rational example. [Checker](../experiments/selector_dynamics_after_collapse.py)
