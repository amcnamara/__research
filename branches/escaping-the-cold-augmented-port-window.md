# Escaping the cold endpoint of the physical port window

Start the single augmented ternary ring in its exact conditional at the all-zero window endpoint. This fixes every padding bit to zero and gives each outside first-copy port its common endpoint value. All old selectors, both sets of centers, the entire second-copy port array and the private variables have their physical conditional law. Write \(M=\lceil\sqrt K\rceil^2\) for the padded window size, \(K\) for the number of real window ports and \(\pi\) for the *unconditioned* augmented law.

Let \(Q_1,\ldots,Q_T\) be any prescribed sequence of \(\pi\)-invariant transitions, each changing at most \(\lfloor17M/18\rfloor\) window-expander bits per step. Each transition can change every other physical coordinate. At every original admissible fixed strength, on every legal original ring order and for all sufficiently large proper doubled inputs,
\[
 \Pr\{\text{at least half the window bits are one by time }T\}
       \le (T+1)2^{-\kappa M/16384},\qquad
 \kappa=\log_2(1/\lambda)\ge21504.                                      \tag{1}
\]
The bound counts the padding in the jump budget. Its consequence for the real ports alone changes that budget by at most \(M-K=O(\sqrt K)\). At printed equality multiplicity \(J\ge13\), the same bound holds for jumps of \(\lfloor34M/35\rfloor\). The fractions give sufficient obstructions. On YES the stationary probability of strict one majority is at least \(1-4\,2^{-\kappa K/64}\) with ties assigned to zero. Thus a proposal \(Q\) returned from any of these first \(T\) steps, even at a data-dependent stopping time, costs
\[
 \sum_z\frac{\pi(z)^2}{Q(z)}
 \ \ge\ \frac{(1-4\,2^{-\kappa K/64})^2}{T+1}\,2^{\kappa M/16384}.
\]
This follows by Cauchy–Schwarz on strict one majority. An independent random choice of the transition schedule also satisfies (1). A state-dependent rule is covered when the resulting transition is itself invariant. [Fixed-strength endpoint ring](a-fixed-strength-port-readout-from-the-two-window-endpoints.md)

## Paying for a shell from the cold endpoint

Let \(E_0,E_1\) denote the two exact uniform window events with all outside pins correct, and \(W_0,W_1\) their unnormalized masses. Write \(m\) for the old proper ternary clause count, \(n\le3m\) for its nonisolated variables, \(s=7m\) for incidence clauses per copy, \(L=3m\) for first-copy ports, and \(N\ge2(n+10m)\) for original selectors. The square selector pool gives \(N\le28m\) for all large inputs. The endpoint constructor gives \(N\le\kappa K/3\). At the hot grouped mask \(p_K\) the minimum first-copy loss \(v_+\) equals its count of false old tests. With \(w_0=|p_0|\), put \(e_+=w_0+K-v_+\). Then \(0\le e_+<2d\) where \(d\) is the fixed old occurrence bound. [Printed mask constructor and endpoint excess](a-short-window-of-native-port-queries.md)

Fix the \(M\) window values and all outside port values. Let \(j\) be the number of window ones, \(i\) the number of real window ones, \(D\) the outside errors and \(o=|D|\). Let \(c\) count crossing expander edges with multiplicity. The old mask is \(x\). The hot grouped mask differs on \(K-i+o\) real ports. Each changed port can repair at most one of its false old clauses, so the number \(f(x)\) of currently false old clauses obeys
\[
              f(x)\ge w_0+i-e_+-o.                                      \tag{2}
\]
All disagreements with a center contribute additional nonnegative loss. This one-clause repair bound uses the coherence of the hot endpoint.

Let \(A(x)\) be the original active-majority mass and \(B\) the compiler's common scale including its lower old-bridge bound. We have
\[
                     A(x)\le B\,2^{75N/64}\lambda^{f(x)}.                \tag{3}
\]
To see this, compare every original selector minority to homogeneous active at its fixed nonselector Boolean word. Their sum costs at most \((1+\zeta)^N\), \(\zeta\le1/6400\). The old physical bridges cost at most \((\rho^{D_0})^N\le1.01^N\) above \(B\). Homogeneous active rewards contribute \(2^N\). A true work clause sums over its private gate to at most \(1+\lambda\), and a false one to \(2\lambda\). Keep the first copy's false old tests and both copies' incidence disagreements. For a fixed first array and a center of degree \(d_v\ge1\), the sum of the remaining disagreement factors over its two center values is at most \(1+(2\lambda)^{d_v}\le1+2\lambda\). Indeed \(t^a+t^{d_v-a}\le1+t^{d_v}\) at \(t=2\lambda\). In the second copy first choose its \(n\) centers and then sum each of its \(L\) port disagreements. Dropping the second old-clause penalties gives the explicit upper prefactor
\[
 [1.01(1+\zeta)]^N\,2^{N+n+m}(1+\lambda)^{2s}(1+2\lambda)^{n+L}.
\]
Here \(2^{f(x)}\le2^m\), \(2s,n+L\le N\) and \(n+m\le2N/13\). At \(\lambda\le2^{-32}\) the product \(1.01(1+1/6400)(1+\lambda)(1+2\lambda)\) raised to 832 is smaller than \(2^{15}\). This proves (3), since \(1+2/13+15/832=75/64\). [Native gate sums](passive-sampling-on-the-packet-ordered-complete-image.md) · [Pointwise selector and old-bridge comparison](interior-selector-marginal.md)

Write \(W_A,W_P\) for the two original-majority contributions at the specified new word. The two connections at the actual splice can change a comparison by at most \(\rho^3<2\). The original cold mass is at least \(B\lambda^{w_0}\). The new segment ratio relative to zero is at most \((2F)^i(2\lambda)^{Jc+3o}\) with \(F\le2^{15\kappa/16}\). Combining (2) and (3) gives
\[
 \frac{W_A}{W_0}\le\rho^3\,2^{75N/64+\kappa e_+}
        (2F\lambda)^i (2\lambda)^{Jc}(8\lambda^2)^o.                   \tag{4}
\]
In the old passive sector the one-port odds lie in \([\lambda/3,3\lambda]\) after every assignment of the other first ports. Turning on \(i\) ports and changing the \(o\) outside ports therefore gives
\[
 \frac{W_P}{W_0}\le\rho^3(6\lambda^{1/16})^i
                      (2\lambda)^{Jc}(24\lambda^2)^o.                  \tag{5}
\]
These estimates use only pointwise comparisons of the old and new endpoints of the cut connector. Both original majority restrictions and all old free correlations survive integration. [Physical splice and field ratios](a-fixed-strength-port-readout-from-the-two-window-endpoints.md#placing-the-additional-controls-on-the-original-ternary-ring)

Take \(\alpha=1/16384\), and define the shell by \(\alpha M\le j\le(17/18+\alpha)M\). For its lower half \(j\le M/2\), the ordinary old port odds give \(Z(x)/Z(p_0)\le\lambda^{-2(i+o)}\). The expansion gives \(Jc\ge6j\). Consequently the *total* ratio at this word is at most
\[
     \rho^3\,2^{-(49\kappa/16-7)j}(8\lambda)^o
       \le \rho^3\,2^{-3\kappa\alpha M}(8\lambda)^o.                    \tag{6}
\]
On the upper half put \(q=M-j\), so \(i\ge K-q\), \(Jc\ge6q\), and \(q/M\ge1/18-\alpha\). Apart from \(\rho^3(8\lambda^2)^o\), the base-two log of (4) is at most
\[
   \kappa e_+ +(21\kappa/64+1)K-(95\kappa/16-5)q.                     \tag{7}
\]
For large inputs \(e_+\le\alpha M\). With \(K\le M\), the exponent in (7) is at most \(-\kappa M/1024\). The rational check is
\[
 (95/16-5/21504)(1/18-\alpha)-21/64-1/21504-\alpha>1/1024 .
\]
The passive factor \((2\lambda)^{6q}\) alone supplies a larger decay. There are at most \(2^M\) window words and the sum over \(D\) costs at most \((1+8\lambda)^L\le2^{\kappa M/65536}\). Thus the entire shell divided by \(W_0\) is at most \(2^{-\kappa\alpha M}\) for all large inputs, since \(3\alpha-1/21504-1/65536>\alpha\).

The centered-indicator spectral estimate gives \(c\ge(8-5\sqrt2)q(1-q/M)\) on the printed Margulis–Gabber–Galil graph. Loops have zero boundary cost. For \(J\ge13\) extend the shell to \((34/35+\alpha)M\). Use (6) on the lower half again. In (4) the required upper-half margin for \(x=q/M\) is at least
\[
 (1-1/\kappa)\,13(37/40)x(1-x)
       -(1/16-1/\kappa)x-21/64-1/\kappa-\alpha .
\]
It exceeds \(1/1024\) at both \(1/35-\alpha\) and \(1/2\) for \(\kappa\ge21504\). Concavity gives the bound throughout that interval. Equation (5) also decays there. [Formalized spectrum of the printed graph](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

The initial law satisfies \(\mu_0\le\pi/\pi(E_0)\) pointwise. Multiplying by each nonnegative invariant kernel propagates this domination. A first exit from \(j<\alpha M\) must land in the shell under the specified Hamming cap, even if the exit crosses the majority threshold in a single step. A union bound through time \(T\) proves (1). This argument compares the shell with the starting endpoint itself and applies at exponentially small \(\pi(E_0)\).

## An exact draw at the cold endpoint

Use the legal proper frontend with old occurrence at most eight and the elementary packet ordering on the augmented ring. This contains a complete gap-SAT reduction. The cold pinned old mask can have many ones. Its certificate is the grouped deficit \(v(p_0)-w_0\ge b\) with \(\kappa b\ge6N\). The original active to passive ratio there is at most \(4.1^N2^{-6N}\). The added segment is fixed at \(E_0\), including padding. Applying the pointwise splice to both original sectors gives \(\pi(A\mid E_0)\le 2^{1-3N}\). [Augmented packet construction and its degree bounds](passive-and-no-sampling-on-the-augmented-port-window.md)

In the original-passive, zero-window chart disable every site pinned by \(E_0\). The reference keeps the correct outside ones. Relative to this reference the remaining component weights are the same pinned activities as in the augmented chart, the host degree is at most 64, and rejection uses the original selector majority alone. An exact coupled gas draw followed by the ordinary cyclic transfer therefore samples the passive conditional at these pins. Toss a coin of probability \(2^{1-3N}\) before doing any exhaustive work. On heads sum the two pinned original-majority contributions and select active with probability \(\pi(A\mid E_0)/2^{1-3N}\). If selected, make an exact active conditional draw. All remaining outcomes return the exact passive draw. The free old raw and selector bits can be enumerated in at most \(2^{2N}\) passes of polynomial cost, summing private gates, rewards and ternary spins by transfer. The expected bit cost is polynomial on both promises. The implementation expands every original and new length-\(K_{\rm sp}\) spacer into individual edges before drawing its colors, including the original shifted demand. [Rare-sector identity](exact-completion-at-a-cold-port-anchor.md) · [Sampler and finite controls](../experiments/augmented_window_cold_escape.py)

There is also a direct extension to arbitrary order inside the new segment whenever the original pinned sampler is available. Draw the original full residual at \(p_0\) by its passive sampler and rare-sector rescue, then delete the interior of the ordinary connector with ends \(v,u\). Independently draw the new open segment at its fixed controls with free endpoints \(s,t\), including its internal spacers. Accept the product draw with probability
\[
    \frac{b_-}{b_+^2}\frac{B(v,s)B(t,u)}{B(v,u)}\in[\rho^{-3},1].
\]
On acceptance sample the two new boundary connector interiors at their endpoints by conditional transfer. On rejection redraw both pieces. The accepted density has exactly the two inserted bridge factors in place of the old one. All surviving old connector interiors keep their original conditional values.

## Two full-window transitions and the second-copy witness

Both transitions below fix states outside \(E_0\cup E_1\). The first holds every other raw bit and every original selector fixed. Propose the opposite endpoint, compute its mass divided by the current mass at that fixed exterior by a cyclic transfer over the private gates, rewards and all ternary spins, and accept with probability the smaller of one and the ratio. On acceptance draw those private coordinates conditionally by transfer. This is an exact invariant update executable in polynomial bit time on every input, with expected polynomial time for the rational random choices. Its cold-start acceptance is at most
\[
         2^{1-3N}+\rho^3(6\lambda^{1/16})^K.                            \tag{8}
\]
Indeed the total accepted flow from \(E_0\) in original active majority is at most its starting active mass. In passive majority it is at most the destination passive mass by detailed balance. Equation (5) bounds that destination at \(i=K,c=o=0\). The fully microscopic flip holding even the private coordinates fixed has the same flow bound.

The second transition sums *all* free residual coordinates. Propose \(E_{1-b}\) at \(E_b\), accept with \(\min(1,W_{1-b}/W_b)\), and on acceptance draw the full physical conditional at the destination. Off-diagonal flow between two individual atoms is symmetric by the identity \(W_0\min(1,W_1/W_0)=W_1\min(1,W_0/W_1)\). On every sufficiently large YES the upward acceptance is exactly one, since \(W_1/W_0\ge\rho^{-3}2^{\kappa K/32}>1\). On NO that same ratio is at most \(\rho^3 2^{-\kappa K/32}\). A supplied YES promise thus fixes the upward **acceptance decision**. A constant-relative estimate of the ratio on both promises would itself decide SAT. Streaming enumeration implements the whole kernel exactly in exponential worst-case time. An efficient all-YES physical update would also have to produce a passing second-copy word.

This last qualification applies even to trajectories with biased entrance laws. Let \(H\) be the event that the second-copy centers fail at least \(gs/2\) old tests, where \(g\) is the incidence NO gap. This entails at least \(gs/2\) failed second-copy incidence clauses. The original active bound restricted to \(H\) is \(B\,4.1^N\lambda^{f(x)+gs/2}\). Thus the active part of (4) for \(H\) can use \(4.1^N2^{-\kappa gs/2}\) in place of \(2^{75N/64}\). For all large proper inputs \(\kappa gs/2\ge12N\) by \(\kappa g\ge96\), \(s=7m\), \(N\le28m\). Also \(\kappa e_+\le N\). On \(j\ge M/2\) there are \(i\ge K-M/2\ge K/3\) real ones for large \(K\). Sum (5) from this side by the missing set of size \(q\), with \(Jc\ge6q\). The two defect sums cost at most \((1+(2\lambda)^6)^M(1+24\lambda^2)^L\). Their base-two log is at most both \(N/16\) and \(\kappa K/1024\), using \(M\le4K\le4N\) and \(L\le N\le\kappa K/3\). Since \(6\lambda^{1/16}\le2^{-\kappa/32}\), for all sufficiently large inputs
\[
    \frac{W(H,\ j\ge M/2)}{W_0}
              \le 2^{-\kappa K/128}+2^{-8N}.                            \tag{9}
\]
The same domination argument bounds a bad majority visit through time \(T\) by \(T+1\) times (9), for **any** window jump size. The static free-copy verifier also applies after a genuine equilibrium draw. [Second-copy loss on the full augmented ring](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

Consequently, an efficient invariant trajectory giving an inverse-polynomial chance of majority escape on every YES in polynomially many steps would produce a verifiable word with inverse-polynomial probability from the executable cold start. Test its second-copy centers against \(gs/2\) when it first reaches majority. Every NO word fails this test. Polynomially many bounded-time trials amplify the success probability, with polynomial truncation also sufficient for a known expected-polynomial time bound. A uniform quantum realization with these output laws would put SAT in BQP, and under the external premise \(P=\mathrm{BQP}\) this would give \(P=NP\). Constructing that realization on every YES remains open.

Run the exact-arithmetic checker with the following command.

    python3 -B experiments/augmented_window_cold_escape.py
