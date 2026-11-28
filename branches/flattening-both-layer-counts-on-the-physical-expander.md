# Flattening both bipartite layer counts can leave an exponential hitting time

The degree-nine signed Margulis double has \(n=2h\) raw sites, \(h\) in each layer, and \(m=9n\) ordinary clauses. Each equal-endpoint edge causes one failure \(f\). The two layer-indicator words are perfect. Grant the exact full physical raw weights \(W(x)\) and normalizers \(Z_{\ell,r}\) at all pairs of layer occupancies. Write
\[
 \nu(x)=\frac{W(x)}{(h+1)^2 Z_{\ell(x),r(x)}} .
\]
There are compiler-permitted fixed strengths and legal layouts on which **every prescribed sequence of single-bit \(\nu\)-invariant kernels** started at zero satisfies, for sufficiently large \(n\),
\[
 \Pr_0\{\exists t\le T:\ f(X_t)<9n/20\}
       \ \le\ (T+1)e^{-c_a1024^{-2K}n}.                         \tag{1}
\]
This includes a walk free to use the entire count grid and a Metropolis walk confined to \(r=0\). It rules out polynomial-time hitting for any fixed native tolerance \(0<\xi\le1/10\) with passing test \(f<\xi m/2\). For larger tolerances (1) still gives an exponential **full physical importance cost** for any reported visited word, by the passing-mass calculation below. Equilibrium \(\nu\) with exact physical conditional completion has moment at most \((h+1)^2\).

Take any originally allowed fixed body repetition \(a\). Choose sufficiently large **fixed** selector coupling \(J\), and for example \(K=\lceil\log_{1024}(10^8(a+1)J)\rceil\). The layout construction below samples a suitable one with probability tending to one as \(n\) grows. The conclusion concerns this range of strengths and layouts. [Original signed source and loss](passive-escape-on-a-signed-expander.md#a-regular-bipartite-source-with-an-exact-loss-profile) · [Flattening the total raw weight](flat-hamming-weights-on-the-physical-expander.md)

## A residual preference that only the passive chart sees

Mark exactly \(h/2\) raw sites in each layer, uniformly and independently across the two layers. The original side length is divisible by four, so \(h\) is even. Use any legal disjoint selector-slot assignment. In the physical order keep two repetitions of each marked raw pin \(t_i\lor\neg x_i\) together. All other non-equality private edges, including all rewards and guards, are single units. After each unit insert at least \(\lfloor J/2\rfloor\) existing selector-equality private edges, distributing any remaining equality edges among these runs. Finish with the probe and its exceptional connector. With \(N=\lceil\sqrt{10n}\rceil^2\), the non-equality edges number at most \(a(n+5m+N)\le57an\) for large \(n\). The selector graph has at least \(2N\) nonloop edges with multiplicities, hence at least \(4aJN\ge40aJn\) equality edges available. All these buffers are true in both homogeneous selector sectors. No clauses or edges are added. [Compiler](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector) · [Selector degree count](sign-queries-on-the-fixed-physical-path.md#summing-the-two-charts-with-a-quadratic-minority-correction)

Put \(s=1024^{-K}\). Between units replace each normalized true run by its positive Perron projector. Write \(v\) for the resulting false/true scalar ratio for an ordinary body clause and \(\kappa\) for the extra multiplier for the marked pair of false pin repetitions. For the literal 341/342 matrices \(v\to\lambda\), the original body penalty, and \(\kappa-1=\Theta(s)>0\). Specifically, if \(F\) is the false transfer, \(u\) the positive normalized direction of the true transfer in the two-dimensional representation and \(\Lambda\) its top eigenvalue, then \(v=(u^\mathsf T F u/\Lambda)^a\) and \(\kappa=(u^\mathsf T F^2u)/(u^\mathsf T Fu)^2\). The true pair contributes its ordinary scalar weight. [Exact transfer and sign of the excess](three-rates-in-a-physical-xor-block.md#an-existing-tail-clause-records-the-parent-pair)

Let \(j=\ell+r\), let \(M\) count marked raw ones, let \(e=9n/2\), and put \(D(v)=(1+v)(1+v^2)\), \(z=2v/(1+v^2)\). Up to one common scale the passive and active scalar weights are respectively
\[
       P(x)=(1+v)^N D(v)^e v^j\kappa^M,\qquad
       H(x)=2^N D(v)^e z^{f(x)}.                                \tag{2}
\]
In the passive sector a marked pin fails exactly at a marked one. In the active sector every raw pin is true. For each source edge the complementary padded implications have the same passive gate factor \(D(v)\), while active gates add \(z\) just for an equal-endpoint edge. The reward factors are \((1+v)^N\) and \(2^N\). In particular the active law on a fixed count cell is independent of the marks. [Exact complementary gate factors](flat-hamming-weights-on-the-physical-expander.md#resolving-the-variation-inside-a-passive-shell)

There are layout constants \(U>0,C=O_{a,J,K}(1)\) with
\[
 e^{-\epsilon_J n-C}(P+H)\le W/U\le e^{\epsilon_J n+C}(P+H),
 \qquad \epsilon_J=O_a(2^{-J/2}+\lambda^{Jh_0-5}),              \tag{3}
\]
uniformly over the marks and words. Here \(h_0\) is the fixed selector expansion. In either homogeneous sector an intervening normalized true run of length \(d\) is bounded entrywise by \(1\pm O(2^{-d})\) times its projector, uniformly for small \(s\). Multiplying these inequalities over \(O_a(n)\) runs and summing the nonnegative gate and reward weights gives (2) up to the first error in (3). The probe with its exceptional connector costs fixed positive factors. At each fixed nonselector word, minority deletion bounds the mass of a given majority by \(1\) to \((1+2\lambda^{Jh_0-5})^N\) times its homogeneous mass. Summing within each raw atom includes both majorities and gives (3). The common scale uses the same number of true letter factors in the two charts. [Entrywise buffers and finite probe](three-rates-in-a-physical-xor-block.md#what-it-costs-to-retain-the-actual-selectors-and-ternary-ring) · [Pointwise minority estimate](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

## Two different conditional laws of the marked count

Use \(\beta=1/64\) and define
\[
 B=\min(\ell,h-\ell)+\min(r,h-r),\quad E=M-j/2,\quad
 b=\frac{\kappa-1}{2(\kappa+1)},\quad \delta=\beta b/16 .
\]
Thus \(B\) is the count-grid distance to its nearest corner. For **every** marking and every fixed count cell with \(B\ge\beta n\), the passive conditional in (2) satisfies
\[
             P_{\ell,r}(E\le2\delta n)\le2e^{-16\delta^2 n}.      \tag{4}
\]
Within each layer pair marked sites with unmarked sites by any bijection. Under a uniform count-cell word let \(U_1\) be the combined number of these pairs with different bits. At count \(j_i\) in one layer the mean number of mixed pairs is \(j_i(h-j_i)/(h-1)\ge\min(j_i,h-j_i)/2\). Generate the two layers by permuting their bits independently. A transposition changes \(U_1\) by at most two. In the sequential permutation exposure, the conditional means for any two next entries differ by at most two by swap coupling. The bounded-range martingale tail bound therefore gives \(\Pr(U_1<B/4)\le\exp[-B^2/(32n)]\).

Conditional on the pair types, the \(U_1\) mixed orientations are independent fair coins. The passive tilt is \(\exp[(\log\kappa)E]\) times a cell constant. After orientations are summed it biases \(U_1\) by the increasing factor \(\cosh[(\log\kappa)/2]^{U_1}\), so the same lower-tail estimate holds. Given the types, each mixed pair now puts its one on the marked site with probability \(\kappa/(1+\kappa)\). Its mean contribution to \(E\) is \(b\). If \(U_1\ge\beta n/4\) the mean is at least \(4\delta n\), and \(U_1\le n/2\). The independent-coin bound gives \(\Pr(E\le2\delta n\mid\text{types})\le e^{-16\delta^2 n}\). These estimates give (4).

For a fixed word and **random** marks, \(E\) has mean zero. In independent permutations choosing the half marked in each layer, a transposition changes \(M\) by at most one, hence \(\Pr_{\rm marks}(E\ge\delta n)\le e^{-2\delta^2 n}\). Averaging this bound over the mark-independent \(H_{\ell,r}\), applying Markov's inequality and taking a union over the count grid show that, with marking probability at least \(1-(h+1)^2e^{-\delta^2 n}\),
\[
            H_{\ell,r}(E\ge\delta n)\ \le\ e^{-\delta^2 n}
            \quad\text{simultaneously for all cells}.             \tag{5}
\]
Fix any such marking. This is a randomized polynomial-time construction of a legal layout with the stated probability of success.

## A cut for paths on the entire count grid

For large \(J\), \(v\le2^{-95}\) and \(1<\kappa\le2\). Near a corner with equal layer bits, \(B\le2\beta n\) implies \(f\ge9n/2-9B>4n\). Since \(j\le n\), (2) gives \(H/P\le 2^{N+f}v^{f-j}<e^{-3n}\). Near either mixed corner, \(B\le2\beta n\) implies \(f\le9B\le j\) because \(j\ge n/2-B\). At **any** word with \(f\le j\),
\[
       P/H\le[(1+v)/2]^N\,\kappa^M<e^{-3n}
\]
using \(z\ge v\), \(N\ge10n\), \(M\le n/2\). At a word in \(A_*=\{f<9n/20\}\), one has \(f<j\), since \(f\ge9n/2-9j\).

The following events have combined conditional probability \(O(e^{-\delta^2 n})\) in every count cell under \(P+H\).

* \(B\ge\beta n\) and \(\delta n\le E\le2\delta n\). Both (4) and (5) apply.
* \(\beta n\le B\le2\beta n\), the nearest corner has equal layer bits and \(E\le2\delta n\). The active contribution is negligible compared with the passive one, and (4) applies.
* \(\beta n\le B\le2\beta n\), the nearest corner is mixed and \(E\ge\delta n\). The passive contribution is negligible and (5) applies.
* \(B\ge\beta n\), \(x\in A_*\) and \(E\ge\delta n\). The passive contribution on these words is bounded pointwise by its active counterpart times \(e^{-3n}\), and (5) bounds the active probability.

Every path from zero to \(A_*\) with steps changing at most \(\lfloor\delta n\rfloor\) raw bits hits this union. To see this, initially the nearest corner is equal. As long as \(B<3\beta n/2\), a step of this size cannot move between two distinct corner neighborhoods. Exiting the equal neighborhood at \(3\beta n/2\) requires entering the band \([\beta n,2\beta n]\) still near that same corner. In the absence of the second event this entry has \(E>2\delta n\). Inside \(B\ge3\beta n/2\), a step changes \(E\) by at most \(\delta n/2\), so dropping below the high side must visit the first event. Entering a mixed corner neighborhood from the high side visits the third event at the crossing. Returning to an equal neighborhood permits the same argument again. A passing word cannot lie in the small equal neighborhood; in the high bulk it gives the fourth event.

Equation (3) inflates any conditional event probability within a count cell by at most \(e^{2\epsilon_J n+2C}\). At the displayed spacer choice \(s=\Theta_a(1/J)\), \(\delta=\Theta(s)\), while \(\epsilon_J\) decays exponentially in \(J\). Thus choose \(J\) fixed large enough that \(2\epsilon_J<\delta^2/4\). More generally the proof works for sufficiently large \(J\) and admissible \(K\le J\min\{(\log2)/2,h_0\log(1/\lambda)\}/(4\log1024)\). The cellwise bound averages under \(\nu\). Its zero atom is \(1/(h+1)^2\), so the starting point mass is dominated by \((h+1)^2\nu\), and each invariant step preserves domination. A union over times proves (1), absorbing the polynomial and fixed constants as \(n\) grows. The same bound holds for the stated larger step radius.

At the original separation strengths \(A_*\) has physical mass at least \(1-2^{1-8n}\) for large \(n\), regardless of which nominal tolerance is being scored. In the fixed-word chart upper bound, sum the passive term \(\lambda^j\) over all words and the active term \(2^N(2\lambda)^f\) over \(f\ge9n/20\), then divide by the homogeneous witness lower bound \(2^N\) in the same bridge units. The result is at most
\[
  2^{N/16}\big[(1+\lambda)^n/2^N+2^n(2\lambda)^{9n/20}\big]
       \le 2^{1-8n}
\]
using \(10n\le N\le11n\) and \(\lambda\le2^{-96}\). Event Cauchy–Schwarz gives every physical completion of any visited word full moment at least \((1-2^{1-8n})^2e^{c_a s^2 n}/(T+1)\). The equilibrium value with exact completion is \((h+1)^2\sum_{\ell,r}\pi_X(\ell,r)^2\), giving the claimed polynomial ceiling. [Full fixed-word comparison](passive-escape-on-a-signed-expander.md#the-shell-compared-with-the-starting-atom)

## The boundary strip and two positive controls

On \(r=0\) the loss is exactly \(9(h-\ell)\). For a specified strip walk, select up or down with probability \(1/2\), choose a uniform left bit of the appropriate value, and use Metropolis–Hastings for \(\nu\), reflecting an unavailable direction. Fix all off-strip states. This single-bit kernel preserves the exact flattened physical law. The negative bound applies even if raw scores as well as the cell normalizers are supplied for free. Along this strip, further conditioning each cell on **its** clause loss adds no information.

In the unmarked scalar control \(\kappa=1\), both terms in (2) are constant on each strip level. Then every valid proposal is accepted by \(\binom h\ell(h-\ell)=\binom h{\ell+1}(\ell+1)\). The reflected count walk takes exactly \(h(h+1)\) steps in expectation from zero to the perfect word. On the **actual** flattened law the two singleton cells at zero and that perfect word always have equal mass. Swapping just these two words and fixing all other states is an invariant, explicitly computable \(h\)-bit move that passes in one step on every layout.

The checker compares literal finite ternary rings with marked and separated pins in both homogeneous phases, exhausts the tilted orientation identities, and averages over every balanced marking of the side-two double. It verifies the strip detailed-balance and hitting equations and checks the crossing sets by searching the finite four-count graphs. [Exact controls](../experiments/two_flat_layer_counts.py)

    python3 -B experiments/two_flat_layer_counts.py
