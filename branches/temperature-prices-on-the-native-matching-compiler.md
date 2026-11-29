# How the matching readout weakens near infinite temperature

The finite three-channel matching compiler still gives an unconditioned SAT readout on both native printers when the per-clause factor \(t\) tends to one. Put \(\epsilon=1-t\), let \(G\) be the number of logical gates, and use \(L\) repetitions on each leg of each mediated interaction. The worst-case repetition count for drawing a valid matching with probability \(1-\delta\), for \(0<\delta\le1/4\), is
\[
          L=\Theta\big((G+\log(1/\delta))\epsilon^{-4}\big)
          \qquad(\epsilon\downarrow0).
\]
One reference group suffices. The lower bound already holds on uniquely satisfiable inputs with a known baseline matching and two additional marked lists. Inverse-polynomial verified passage still requires \(L=\Omega(G\epsilon^{-4})\) there. These are results for the specific three-channel compiler with uniform repetitions. [Fixed-strength construction](finite-native-penalties-for-intersecting-matching-errors.md)

## The two literal prices

At fixed native anchor let \(H_j\) be the private weight on three raw literals of which \(j\) are true, with the free closing pad divided out. For the four signs of one parity orbit the favored weight is \(O=H_1^3H_3\) and the other weight is \(E=H_0H_2^3\). The one-group reference odds are \(d=H_0H_1/(H_2H_3)\). Write \(r=E/O\), \(\lambda=-\log r\) and \(\nu=-\log d\), using natural logarithms. Throughout \(0<t<1\).

For truth \(i\) and private difference \(b\), take the literal factor \(T_i(b)\) of the actual printer. Its two bare values at \(i=0\) are \(3+t,\ t(2+t+t^2)\), and at \(i=1\) they are \(4,\ 2(1+t)\). Decoration multiplies the \(b=0,1\) entries by \(1+t,2\), respectively. Set \(S_i=T_i(0)+T_i(1)\), \(x_i=(T_i(0)-T_i(1))/S_i\), and \(c=(1-t)/(1+t)\). The closure factor is \(t\) on even private parity and \(1\) on odd parity. Summing it gives
\[
 H_j=\tfrac{1+t}{2} S_1^j S_0^{3-j}
              (1-c x_1^j x_0^{3-j}).
\]
The two polarizations are

| Printer | \(x_0\) | \(x_1\) |
| --- | --- | --- |
| Bare | \(\epsilon(t^2+2t+3)/[(1+t)(t^2+3)]\) | \(\epsilon/(3+t)\) |
| Decorated | \(\epsilon(2t^2+3t+3)/(3+8t+3t^2+2t^3)\) | \(0\) |

In both rows \(0\le x_1<x_0<1\). For the bare strict comparison, cross multiplication after removing \(\epsilon\) leaves \(4t^2+6t+6>0\). The third finite difference in \(j\) eliminates the separable factors. Expanding the remaining logarithm gives a positive series on the whole interval,
\[
 \lambda=\sum_{\ell\ge1}\frac{c^\ell}{\ell}(x_0^\ell-x_1^\ell)^3 .
\]
Here \(c=\epsilon/2+O(\epsilon^2)\), \(x_0-x_1=\epsilon/2+O(\epsilon^2)\), and each \(x_i=O(\epsilon)\). The first term gives \(\lambda=\epsilon^4/16+O(\epsilon^5)\). Expanding the displayed rational functions one further order gives \(13\epsilon^5/128\) on both printers. The higher series terms start at order eight. Also \(T_1(b)>T_0(b)\) for either value of \(b\), so \(H_0<H_1<H_2<H_3\). The reference price is strictly positive and equals \(4\log(S_1/S_0)+O(\epsilon^4)=3\epsilon+O(\epsilon^2)\). The checker obtains both coefficients directly from the histogram of failed *printed* clauses at each truth count. [Native private transfer](sat-loss-at-five-row-private-junctions.md) · [Literal series and mass checks](../experiments/check_temperature_prices_on_matching_collisions.py)

## Both reference orientations and the absolute mass

Use the connected sign-balanced compiler on \(G\) gates and \(v\le3G+1\) wire labels. Its \(s=1792G\) proper base rows lie on \(n=2(156G+v)\) raw sites of degree at most 32. There are \(P\) unordered intersecting row pairs, with \(P=\Theta(G)\). Each row meets at most 93 others. The linear lower bound also follows by counting the shared sites inside its four-row packets. Let \(D_0(x)\) count pairs of erroneous rows, whose literal truth parity is even, and \(D_1(x)\) count pairs of correct rows. The added reference \(w\) is a raw site. The printer still has its own common anchor. [Base geometry and exact fiber sizes](flat-native-weights-on-boolean-matching-explanations.md)

For a mediated four-bit parity the correct absolute weight after summing its mediator is \(A=O^{2L}(1+r^{2L})\). On the wrong parity multiply by
\[
       b_L=\frac{2r^L}{1+r^{2L}}=\operatorname{sech}(L\lambda).
\]
Exactly one of the three channels at each pair has wrong parity unless the pair contributes to \(D_w(x)\), in which case all three do. Thus \(u_L=b_L^2\) prices a collision. In particular \(-\log u_L=2\log\cosh(L\lambda)\), quadratic in \(L\lambda\) when this is small and \(2L\lambda-2\log2+o(1)\) when it tends to infinity. At fixed \(L\) the collision log price is asymptotic to \(L^2\epsilon^8/256\).

For \(B\ge1\) reference groups there are \(s'=s+24LP+4B\) ordinary input clauses to the native printer. With \(W(x)=\prod_{e} H_{j_e(x)}\) over base clauses, the full microscopic weight at \((x,w)\) after summing everything else is exactly
\[
   2^{s'+3}(A^3b_L)^P(H_1H_2^2H_3)^B\,W(x)d^{Bw}u_L^{D_w(x)}.
\]
The factors of two count the \(s'\) free closing pads, the anchor and the two free reference spectators. No private spin is fixed. All these factors are rational at rational \(t\).

On \(w=0,D_0=0\), each feasible list has \(2^{3G+v+1}\) raw words of histogram \(G(4,1332,12,444)\), and hence of the common base weight \(W_*=(H_0^4H_1^{1332}H_2^{12}H_3^{444})^G\). Complement every base raw bit to get \(\bar x\). Each truth count \(j\) becomes \(3-j\), so \(D_1(\bar x)=D_0(x)\). Complementation bijects the two legal orientations. On every legal \(x\) the reversed histogram gives \(W(\bar x)/W(x)=r^{440G}\). Consequently, putting
\[
 \begin{split}
 K_0&=2^{s'+3}(A^3 b_L)^P(H_1H_2^2H_3)^B W_*\,2^{3G+v+1},\\
 a&=d^B r^{440G},\qquad K_\pm=(1+a)K_0 ,
 \end{split}
\]
the union of legal orientations has exact absolute mass \(N K_\pm\) for \(N\) feasible lists. Conditional on this union the orientation-one odds are \(a\), independently of the decoded list. Complement the reported base word when \(w=1\) and test its errors. The decoded law in the union is exactly uniform over legal base words and lists. To report the *base* microscopic target after this transformation, draw its anchor fairly and draw each clause's native private variables from the finite conditional table for the resulting truth values. The unconditioned augmented partition above already integrates the actual private words of both orientations.

The known ordinary minimum remains \(LP+4G\) for any \(B\ge1\) once \(2L>4G\). A colliding pair adds at least \(2L\) above the unavoidable \(LP\). In the legal orientations the two base minima are \(4G\) at \(w=0\) and \(444G\) at \(w=1\), by the histograms, with a further \(B\) failures at \(w=1\). The baseline legal word and its minimum private extension are constructive. [Literal minimum extension](../experiments/native_collision_penalties.py)

## The necessary and sufficient size

Let \(M=2^n(H_3^{1348}/(H_0^4H_1^{1332}H_2^{12}))^G\). Since \(W(x)\le H_3^{1792G}\), the total *illegal* weight divided by \(K_\pm\) is at most \((1+d^B)M u_L\le8 M e^{-2L\lambda}\). This only uses one raw realization in the denominator. Hence
\[
                 N\ \le\ Z/K_\pm\ \le\ N+8M e^{-2L\lambda}.
\]
For \(\epsilon\) sufficiently small, \(\log M=O(G)\) uniformly. Taking \(2L\lambda\ge\log(8M/\delta)\) and \(2L>4G\) suffices for absolute error \(\delta\), for validity probability at least \(1-\delta\), and for the supplied ordinary optimum. With \(B=1\) and a single padding bit, the unconditional probability of a *verified* decoded mark is at least \((1-\delta)2/3\) on YES and exactly zero on NO. The event additionally requiring \(w=0\) still has YES probability at least \((1-\delta)/3\). The known \(K_\pm\) allows rounding the exact partition ratio to recover \(N\) as soon as \(\delta<1/2\). A constant relative estimate distinguishes \(N=1\) from \(N\ge3\). Rational integer budgets can be obtained using \(r^{\lceil1/(1-r)\rceil}<1/2\) and rational upper bounds for \(M\). All scoring factors have polynomial bit length in the explicit print and the input bit length of \(t\). [Rational budgets and normalization factors](../experiments/temperature_prices_on_matching_collisions.py)

For necessity take the satisfiable formula
\[
             (z)\ \land\ \bigwedge_{i=1}^m(\neg z\lor\neg x_i).
\]
It has one satisfying assignment. The guarded compiler with one padding bit has \(G=4m+7\) gates, one inactive baseline list and two marked active lists. Set the active flag to one and \(z=0\). All \(2^{m+1}\) choices of the \(x_i\) and padding violate precisely the gate forcing the unit clause's failure flag to zero. Reverse that one gate polarity to get valid words for a circuit of exactly the same scopes. On the actual signed input, only its exceptional group changes discrepancy at all four addresses in all four clones. A singleton becomes its three-address complement in each clone. Their three pairs per clone intersect at distinct sites, all remaining error scopes are disjoint from them, and no clean row changes. Thus \(D_0=12\). The four corner orbits in this group change from \(EO^3\) to \(E^3O\), giving weight \(r^2 W_*\) for each competitor. Different valuations have distinct discrepancies, since flipping these fixed right sides is an involution. Their raw fibers all have the legal kernel size. This is the same single-gate calculation as for the empty-clause guard, here on genuine YES inputs. [Gate compiler](boolean-gates-in-the-matching-errors-of-four-row-lifts.md) · [Four-clone calculation](finite-native-penalties-for-intersecting-matching-errors.md)

The odds of the illegal sector against *both* legal orientations therefore satisfy
\[
   \frac{Z_{\rm illegal}}{3K_\pm}\ \ge\
        \frac{2^{m+1}r^2 u_L^{12}}{3(1+a)}
       \ \ge\ \frac{2^m}{3}\exp[-(2+24L)\lambda].
\]
The second bound uses \(b_L\ge r^L\). Requiring the odds to be at most \(\delta/(1-\delta)\) proves the matching order for \(L\). Requiring only inverse-polynomial legal mass reduces the required numerator by \(O(\log G)\). In particular for \(\epsilon=G^{-\alpha}\), fixed \(\alpha>0\) and constant accuracy, the worst-case uniform-repetition print uses \(\Theta(G^{2+4\alpha})\) ordinary clauses. Each printer multiplies this size by its fixed row count, 19 or 25. A polynomial-size verified reduction of this type along a rational-temperature schedule of polynomial bit length works when \(1/\epsilon\le G^{O(1)}\). If \(1/\epsilon\) grows superpolynomially, every polynomial print has exponentially small verified YES mass on the displayed family. More directly, for any print of \(M'\) actual microscopic clauses, the uniformly random *complete* word has \(P(x)/U(x)\le t^{-M'}\) and hence reverse second moment at most \(t^{-M'}\). In the latter regime this is \(1+o(1)\) for every polynomial print.

This also gives a full reverse-moment obstruction with a shared raw output space. Target the adequately repeated compiler on that YES family, with legal mass at least \(1-\delta\). Suppose a proposal retains a base word and reference from at most \(T\) candidate draws from versions of this same compiler with \(L'\) or fewer repeats, any \(B'\ge1\). It may select by the signed input and choose all other microscopic spins freely. The union bound on the probability of a legal candidate and Cauchy–Schwarz on this event give
\[
             C(P,Q)\ \ge\ \frac{(1-\delta)^2}{T}
               \left(1+\frac{2^m}{3}e^{-(2+24L')\lambda}\right).
\]
The bound applies also to dependent trials whose individual legal probabilities satisfy the same bound. For polynomial \(T\) and \(L'\lambda=o(G)\) the cost is exponential. Conversely, on all guarded inputs the constant-mass verified YES event would be seen with inverse-polynomial probability by any quantum proposal of polynomial reverse moment for the adequately repeated target. Its efficient uniform construction would put SAT in BQP. With the external premise \(P=\mathrm{BQP}\) this would imply \(P=\mathrm{NP}\). The uniform construction remains open.

## When the named parity itself is visible

Within the legal union let \(p\) be the true fraction of marked lists. The uncorrected row is marked with probability \((p+a(1-p))/(1+a)\). Requiring the original orientation with failure at most \(\eta\) therefore needs \(B\nu+440G\lambda\ge\log((1-\eta)/\eta)\) even conditional on legality. Taking \(B\nu+440G\lambda\ge\log(2/\eta)\) and illegal probability at most \(\eta/2\) suffices unconditionally. At hot temperatures a desired error \(e^{-cG}\) with fixed \(c>0\) needs \(B=\Theta(G/\epsilon)\) when one insists on orientation zero. The complementing decoder uses \(B=1\).

For a bound even when the print is too weak to enforce legality, fix \(w\) and every other raw site except one. In either likelihood ratio for its flip, at most 32 base rows contribute a factor bounded by \(H_3/H_0\). Each meets at most 93 other rows. Thus both odds are at most \(C_a=(H_3/H_0)^{32}u_L^{-2976}\), uniformly in \(G,B\) and the exterior. Apply this at any site of any nonconstant base parity. Its bias from \(1/2\) is at most
\[
   \tfrac12\tanh(\tfrac12\log C_a)\ \le\
   \tfrac14\{32(H_3/H_0-1)+2976[L(1-r)/r]^2\}.
\]
Here \(2\log\cosh y\le y^2\) and \(-\log r\le(1-r)/r\). Whenever \(\epsilon\to0\) and \(L\epsilon^4\to0\), every such parity approaches fair.

On the equal-size ten-gate inputs \(((x_1),(\neg x_2))\) and \(((x_1),(\neg x_1))\), with two old variables and one pad, each has 3,138 base sites and 446,592 interacting pairs. At \(t=1-2^{-24}\), \(L=110\), the naked marked probability on either input is within \(2^{-19}\) of \(1/2\) on either printer, uniformly in \(B\). At \(t=1\) every full microscopic word is fair. Both naked marks are exactly fair, while the verified event \(w=0,D_0=0,\text{marked}\) has probabilities \(2^{-3098}\) and zero. Indeed the YES input has two marked lists each with \(2^{40}\) raw realizations among \(2^{3139}\) raw/reference words. Conditional on \(w=0,D_0=0\), the two marked probabilities are \(2/3\) and zero. The table sizes and counts use actual signed sources. [Guard and full-mass checks](../experiments/check_temperature_prices_on_matching_collisions.py)

Run `python3 -B experiments/check_temperature_prices_on_matching_collisions.py` from the repository root. It sums 36,864 private assignments, checks 248 rational transfer identities, reconstructs 1,152 raw/reference marginals in 18 full partition comparisons, and scores the twelve intersections of each of 28 competing YES words. A uniform efficient generator for the SAT-distinguishing regime remains open.
