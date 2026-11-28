# Native loss from refreshed raw bits on the cold positive cycle

Start every microscopic bit and color at zero on the cycle of \(n\) positive consecutive triples, with \(3\mid n\), at the original fixed \(a,J,K,\gamma\). Each microscopic site rings at rate one. Let \(f_t\) count false original clauses. For every fixed \(T\ge\log4\) and sufficiently large \(n\), the probability of ever passing \(f_t<\gamma n/2\) by time \(T\) is \(\exp[-\Theta(n)]\) whenever
\[
  \frac{\gamma}{2}\le
  \begin{cases}
      1.42\,e^{-3T} &\text{on every legal layout},\\
      1.53\,e^{-3T} &\text{when the first literal is the first site outside }3\mathbb Z
                        \text{ in cyclic clause order}.
  \end{cases}                                                    \tag{1}
\]
Both statements allow any placement of the selector hosts and any legal physical ring order. They hold also through \(\lfloor TS\rfloor\) uniform site updates, where \(S\) is the microscopic site count. At \(T=\log22\) the uniform result applies at \(\gamma=1/4000\) and the specified order at \(\gamma=1/3500\). At this time the private rows already strongly favor truth. In both examples the density \(e^{-3T}\) of triples with all three raw clocks silent is below the passing threshold. [Physical model and reversal](native-loss-after-the-private-pin-reversal.md) · [Earlier block survival bound](native-loss-through-refreshed-zero-triples.md)

## A zero written during the early vote

Let \(j_i\) count the first occurrences of raw variable \(i\). Suppose its pin selector is active at its raw update and all \(j_i\) gates belonging to its first occurrences are zero. Its pin is then true at both raw values. With its first-literal raw bit set to one, a gate at zero satisfies \(s=t(1-x_i)\) for either clause selector \(t\). Changing the raw bit from zero to one can therefore only remove the incorrect guard row at a first occurrence. At a trailing occurrence the change can only remove a false tail. At most three specified row bundles need checking, one per incident clause. If each has nonnegative false-to-true exponent, the conditional probability of writing zero is at least \(1/2\). This statement uses the individual printed guard rows. For example, an inactive first-clause selector with gate one can exchange two distinct violated rows along the same change. [Literal guard construction](interior-selector-marginal.md)

At time \(s\) write \(q=1-e^{-s}\), \(\theta=(341/342)^2\) and \(h(q)=(2q/3)(1-6q/5)\). For \(1/8\le q\le3/4\), the lower private-endpoint envelope has mean at least \(h(q)-4q(1-\theta)>1/32\), by concavity and the endpoint values. It uses independent exogenous endpoint clocks and field marks across the \(a\) copies and lies in \([-1,1]\) per copy. A row has a sufficient nonnegative-exponent certificate except with probability \(e^{-a/2048}\). This bound holds at the independent raw clock time. [Endpoint envelopes](native-loss-after-the-private-pin-reversal.md#the-reversal-of-a-private-row)

Take a nonprobe pin host with eight distinct neighbors different from the host. Set \(s_a=-\log(7/8)\), \(s_b=\log3\), and
\[
 B(z)=\sum_{k=5}^8 {8\choose k}z^k(1-z)^{8-k},\qquad
 I(z)=\int_{\max(z,1/3)}^{7/8}\frac{B(y)}{y^2}\,dy
 \quad (z\le7/8).
\]
Its last selector ring before \(s\) has density \(e^{-(s-v)}\,dv\) at \(v\). Take \(s_a\le v\le\min(s,s_b)\) and at least five neighbors with no ring through \(v\). The strict anti-majority certificate then writes one on a mark and endpoint event of probability at least \(99/100\), uniformly in the work bits and other neighbors. Silence of the pin host until \(s\) preserves that value. The resulting pin certificate has probability at least \((99/100)e^{-s}I(e^{-s})\). It uses the center and neighbor selector clocks and the center's vote bundles. The gate clocks required to stay silent and the tested guard or tail bundles for the raw write are distinct from this randomness. Adjacency of private pairs on the physical ring preserves this disjointness because the endpoint envelopes use their own exogenous marks. Only \(O(\sqrt n)\) pin hosts are exceptional. [Strict vote, marginal certificate and graph count](selector-votes-through-the-cold-pin-reversal.md#activation-on-the-actual-joint-trajectory)

## The native loss curve

At time \(t\), each triple is false when its three raw clocks have been silent. Add a disjoint certificate for each of its three sites \(i\). Its other two raw clocks are silent through \(t\), while \(i\)'s last raw ring occurs at \(s\in[s_a,\min(t,\log4)]\). Earlier rings of \(i\) may have written either bit. Use the pin certificate at \(s\), keep its first-occurrence gates silent through \(s\), use the three row certificates, and take a raw mark in the zero half of the interval. The product of the constants \( (99/100)(1-3e^{-a/2048})/2\) exceeds \(49/100\) at \(a>338000\). The density of the last raw ring is \(e^{-(t-s)}\,ds\). Relative to \(e^{-3t}\), the added mass is at least
\[
       \frac{49}{100}\int_{s_a}^{\min(t,\log4)}
                         e^{-j_i s} I(e^{-s})\,ds ,
\]
interpreted as zero if \(t<s_a\). The three extra certificates specify different unique refreshed sites and can be added.

Write \(w(z)=3n^{-1}\sum_i z^{j_i}\), which counts the three incidences of each raw site. On the specified order \(w(z)=1+z+z^2\). For every order \(\sum_i j_i=n\), hence \(w(z)\ge3z\) by convexity. Let \(z_t=\max(e^{-t},1/4)\) and
\[
       G_w(t)=1+\frac{49}{100}
                    \int_{z_t}^{7/8} w(z)I(z)\,\frac{dz}{z}
                \qquad (z_t\le7/8),
\]
with \(G_w(t)=1\) before this interval. The mean certified loss density at \(t\) is at least \(e^{-3t}G_w(t)-O(n^{-1/2})\). Each indicator reads a bounded source neighborhood, one star of selector clocks per candidate pin, and the private randomness for its specified row bundles. A clock or bundle belongs to only a bounded number of such tests since a host has one work role and the selector degree is at most eight. A bounded coloring and concentration within the independent color classes put \(f_t/n\) above this bound minus any fixed \(\epsilon>0\), with error \(e^{-\Omega_{\epsilon,T}(n)}\).

The bound also holds simultaneously through \(T\) with the decreasing lower curve \(e^{-3t}G_w(t)\) and any fixed slack. Indeed \(I(1/3)=3553404751/4586471424<1\), \(w\le3\), and \(0\le G'_w(t)<3/2\) wherever differentiable. On a fixed fine grid the pointwise estimates hold jointly. Between grid points only raw updates change \(f\), by at most three per ring. Their count on a grid interval of length \(d\) is Poisson of mean \(dn\), and exceeds \(2dn\) with exponentially small probability. Choosing \(d\) small gives the claimed simultaneous bound.

For \(T\ge\log4\), integration at the lower weight \(3z\) is rational and gives \(G_{3z}(T)=208554116176849/146767085568000>1.42098\). On the trailing order the integrand \((1/z+1+z)I(z)\) decreases with \(z\). Taking 128 right rectangles on each of \([1/4,1/3]\) and \([1/3,7/8]\) gives \(G_w(T)>1.53502\). These margins prove (1), including its endpoints. At the larger tolerance \(\gamma=1/8\), evaluation before \(\log4\) already gives exponential exclusion through \(\log(8/3)\) on every order and \(\log(11/4)\) on the trailing order. On the latter order \(\gamma=1/72\) also gives exclusion through \(\log6\), where the reference pair's mean changes sign. [Rational integration and literal controls](../experiments/native_loss_from_early_selector_votes.py)

The uniform update sequence is independent of its Poisson count. At time \(T\) the count is at least \(\lfloor TS\rfloor\) with probability at least \(1/2\), so a discrete hit by that index costs at most twice the continuous upper bound. The early rotated-cover event supplies the \(\exp[-O(n)]\) lower bound in both clocks at the displayed deadlines. For any choice among words visited on \(R\) honest runs, including arbitrary microscopic completion, the full reverse importance moment is at least \((1-0.55^N)^2 e^{\Omega(n)}/R\) in these regimes. Here \(N\) is the number of selectors and the target passes with probability at least \(1-0.55^N\). The later basin choice at a fixed tolerance on a general polynomial horizon remains open. [Early exact witness](exact-witness-times-in-the-joint-scan.md) · [Discrete counting transfer](editing-untouched-triples-in-the-cold-scan.md#transfer-to-the-thermal-target) · [Target pass mass](completing-raw-words-on-the-full-spin-reduction.md)
