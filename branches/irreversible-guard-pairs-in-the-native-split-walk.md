# An irreversible guard pair separates the repair walk from the physical law

On the connected re-split paired expander, every sampler that selects a visited center word from polynomially many exact passive starts incurs full physical reverse moment \(\exp(\Omega_\lambda(k))\). The run lengths, choice of visited word, schedule of failed rows and choice among their literals can all depend on the entire history. The conclusion allows up to \(\lambda k/512\) informed center edits followed by arbitrary microscopic completion. Here \(k\) is the number of sites on each shore and \(\lambda=(2559/2560)^a\) is fixed at any originally permitted value. The target is the unconditioned augmented physical ring on the packet order of the passive sampler. Its second-center marginal and the proposal marginal have total variation distance \(1-\exp(-\Omega_\lambda(k))\). The proof uses an event observable on \(2k\) second centers.

The probability that the original uniform walk finds a word passing the native verifier in polynomial time remains open. A satisfying word has zero marked pairs and can be reached by a legal sequence of repairs. [Printed split expander and passive gauge](active-core-sets-in-the-resplit-paired-expander.md) · [Exact passive initializer](passive-and-no-sampling-on-the-augmented-port-window.md) · [Full YES target and native verifier](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

## A restriction on every trajectory

Use planted coordinates on the split occurrences. Each clone appears in one work row. On a directed occurrence-cycle edge an operative consistency move either deletes the one in a \(10\) or adds its right-hand neighbor. The third literal of the failed padded representative holds the clone word. These moves can erase a \(01\) on an adjacent edge. They cannot create one anywhere. This follows directly on three consecutive bits. On a fixed edge from a positive work occurrence to a negative work occurrence, a work repair at the left endpoint can only add a one, and a work repair at the right endpoint can only delete a one. Thus the indicator of \(01\) there is nonincreasing at every legal marked choice. With proper original work rows, reversing either work polarity allows creation at an appropriate surrounding word.

At each \(P\) site use the second guard, whose eight work occurrences in printed order have signs \(++--++--\). Slots five and six in zero-based order are the chosen positive and negative endpoints. The planted word represented by physical zero is \(00100101\) on this guard. The pair initially reads \(10\) at physical zero. A mark at an exact passive start therefore requires *both* named second-center bits to depart from physical zero. The pairs for distinct \(P\) sites are disjoint. Let \(X\) count their marks. From any start \(X_t\le X_0\) simultaneously at every time. From deterministic physical zero the proposal even has infinite reverse moment without edits, since the full positive target assigns positive weight to words with a mark.

## Joint occurrences at the passive start

The exact passive initializer has two charts. In both charts all named second centers have reference value physical zero. Their defect sites \(D\) carry the bound \(8\lambda\) per site in each component activity. All site types have their individual bound at most \(r=2^{-28}\), and the host graph has degree at most 64. The correct majority filters retain at least half the enlarged mass for large \(k\), in either chart. These estimates include the window, the old selectors and all open spacer boundaries. [Component envelopes and majority filters](passive-and-no-sampling-on-the-augmented-port-window.md#sampling-at-original-passive-majority)

For any prescribed set \(A\) of these named centers, its simultaneous inclusion probability in an enlarged chart is at most
\[
 \left[\frac{8\lambda}{r}\left(1+\frac{r}{1-64^2r}\right)\right]^{|A|}
 \le (2^{32}\lambda)^{|A|}.
\]
To see this, sum over the components intersecting \(A\). Removing them leaves compatible collections with total weight bounded by the full chart partition. Extract a factor \(8\lambda/r\) at every forced vertex. Bound the residual activity by \(r^{|C|}\) per component. Assign each removed component to its first vertex in \(A\). Roots are distinct, and there are at most \(64^{2(j-1)}\) connected \(j\)-sets through a specified root. Allow each root either no component or an arbitrary rooted component. This proves the product bound without an independence assumption on the named bits.

Set \(p=(2^{32}\lambda)^2\). In the unfiltered chart, any prescribed \(j\) pairs are simultaneously marked with probability at most \(p^j\). Expanding the product of \(1+u{\bf1}_{01}\) at \(u\ge0\) bounds its expectation by \((1+pu)^k\). Conditioning each chart and taking the actual chart mixture therefore gives
\[
 \Pr_{\rm passive}(X\ge yk)\le2\exp[-kD(y\|p)] \qquad (p<y<1),
\]
where \(D\) is the binary relative entropy with natural logarithms. The factor two is paid once for filtering.

## One violated printed row creates a target mark

Write \(m'=112k\) for the old printed proper row count and \(s=7m'\) for the incidence clauses per copy. The strict native cutoff is \(b=gs\le k/2\). On the full physical YES law the old selectors have active majority and the second copy has incidence loss below \(b/2\), except with probability \(e^{-\Omega(k)}\). The published free-copy estimate applies directly to the incidence-loss event: its restricted numerator used only that many failed second-copy incidence clauses, including port-center disagreements. The same calculation with just the passive summand bounds wrong old majority. [Restricted partition estimates](checking-the-free-copy-of-the-augmented-endpoint-ring.md#moving-a-loss-event-through-the-endpoint-comparison)

For each \(P\) site group its eight local work rows and the 72 padded cycle rows of its five fibers. Take the corresponding 80 printed tests on their own ports and both incidence implications per port. These bundles of \(560\) clauses are disjoint. At most \(k/4\) bundles can contain an incidence failure on the event just proved. In a clean bundle all ports equal their centers, all five occurrence fibers are coherent, and the six guard tests force both guard bits to zero. The two core pins then force its two cores to zero. The coherent dummy and all padding centers can take either value.

A switch at one such site flips guard slot six and its five ports. These six bits have six separately allocated old raw-pin selectors. Require their selectors to be active. This rules out at most another \(k/8\) sites except with probability \(e^{-\Omega(k)}\). Here are details for the simultaneous assertion. In the active old majority fix the other Boolean variables before integrating the ternary ring. Removing any union of mutually distinct minority components costs at most \(\zeta^{\sum|C|}\) in the original-to-repaired weight ratio, where \(\zeta\le1/6400\). Their boundary costs add, and removing them preserves the majority. New window controls do not depend on old selectors; the local bridge comparison still covers every changed pair. Among the \(6k\) designated selectors let \(Y\) count the minorities. Remove the components meeting those sites. Assign each to its first designated site, bound \(4^{Y}\) by \(4^{\sum|C|}\), sum possible roots and divide by the active partition. This gives
\[
  \mathbb E(4^{Y}\mid\text{old active majority})
   \le \left(1+\frac{4\zeta}{1-4\cdot64\zeta}\right)^{6k}.
\]
The degree here is eight. Since \(6\cdot4/(6400-256)<1/128\), Markov's inequality gives the asserted tail at \(Y=k/8\). Thus at least \(k/2\) sites are eligible for the switch with exponentially high probability. [Physical component deletion at fixed controls](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

In each eligible bundle slot five stays zero and slot six becomes one. Its work row remains true because the first guard is zero. Both incoming consistency representatives still pass. Of its two outgoing representatives, exactly one fails at the unchanged coherent ports for their common pad. All ten incidence implications touching its five ports still pass. Thus among the fifteen affected source gates there is exactly one newly false clause. Every changed pin has active selector and stays true.

Integrate the private gate bits in the affected packets. For selector \(t\) and ordered literal truths \(u,v,w\), the isolated sum is \(1+\lambda\) when \(v\lor w=1\), \(1+\lambda^2\) when the tails vanish and \(u=1\) or \(t=0\), and \(2\lambda\) in the remaining case. Hence for any settings of the fifteen clause selectors the isolated ratio after the change is at least \(2\lambda/(1+\lambda)^{15}\ge\lambda\). These fifteen length-\(5a\) packets and six length-\(a\) pins contain \(81a\) private edges. Cutting all bridges incident to them and restoring them in both weights costs a single ratio at most \(\rho^{162a}\le16\), since \(\rho^{2[a(5+16J)+1]}\le2\) and \(J\ge1\). The cut isolates all these gates from any unchanged exterior, including the shifted bridge. Their summed native change has weight ratio at least
\[
                              \alpha=\lambda/16.
\]
For \(j\) distinct eligible sites all their toggled names, packets and old clauses are distinct. The same comparison gives \(\alpha^j\), including when some bridges are shared. [Literal gate table](../experiments/passive_clause_packet_controls.py) · [Private-edge and bridge ratios](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

Put \(h=\alpha/16=\lambda/256\) and \(j=\lfloor hk\rfloor\). From every word with \(X\le j\) and at least \(k/2\) eligible sites, toggle any \(j\) eligible sites. At fixed toggled set this is injective on the raw and selector words after physical summation. Every toggled pair is identifiable as a mark in the image. It has at most \(2j\) marks, so it has at most \(\binom{2j}{j}\) preimages with their chosen sets. Therefore
```math
 \Pr_P(X\le j,\ \#\text{eligible}\ge k/2)
 \le \frac{\binom{2j}{j}}{\alpha^j\binom{\lfloor k/2\rfloor}{j}}
 \le \left(\frac{2j}{\alpha(\lfloor k/2\rfloor-j+1)}\right)^j
 \le 2^{-j}
```
for large \(k\). This proves \(P(X>hk)\ge1-e^{-\Omega_\lambda(k)}\).

## Selecting and editing a visited word

Suppose a procedure chooses a word reached from one of \(R\) starts, each marginally an exact passive draw. The trajectories may share randomness. A postselection edit of at most \(hk/2\) centers can add at most \(hk/2\) marks. Consequently for the completed output law \(Q\),
\[
 Q(X>hk)\le 2R\,e^{-kD(h/2\|p)},\qquad
 C(P,Q)\ge
 \frac{(1-e^{-\Omega_\lambda(k)})^2}{2R}\,e^{kD(h/2\|p)}.
\]
Here \(p<h/2\) since the original strengths give \(\lambda\le2^{-21504}\). Cauchy–Schwarz on the measured event proves the full-law bound. If the procedure follows only legal failed-row moves, the bound has no time cap. Even an assignment that satisfies every printed clause has \(X=0\). The event distinguishes sampling the target from searching for such a word.

For the *uniform* native walk there is a second consequence from **arbitrary** starting words. In a seven-unit clock interval suppress all twelve possible deletion clocks of each second guard (eight neutral and four work), and prescribe successive add-right marks from positions \(6,7,0,1,2,3,4\), one within each successive unit. These independent clock requirements at each site have probability \(d=e^{-28}(1-e^{-1/3})^7>0\). Extra additions can only help. If a mark was present, its one at slot six spreads around the fiber and erases it. If it was absent, the preceding pathwise restriction already applies. Certificates use disjoint clocks across sites and intervals. After \(m\) such intervals \(X\) is dominated by \(\mathrm{Bin}(k,(1-d)^m)\). Taking a fixed \(m\) with \((1-d)^m<h/4\) gives exponentially small probability of \(X>hk/2\) anywhere thereafter. Every effective row has proposal rate one and there are \(64k\) of them. Apart from an exponentially small Poisson upper tail, by clock time \(7m\) at most \(896mk\) registered updates have occurred. Absorbed words have no marks. This yields exponential full-law cost and total variation tending to one for visits after \(896mk\) registered steps, with the same edit allowance, even from an arbitrary initialization.

## Reproduction

The checker tests 6,144 literal local repair choices and every possible guard word under the erasure schedule. It identifies the two named sites in the actual zero gauge at three graph sizes, integrates the fifteen affected gates under arbitrary selector signs, and compares all nine boundary entries on miniature 341/342 thermal rings. It also checks simultaneous named defects in interacting hard-core component gases and the integer multiplicity bound for the many-site switch. [Guard index and mark count](../experiments/irreversible_rises_on_the_split_expander.py) · [Full checker](../experiments/check_irreversible_rises_on_the_split_expander.py)

    python3 -B experiments/check_irreversible_rises_on_the_split_expander.py
