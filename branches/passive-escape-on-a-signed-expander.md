# Passive escape on a signed expander at a near-half jump radius

There is a connected, bounded-occurrence signed equality family on \(n\) raw bits with a balanced satisfying word \(h\) recoverable by traversing a tree. Start at the all-zero raw word. Let each kernel in a prescribed time-inhomogeneous sequence preserve the **exact physical raw marginal** \(\pi_X\) and change at most \(7n/16\) bits. At the original fixed strengths, for every \(T\ge1\),
\[
  \Pr_0(\text{a passing word is reached by time }T)\le T2^{-n},
  \qquad
  C(\pi,Q_T)\ge \frac{2^{n-2}}{T}.                                  \tag{1}
\]
The second bound allows any physical completion of the reported raw word, including one chosen at a stopping time bounded by \(T\). Passing means strictly fewer than half the NO violation threshold. The kernels can know \(h\), use arbitrary computation and be nonreversible. The balanced gauge gives a converse for search. At the common clamped-sampling strengths, a single exact expected-polynomial Gibbs update of radius \(n/2\) returns a passing word with probability \(1-2^{-\Omega(n)}\). For any fixed positive margin below \(1/2\) there are fixed strengths where that smaller jump fraction still has the barrier (1). [Clamped physical sampling](completing-raw-words-on-the-full-spin-reduction.md) · [Independent complete-image and positive-cycle barriers](passive-start-raw-word-chains.md)

Exact passive-sector initialization satisfies the same local escape barrier up to an initial tail. A guarded sign-derived Metropolis move is executable at original strengths from that distribution. Small incoming sets still yield exponential relative second moment even when an update finds a passing word. [Passive-sector extension](escape-from-the-exact-passive-sector.md)

## A regular bipartite source with an exact loss profile

Take two copies of the \(s\times s\) Margulis–Gabber–Galil vertex set with \(4\mid s,\ s\ge8\), so \(n=2s^2\). Write \(A\) for the degree-eight base adjacency matrix with multiplicities and loop incidences retained. Put \(A+I\) between the two layers and no edges within a layer. Parallel cross edges get separate clauses. The resulting degree is nine. Each base edge can be followed across layers and the identity matching lets a walk change layers at the same base vertex, proving connectivity. Its adjacency eigenvalues are the positives and negatives of the eigenvalues of \(A+I\), as follows by using paired vectors \((v,v)\) and \((v,-v)\). The base second eigenvalue is at most \(5\sqrt2\) and its least eigenvalue is at least \(-8\). The doubled graph therefore has second largest eigenvalue at most \(\max(1+5\sqrt2,7)<9\). Applying the spectral inequality to the centered indicator of any set of size at most \(n/2\) gives a fixed positive edge expansion. [Formalized Margulis–Gabber–Galil bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

Every edge requires its endpoints to differ. Print its two padded implications as \((x_u\lor x_v\lor x_v)\) and \((\neg x_u\lor\neg x_v\lor\neg x_v)\). There are \(m=9n\) raw clauses. The layer bit \(h\) satisfies them all. The standard disjoint-site square selector allocation uses \(N=\lceil\sqrt{10n}\rceil^2\le11n\). All estimates below permit arbitrary legal physical wiring of these factors.

At weight \(j=|x|\le n/2\), at most \(9j\) edges have opposite endpoints. Every other edge causes exactly one failed clause. Taking all \(j\) ones in the same layer attains equality. Complementing gives the whole radial minimum
\[
                 \min_{|x|=j} f(x)=9\,|n/2-j| .                    \tag{2}
\]
In particular every word of weight at most \(n/4\) fails at least \(m/4\) clauses. For a nonempty-clause NO gap \(\xi m\), one can always take \(\xi\le1/2\), since a fair assignment has expected failure count at most \(m/2\). These words fail the strict passing test \(f(x)<\xi m/2\). The established YES estimate gives that passing has physical probability at least \(1-0.55^N\). [Raw loss under the physical target](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

## The shell compared with the starting atom

Use the reduced physical weights \(W(x)\), body-clause penalty \(\lambda\le2^{-96}\), fixed-word selector deletion bound \(\zeta\le1/100\), and lower bridge factor \(b_-^M\). The clamped two-chart estimate gives
\[
 W(0)\ge b_-^M,\qquad
 \frac{W(x)}{b_-^M}\le B^N
       \left[\lambda^{|x|}+2^N(2\lambda)^{f(x)}\right],
 \quad B=1.01(1+\zeta)(1+\lambda)^2 < 2^{1/16}.                   \tag{3}
\]
The passive contribution charges each violated pin. Each false raw clause in the active chart contributes \(2\lambda\) after summing its gate, and the rewards supply \(2^N\). The remaining gates, selector minorities and bridge ratios give the common \(B^N\), using \(m\le N\). Thus (3) includes all positive-temperature defects and both selector phases. [Fixed-word chart inequality](passive-start-raw-word-chains.md#two-bounds-after-fixing-a-raw-word)

Take \(S=\{n/32\le |x|\le15n/32\}\). There are at most \(2^n\) words in it, and (2) gives \(f(x)\ge9n/32\). The two terms of (3), summed separately, give
\[
       \frac{\pi_X(S)}{\pi_X(0)}
       =\frac{W(S)}{W(0)}
       \le 2^{-21n/16}+2^{-449n/32}\le2^{-n}.
\]
The passive exponent is \(1+11/16-96/32\) per raw site. The active exponent is \(1+11/16+11-95\cdot9/32\). Comparing to the starting atom retains the \(2^N\) active reward advantage in this calculation.

Initially \(\delta_0\le\pi_X/\pi_X(0)\) pointwise. Every kernel with this invariant law preserves that inequality, hence the chance of occupying \(S\) at any given time is at most \(2^{-n}\). On first reaching weight at least \(n/32\), a jump of size at most \(7n/16\) must land inside \(S\). All earlier weights fail the passing test. Union over times \(1,\ldots,T\) proves the first bound in (1). If a rule returns a word observed by time \(T\), the probability it passes is bounded by the same expression. Cauchy–Schwarz on the passing event, using \(\pi_X(\mathrm{pass})>1/2\), proves the second bound. An independently randomized schedule also satisfies the result after conditioning on its schedule. [Stationary shell argument](passive-start-raw-word-chains.md#a-complete-family-with-an-exponentially-small-hamming-shell)

For \(0<\eta\le1/4\), choose the fixed body penalty smaller if needed so \(\lambda\le2^{-128/\eta}\), then take the fixed selector and bridge strengths satisfying the same comparisons and the clamped-sampling requirements. Use the shell \(\eta n/4\le |x|\le(1/2-\eta/4)n\). Its two penalties in (3) are at most \(\lambda^{\eta n/4}\) and \((2\lambda)^{9\eta n/4}\). The summed prefactors are at most \(2^{13n}\), so the shell-to-zero ratio is again at most \(2^{-n}\) for all large \(n\). The first crossing from below its lower edge lands inside the shell whenever the move radius is at most \((1/2-\eta)n\), with room for integer rounding. This proves (1) at every such fixed fraction by a fixed choice of strengths.

## A tree gauge gives an executable half-size update

Read the edge signs on a spanning tree, choose a root value and propagate across the tree. Checking the other edges verifies a satisfying gauge in linear work. Either choice on this family has distance \(n/2\) to zero. At \(h\), every active clean private gate is fixed and the \(N\) rewards are free, so \(W(h)\ge2^N b_-^M\). At zero, \(f(0)=9n/2\), hence (3) gives \(W(0)\le2B^N b_-^M\). It follows that
\[
                 W(0)/W(h)\le2^{\,1-15N/16}.
\]

Partition the raw cube into pairs \(\{x,x\oplus h\}\). The exact heat bath within the current pair preserves \(\pi_X\) by detailed balance, moves at most \(n/2\) sites, and returns \(h\) from zero with probability at least \(1-2^{1-15N/16}\). It can be implemented at the common clamped-sampling constants without evaluating the unrestricted partition function.

In detail, for a fixed word \(z\), the clamped rejection construction computes a rational trial scale \(2B_z\) in the same reduced units and performs a single trial whose total acceptance probability is \(W(z)/(2B_z)\), uniformly bounded below by an absolute constant. Its two chart envelopes, known isolated normalizers, majority check and augmented acceptance calculation give this identity before repetition. To sample the pair update, select \(z\) in the pair proportionally to \(B_z\), perform **one** clamped trial there, and restart the entire pair choice on rejection. The accepted label has probability proportional to \(W(z)\). The uniform acceptance lower bound gives expected polynomial bit time at these fixed strengths. The same argument implements exact updates in any partition whose current cell can be enumerated in polynomial time and has polynomial size. For the two-word cell, repeated updates remain in that cell. Its passing guarantee from zero concerns search. [Clamped-word applicability](completing-raw-words-on-the-full-spin-reduction.md#raw-atom-weights-and-exact-conditionals) · [Explicit proposal scale and acceptance identity](causal-polymer-rejection.md#rejection-with-both-phase-masses-unknown)

The checker verifies (2) on all 262,400 raw words in the side-two and side-three controls and the rational shell constants on 31 square sizes. On a two-bit antiequality edge it sums all 4,096 Boolean configurations with literal ternary transfer matrices. Two orbit updates built by restarting the word and chart choice satisfy detailed balance at every pair. Twelve alternating steps obey the pointwise stationary bound. The one-repetition control has orbit probability \(0.4999511719\) for its gauge from zero, providing a finite check of the formula outside the strong-penalty regime. [Checker](../experiments/signed_expander_passive_escape.py)

    python3 -B experiments/signed_expander_passive_escape.py
