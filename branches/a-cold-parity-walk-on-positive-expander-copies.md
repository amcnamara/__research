# A cold single-parity walk on the positive expander copies

Fix any original admissible compiler strengths \(a,J,K\) and any legal private order on the unsigned 24-copy path. Give each failed affine table and each failed consecutive matching pair weight \(0<\eta\le\eta_*(a)\), throughout the published decoding interval. From an explicit coherent wrong-switch word on connected YES instances, the exact one-edge heat bath misses the correct switch majority with probability at least \(1-(T+1)2^{-21000r}\) through \(T\) updates, where the input has \(m=32r\) clauses. The target gives that majority probability at least \(1-2^{-58m}\). Allowing exact microscopic completion, adaptive choice of an iterate, or up to \(8r\) final edits still leaves exponential full reverse second moment at any polynomial horizon.

The first raw path parity behaves differently when monitored at every update. With probability tending to one it visits its correct YES value by \(k^2\) updates, although the switch majority stays wrong throughout that time with probability tending to one. Here \(k=22230r\) is the number of physical parities. A bounded-error estimate of the *fixed-time* first-bit marginal from the coherent start would require a further bound. The full-law obstruction already applies to this precise initializer. [Two positive rounds, equilibrium readout and actual half-spin graph](two-positive-rounds-on-the-first-physical-path-parity.md)

## The wrong and right words

For \(4r\) successive overlapping triples on old variables, print their eight signed clauses with the all-false corner replaced by a second copy of corner one. More explicitly, triple \(i\) for \(i=0,\ldots,4r-1\) uses names \(i+1,i+2,4r+2+i\). Negate each literal whose bit is set in the chosen corner. The old all-zero assignment satisfies the resulting connected \(32r\)-clause list. Add \(r\) calibrations \((y,y,y)\) first and the two guarded clauses \((\neg y,a_1,h_j)\), \((\neg h_j,a_2,a_3)\) for each old triple. The guard has \(t=65r\) clauses. Use its original encoder, disjoint affine round and consecutive matching on \(k=342t\) parities. [Exact cell and cloud printer](a-fixed-soft-matching-reads-sat-with-expander-copies.md)

Choose old bits, helpers and switch all zero. Set every offset-corrected half of each cloud to its logical value, all clause flags to zero, and every four-edge pad to \(0011\). This gives the computable initial word \(z^0\). All its physical observation tables and matches are satisfied, although the \(r\) old calibration clauses fail. For a correct coherent word take \(y=1\), keep the original old bits zero, set \(h_j=1\) precisely when the first old literal is false, and use the same padding. All guarded clauses now pass. In either word the first raw parity is \(1-y\).

The half-spins use two parities per internal cloud edge. Exactly half the internal edge offsets are one. If \(e\) is the total number of internal edges, the coherent clouds contribute \(e\) odd parities outside the cells and pads. The cells contribute \(18t+24V\), for \(V\) failed guarded clauses. The pads contribute \((k-42t-2e)/2\). Thus the wrong word has exactly
\[
          j_0=168t+24r=10944r
\]
odd physical parities, versus \(10920r\) for the correct word. This inventory includes every helper, half-edge and pad.

The switch has \(d=m+3r=35r\) occurrences. Write \(\ell=\lceil\sqrt{d}\rceil\). Its occurrence graph starts from \(\ell^2\) eight-port bags, inserts \(d\) terminal subdivisions and one more subdivision for odd \(d\), and adds \(4\ell^2\) links. It therefore has \(12\ell^2+d+(d\bmod2)\) internal edges. After splitting it into physical halves the switch graph has
\[
          H=24\ell^2+3d+2(d\bmod2)\ \ge\ 945r
\]
sites with distinct raw parity addresses. Count by \(S(z)\) the number of those offset-corrected spins equal to one. At the wrong start \(S=0\). The target switch majority is correct on \(S>H/2\), with ties decoded to zero. One raw parity update changes \(S\) by at most one.

## A shell bound from the actual starting atom

Write \(W(z)\) for the integrated physical mass at the full syndrome, summing all original parents, selectors, individual outputs, work bits, rewards and colors. The target mass is \(W(z)\eta^{B(z)}\), where \(B\) counts failed observations in the two rounds. For a single raw odd-to-even change the ratio of the odd mass to the even mass is at most \(e^{1/500}q_+\le2^{-88}\), uniformly over all other coordinates. Both directional ratios of adjacent masses are bounded by the rational
\[
          L=\min\{(342/341)^{9a},\,2/q_-\},\qquad
          \eta_*=(2^{-20}L^{-24})^{1563}.
\]
Here \(q_-\) and \(q_+\) are the minimum and maximum homogeneous odd-to-even odds. It follows both that \(L\ge2^{88}\) and that \(W(z)\le W(0)\le L^{j_0}W(z^0)\) for *every* word. The exponent in the last comparison is the initial odd count. [Physical one-edge comparison and cold penalty](two-positive-rounds-on-the-first-physical-path-parity.md#physical-costs-for-the-majority-and-for-the-first-half-spin)

In the switch half-spin graph a two-site cloud table is one unit edge, a mixed triple is a triangle cut of total weight one, and a disagreeing internal matching is one unit edge. The previously proved weighted expansion is \(1/1563\). These violations form a subset of the actual failed observations. On the shell \(S=s\le H/2\) we thus have \(B(z)\ge s/1563\), even with arbitrary flags, padding and damage in other clouds. The starting word has \(B(z^0)=0\). Summing an upper bound on at most \(2^k\) possible full words now yields
\[
       \frac{\pi(S=s)}{\pi(z^0)}
            \le 2^k L^{j_0}\eta^{s/1563}
            \le 2^{k-20s} L^{j_0-24s}. \tag{1}
\]
This comparison uses the mass of the specified initial atom, so the initialization cost has been paid.

For \(s=\lfloor H/2\rfloor\), the exponent \(j_0-24s\le-396r+12<0\). Since \(s\ge(945r-1)/2\), the base-two log of (1) is at most
\[
    12780r+10+88(-396r+12)=-22068r+1066\le -21000r .
\]
At \(s=\lfloor H/2\rfloor-8r\) the same arithmetic gives at most \(-5012r+1066\le-3900r\). All the constants hold from \(r=1\) onward.

A simple dyadic choice, fixed before growing the graph, is
\[
  \eta=2^{-1563[20+24(2+\lceil a/1000\rceil)]}.
\]
Indeed the odd probability of 24 independent Bernoulli errors at \(p_0=\lambda/(1+\lambda)\) is at least \(p_0\), so \(q_-\ge\lambda/2\). The original \(\lambda=(2559/2560)^a\) and \((2560/2559)^{1000}<2\) imply \(L\le4\,2^{\lceil a/1000\rceil}\). At this dyadic choice the mismatch penalty is in the interval used in (1). The shell bound covers the larger endpoint \(\eta_*\) as well.

## Polynomial horizons, edits and complete physical draws

For every \(\pi\)-invariant kernel \(P\), nonnegativity and stationarity give
\[
    P^j(z^0,D)\le \pi(D)/\pi(z^0).
\]
This also holds for any predetermined sequence of \(\pi\)-invariant updates. From \(S=0\) a one-edge walk must visit \(S=\lfloor H/2\rfloor\) before reaching the correct majority. A union bound over \(0,\ldots,T\) proves the stated hitting bound. If a procedure may choose any visited word and make at most \(8r\) arbitrary raw-parity edits, hitting the lower shell is necessary for the final word to have correct majority. Hence for any returned full law \(Q\) from such a procedure,
\[
 \sum_x\frac{\pi_{\rm full}(x)^2}{Q(x)}
 \ \ge\ \frac{(1-2^{-58m})^2\,2^{3900r}}{T+1}.
\]
Use \(21000r\) in the exponent without edits. The inequality is Cauchy–Schwarz on the event defined by the physical switch addresses; arbitrary completions at the drawn syndrome inherit it. For an unbounded stopping time \(\tau\), truncate at \(T\) and add \({\mathbb E}\tau/T\) to the proposal event bound. A polynomial mean running time therefore also has exponential full moment, by taking \(T\) of order \(2^{1950r}\) for the edited case. [Equilibrium majority bound](two-positive-rounds-on-the-first-physical-path-parity.md#physical-costs-for-the-majority-and-for-the-first-half-spin)

## The named first parity

Let \(u=(1+L\eta^{-2})^{-1}>0\). Every site occurs in at most two tables. Its two conditional values thus both have probability at least \(u\), for every exterior parity word. The following statements use the actual random uniform site choice. Starting from \(z^0_1=1\), the probability of visiting the correct value \(z_1=0\) by time \(T\) is at least \(1-(1-u/k)^T\). At \(T=k^2\) the probability both of seeing this correct raw value and of *never* reaching the correct majority is at least \(1-e^{-uk}-(k^2+1)2^{-21000r}\). For fixed strengths and penalty this tends to one.

At a specified time \(t\) the last update of the named site gives the two-sided bound
\[
 u[1-(1-1/k)^t]\ \le\Pr_{z^0}(Z_{t,1}=0)
      \le(1-u)[1-(1-1/k)^t].
\]
The future choices of site in the last-update decomposition are independent of the value just drawn. At the first step there is the sharper upper bound \(L\eta^2/k\), since flipping the coherent terminal violates both its cloud table and its physical match. Through one sweep, \(t\le k\), the chance the root was never chosen is at least \((1-1/k)^k\ge(5/6)^6>1/3\). Its correct endpoint probability is therefore below \(2/3\), whereas at equilibrium it exceeds \(1-(2^{20}-9)^{-1}-2^{-58m}\). The late fixed-time first-bit probability from this coherent initializer remains open.

There is a separate fixed-time result at a different initialization. Put \(A=\{S\le H/2\}\) and start from the target conditioned on \(A\). The published operation erasing the minority component at the named terminal gives \(\pi(z_1=0\mid A)\le(2^{20}-9)^{-1}\). At every later time, the evolving law is dominated by \(\pi/\pi(A)\). Its probability of \(A\cap\{z_1=0\}\) is therefore at most the same constant. Its chance of being outside \(A\) is at most \((t+1)2^{-21000r}\) by the same shell proof, since \(\pi(A)\ge\pi(z^0)\). This gives a wrong fixed-time marginal through all polynomial horizons from the **conditional equilibrium**. The coherent initialization above is explicitly printable and its theorem does not require sampling this conditional equilibrium.

For comparison, the same two printed rounds at \(2^{-44}\le\eta\le1\) have a pointwise-mixing single-edge chain and an exact expected-polynomial full sampler. The proved warm contraction works from any initial state by the common-site coupling. At \(\eta\ge2^{-43}\) all single raw parities strongly favor even, including on both old promises. The decoding-scale obstruction uses the colder law in (1). [Warm physical sampler and mixing bound](exact-sampling-for-two-positive-path-rounds.md) · [Marginal at moderate penalty](two-positive-rounds-on-the-first-physical-path-parity.md#a-necessary-penalty-scale)

## Reproduction

Run `python3 -B experiments/check_cold_switch_parity_walk.py`. It builds eight coherent words on paths of up to 155,610 parities, compares 24 cloud cuts and 96 single-parity cost changes with the printed tables, and checks 2,048 integer shell bounds. On a six-site positive equality cycle the checker propagates 448 exact transitions and follows both hitting events through 32 updates. Their respective probabilities there are approximately 0.0002584 for the opposite majority and 0.0004102 for the opposite named bit. On a reduced physical path independent transfer checks 16 microscopic syndrome masses, 128 conditional flows and eight weighted enclosures at a warm and a colder penalty. Six actual parity updates and two complete microscopic draws exercise the transition and completion entry points. [Constructor, one-site sampler and completion](../experiments/cold_switch_parity_walk.py) · [Exact comparisons](../experiments/check_cold_switch_parity_walk.py)
