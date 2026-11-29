# Extensive aligned record evidence on the cold triangle laps

Consider the original positive-helper, all-\(A\) stratified three-lap layout at \(t=2^{-256}\), with the two internal-wall inequalities of the four-phase theorem. Prescribe the same even geometric record \(\alpha\) at any \(k\) of its \(n\) triangle names. These pins may include any of the three joins. All private bits, starts, helpers and pads remain free. If \(2^{77}k\ge n\), the full conditional law has an exact expected-polynomial-bit-time sampler and a deterministic relative approximation scheme for its absolute partition and complete atom scores. In particular this holds at \(k=n/4\). The layout is supplied under the two wall promises. The running-time constants use the fixed original temperature. [Native model and wall promises](four-phase-sampling-on-dense-frustrated-triangle-laps.md) · [Previously established local evidence bounds](deterministic-counts-on-dense-frustrated-triangle-laps.md)

For the quarter-pinned problem there is a short absolute bound on every competing phase. In canonical open units the three rival strict sectors together weigh at most
\[
 3(1/2048)^k(1+31/16384)^{n-k}.
\]
This is at most \(3\cdot4^{-n}\) already for \(k\ge3n/16\). Joining the three open laps can only reduce the start-averaged rival masses in these units. Small positive masses matter for an exact draw. The algorithm retains them.

## Record pins in a majority chart

Each name has four possible even records \(Z_v\) and eight choices of private error bits. At its slot \(i\) on lap \(j\), the actual geometric difference is \(b_i=(Z_v)_j\oplus(i\bmod2)\). The canonical open reference fixes the three uncharged start errors to zero. In chart \(\beta\), the baseline label is \((\beta,000)\). A strict majority has more than half the names at this baseline, ignoring start errors for ownership. The open baseline weighs one. A nonbaseline connected component of size \(s\le n/2\) has each labeled weight at most \(2^{-14s}\). Every nonempty such component also costs at least one whole cold energy unit. Component weights multiply across separated supports on the degree-six host. Larger components have zero gas activity. These bounds and the canonical unowned mass at most \(32^{-n}\) follow from the two supplied wall inequalities. [Component bounds and exact treatment of unowned words](four-phase-sampling-on-dense-frustrated-triangle-laps.md#a-reference-on-three-open-laps)

In the aligned chart retain only nonbaseline labels with record \(\alpha\) at a pinned name. Vacancy there also has record \(\alpha\), so every configuration of this gas respects the pins. Write \(Z_\alpha\ge1\) for its full open gas partition before the strict-majority test. In a rival chart every pinned name must be occupied. It has at most eight allowed flags while an unrestricted occupied name has at most 31 labels. For a given support the connected components are determined. Sum their label bounds, then sum over optional unpinned sites, to get the displayed rival estimate with \(r=31/16384\). The rational inequality \(4^{16}2^{-33}(1+r)^{13}<0.513\) proves the \(3n/16\) cutoff. At \(k\ge n/2\) every rival strict sector is empty. There can still be unowned configurations even when all geometries are pinned, since private errors affect strict ownership.

## Exact selection of rare rival sectors

Use the filtered label lists in a rival chart but allow baseline vacancies as possible proposals at the pins. Multiply each component weight by \(2^b\), where \(b\) counts its pinned names. Denote the resulting gas partition by \(\widehat Z_\beta\) and give this chart prefactor \(2^{-k}\). Retain a gas word only if it owns the strict sector and has the required record at every pin. Exactly \(k\) pinned sites are then occupied and the prefactor cancels the entire extra weight. This restores each accepted configuration with its original canonical mass.

A labeled component now weighs at most \((2\cdot2^{-14})^s\). The ordinary 31-slot thinning at each occupied site uses this larger denominator, with unused slots rejected. It samples the new activities exactly. With \(\widehat r=2r\), the maximum total rate on a closed neighborhood is \(7\widehat r<1/8\), so the induced-host vacancy coins, the exact weighted chart selector and the coupling-from-the-past gas draws all apply. Conditional decoration by repeated thinning retains polynomial expected work after averaging over connected components since \(36\widehat r<1\). [Weighted gas and exact chart selection](physical-xor-tables-with-the-parents-supplied.md)

For \(L=1,2\) the sum of all nonempty component activities through a fixed root is bounded by
\[
 \omega_L=t\sum_{s=1}^{18}36^{s-1}(31L)^s
           +\frac{Lr(36Lr)^{18}}{1-36Lr}.
\]
There are at most \(36^{s-1}\) rooted connected sets of size \(s\). Small components use their unit-energy bound, and the larger ones use the per-site activity bound. Dropping incompatibilities gives \(\log\widehat Z_\beta\) at most the sum of component activities. Components missing all pins can be charged to any one of their sites at the unboosted rate. Components meeting the pins can be charged to one such pin. Thus
\[
 \log(2^{-k}\widehat Z_\beta)
       \le n\omega_1+k\omega_2-k\log 2 .
\]
The exact rational \(2^{77}\omega_1+\omega_2\) lies below \(3/5\) (approximately \(0.567314522\)). Since \(\log2>2/3\), the effective mass of each entire rival proposal is at most \(e^{-k/15}\) when \(n\le2^{77}k\). This controls the cost of drawing and possibly rejecting it even if its strict pinned sector is extremely rare.

Select the aligned gas with mass \(Z_\alpha\), the three rivals with masses \(2^{-k}\widehat Z_\beta\), and an unowned entry with envelope \(32^{-n}\). The latter uses the original exact canonical rank allocation and tests the evidence on the returned word. Its possible \(32^n\operatorname{poly}(n)\) work has polynomial expectation after selection. Every accepted open pair now has its original canonical weight divided by the same proposal normalizer. Restore three fair start-error flags, which preserves all geometric pins. Apply the genuine printed/open probability using both helper corners at each start. Only the final accepted geometry and private word are completed with the true native root, pads and helper conditionals.

For a uniform cost bound, the aligned gas is chosen with probability at least \(1/5\). A specified site is occupied with probability at most \(\omega_1\) by removing its component. Thus except on probability \(11\omega_1\), it has a strict majority and all at most nine seam names at baseline, by Markov and a union bound. Conditional on the three restored flags being zero, the printed correction there is one for phase zero and \(t(1+t)/2\) for a nonzero even phase. The mean success per proposal is at least \(t/100\) on every order in the stated range. This explicit floor can be small for a nonzero phase. Small residual geometry spaces in the implementation use exact printed binary traces directly. The resulting full conditional sampler has reverse second moment exactly one. [Implemented charts, joins and direct private-bit sampler](../experiments/aligned_record_pins_on_dense_laps.py)

## Deterministic relative inference

In units of \(8W_*\), where \(W_*=2^{6n+1}t^{9n/2}\), let \(T_E\) be the true printed pinned partition. In the full aligned gas let \(A\) be the unnormalized integral of the printed join factor averaged over the eight free starts. Removing the surplus words of support at least \(n/2\) and allowing the missing rival and unowned words gives
\[
 A-\sigma\le T_E\le A+\rho,\qquad
 \sigma=2^n r^{n/2}<8^{-n},\qquad
 \rho=32^{-n}+\min\{3(8\cdot2^{-14})^k(1+r)^{n-k},\
                                     3\cdot2^{-\lfloor k/16\rfloor}\}.
\]
The second rival bound uses \(n\le2^{77}k\). Take the rival contribution to be zero when \(2k\ge n\). The baseline start-averaged printed weight \(f_\alpha\) is a computable lower bound on \(T_E\), at least \(J=(\sqrt t(1+t)/2)^3>0\). The same pointwise join floor gives \(T_E\ge J(Z_\alpha-\sigma)\ge JZ_\alpha/2\).

If \(16(\sigma+\rho)>\epsilon f_\alpha\), sum the printed partition directly. Enumerate the \(4^{n-k}\) compatible geometries and for each take the trace of the \(3n\) private two-state matrices with their actual printed wrap. This gives the absolute mass after restoring the native unit and matrix scales. At \(k\ge3n/16\) this branch has \(4^n=O(1/(\epsilon J))\). On the larger density range its cost is still polynomial in \(1/\epsilon\), since \(\rho+\sigma\le O(2^{-n/2^{81}})\). The latter polynomial has a much larger fixed exponent. If \(n-k=O(\log n)\), enumerating the compatible geometries is polynomial in \(n\). Unranking the private bits from their printed binary traces then gives an exact draw.

Otherwise enclose \(A\) using the existing deterministic sum over components meeting the at most nine seam names. Use the aligned chart's filtered label choices everywhere. The original rooted tail bound and induced-host interval widths still apply since every activity decreased. Terminal gas partitions have relative error at most \(\epsilon/16\), and the retained terms are nonnegative, so their numerical width is at most that fraction of the retained mass. Increasing the component cutoff to \(O(\log(1/(\epsilon J))+1)\) makes the omitted weight at most \(\epsilon JZ_\alpha/16\) by the rooted geometric tail. Together with \(\sigma+\rho\le\epsilon f_\alpha/16\) this yields positive endpoints of relative width at most \(\epsilon\). If the size cap comes first all seam components have been included. An atom outside the evidence has probability zero. For any other complete word, dividing its literal \(t^{V}\) by the partition endpoints gives its relative score. [Seam sums and induced-host bounds](deterministic-counts-on-dense-frustrated-triangle-laps.md#deterministic-local-sums-at-the-printed-joins)

On the four-name layout the checker tests every nonempty subset of names at all four phases. It compares 3,720 individual accepted chart labels, including start-flag averages, and 480 pinned sector masses to independent threshold traces. It explicitly draws from every rival and the unowned sector under a single pin, compares exact and approximate quarter-pin counts at eight names, and verifies 40 native completions across 10,608 printed rows. The density result applies to pins agreeing on one record and to the original positive helper signing on the supplied wall promises. [Native atom and rival-sector controls](../experiments/check_aligned_record_pins_on_dense_laps.py)
