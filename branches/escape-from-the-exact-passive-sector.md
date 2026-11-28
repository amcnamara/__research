# Escape from the exact passive sector on a signed expander

Take the degree-nine bipartite Margulis double on \(n=2s^2\) raw sites, \(4\mid s,\ s\ge8\), with antiequality on every edge. Its two balanced satisfying gauges are \(h,\bar h\). Start by drawing the **exact physical distribution conditional on passive selector majority** and retaining its raw word \(X_0\). Let \(\nu_0\) be this raw law. At the original fixed compiler strengths, uniformly over legal physical layouts, the following hold.

* For any prescribed sequence of kernels preserving the physical raw marginal and changing at most \(7n/16\) bits per step, the probability of reaching a passing word through time \(T\) is at most \((T+1)2^{-n}\). Any output observed through that time, with arbitrary physical completion, has relative second moment at least \(2^{n-2}/(T+1)\).
* One physical heat bath on the pair \(\{x,x\oplus h\}\) instead passes with probability at least \(1-2^{-7n/32}-2^{1-3n/8}\). A spanning tree supplies \(h\). At the common fixed passive- and clamped-sampling strengths both the initialization and this update take expected polynomial bit time. At every original strength a guarded Metropolis version takes expected polynomial time for one update from a supplied passive sample.
* The same fixed pair update has full moment at least \(2^{703n/16-3}\), even after arbitrarily many updates in that pair. More generally, consider any procedure from \(\nu_0\) such that **each of the two gauges** can be returned from at most \(L\) possible initial raw words. Its full moment is at least \(\exp(\lambda n/256)/(9L)\), where \(\lambda>0\) is the original fixed body penalty. This includes arbitrary resampling inside fixed cells of size at most \(L\), even cells containing both gauges, and permits any computation on the input and physical completion.

Passing means fewer than half the raw NO violation threshold. The local barrier also holds for joint physical kernels initialized with the full passive conditional and obeying the same raw jump bound. [Expander construction and zero-start barrier](passive-escape-on-a-signed-expander.md) · [Exact passive initialization](preparing-the-passive-physical-source.md) · [Physical compiler](interior-selector-marginal.md)

The initial passive distribution is now itself executable at every original strength on a specified legal packet ordering of this double. Combining its exact draw with the guarded first-step implementation below gives the same passing probability from scratch on that layout. [Perfect passive sampler](perfect-passive-sampling-on-the-signed-expander.md)

## Starting tails and the shell divided by the whole passive mass

Use \(m=9n\) clauses, \(10n\le N=\lceil\sqrt{10n}\rceil^2\le11n\) selectors and \(A_0=b_-^M\) for the common lower bridge factor. Write \(W(x)\) for full reduced mass and \(W_{\rm p}(x)\) for its restriction to canonical passive majority, with \(Z_{\rm p}=\sum_x W_{\rm p}(x)\). The fixed-word chart bound gives \(B<2^{1/16}\), \(A_0\le Z_{\rm p}\), and
\[
 W_{\rm p}(x)\le A_0B^N\lambda^{|x|},\qquad
 W(x)\le A_0B^N[\lambda^{|x|}+2^N(2\lambda)^{f(x)}].
\]
Here \(f\) counts failed raw clauses. At weight \(j\) its minimum is \(9|n/2-j|\). The usual gap parameter \(0<\gamma\le1/2\) satisfies \(\log_2(1/\lambda)\ge96/\gamma\). The physical YES passing mass is at least \(1-0.55^N\). [Word and shell comparisons](passive-escape-on-a-signed-expander.md#the-shell-compared-with-the-starting-atom)

Let \(S=\{n/32\le|x|\le15n/32\}\). Summing the preceding two bounds gives
\[
 \nu_0(|X_0|\ge n/32)\le 2^{-21n/16},\qquad
 \frac{W(S)}{Z_{\rm p}}\le2^{-21n/16}+2^{-449n/32}\le2^{-n}.
\]
For the initial tail use at most \(2^n\) words and \(\lambda\le2^{-96}\). On the shell the active term also has \(f\ge9n/32\). Pointwise \(\nu_0(x)\le W(x)/Z_{\rm p}\), and the latter measure is stationary under every specified kernel. Thus each visit probability at a positive time is at most \(W(S)/Z_{\rm p}\). Starting below \(n/32\), the first crossing of this weight must land in \(S\) at the stated jump radius. Earlier words have \(f\ge m/4\) and fail. The initial tail and the union of the \(T\) possible visits give the hitting bound. Cauchy–Schwarz on passing gives the moment claim. In the joint model the passive conditional is pointwise dominated by the unnormalized full law divided by \(Z_{\rm p}\). Projecting the shell proves the same hitting estimate even if the raw trajectory has memory.

## The gauge heat bath from a typical passive word

Let \(D=\log_2(1/\lambda)\ge96\). Tilting the passive binomial sum by \(2^{D-6}\) gives
\[
 \nu_0(|X_0|>n/D)
 \le B^N(1+2^{-6})^n 2^{-(1-6/D)n}\le 2^{-7n/32}.
\]
Here \((65/64)^{32}<2\). If \(|x|\le n/D\), the active term in the upper bound for \(W(x)\) is at most one inside the brackets, since \(f(x)\ge9(n/2-n/D)\). Consequently \(W(x)\le2A_0B^N\). The word \(g=h\oplus x\) fails precisely the edges crossing the defect set of \(x\), at most \(9n/D\). This is strictly below \(\gamma m/2\). Setting all selectors active, choosing the correct private gates, and leaving all rewards free gives
\[
      W(g)\ge A_0 2^N\lambda^{9|x|}\ge A_0 2^{N-9n},\qquad
      W(x)/W(g)\le 2^{1-3n/8}.
\]
The exact pair heat bath chooses according to these two weights. Add the exceptional initial tail to bound its failure probability. The clamped rejection race samples the pair exactly by jointly restarting the label and its clamped trial. [Executable two-word heat bath](passive-escape-on-a-signed-expander.md#a-tree-gauge-gives-an-executable-half-size-update)

There is also an **exact invariant Metropolis update at all original strengths** with expected polynomial cost for its first step from the supplied passive sample. Guard the symmetric involution \(x\leftrightarrow x\oplus h\) by requiring at least one endpoint in \(A=\{|x|\le n/D\}\). Test membership through the rational inequality \(\lambda^{|x|}\ge2^{-n}\). From \(A\), the weight comparison proves that the proposal has acceptance one, so emit its passing mate directly. When neither endpoint lies in \(A\), stay put. Only the reverse case \(x\notin A,\ x\oplus h\in A\) needs an exact weight ratio. Enumerate the \(2^{2N+m}\le2^{31n}\) clamped assignments of selectors, gates and rewards, using three-state transfer at each to obtain both rational weights. Ordinary Metropolis acceptance then gives detailed balance on every raw word.

In the reverse case \(|x|\ge n/2-n/D\), whose passive probability is at most \(2^nB^N\lambda^{n/2-n/D}\le 2^{(2+11/16-D/2)n}\). This pays for the exhaustive branch even at \(D=96\). The guarded kernel passes with probability at least \(1-2^{-7n/32}\) on this first step. The expected running-time estimate uses the indicated initial distribution. At any prescribed reverse word the displayed implementation can use exponential time.

Only initial words \(\bar h\) and \({\bf1}\) can return \(\bar h\) under any subsequent operations restricted to the same pair. Together they have passive probability at most \(2B^N\lambda^{n/2}\). Also \(W(\bar h)\ge A_0 2^N\), while summing the full word upper bound gives \(Z\le A_0B^N2^{N+n+1}\). The single atom \(\bar h\) gives
\[
 C\ge \frac{(2^{-n-1}B^{-N})^2}{2B^N\lambda^{n/2}}
       \ge 2^{703n/16-3}.
\]

## Small incoming sets at the two gauges

A stronger comparison controls procedures able to reach either gauge from their initial cells. Write \(\widetilde W_b(x)\) for physical mass with homogeneous selectors \(b^N\), including all gates, rewards and ternary spins. In the isolated model, integrating the two opposing gate bits of every raw edge gives the constant \(A=(1+\lambda)(1+\lambda^2)\), with additional factor \(t=2\lambda/(1+\lambda^2)\) on a failed direction when its selector is active. To see this, the repeated trailing literal is true at one implication and false at the other. The first gate sums to \(1+\lambda\). The second gives \(1+\lambda^2\), except that a failed active clause gives \(2\lambda\). In particular the homogeneous-zero raw law has weight proportional to \(\lambda^{|x|}\), and the homogeneous-one law to \(t^{f(x)}\).

At fixed \(x\), compare a selector set \(S\) flipped from \(b^N\) with its homogeneous reference. Each selector can save at most one pin factor \(\lambda\) or wall factor \(t\), and at most a factor two on its own reward. Selector disagreements still cost \(\lambda^{J|\partial S|}\). For the physical comparison delete every bridge incident to any pair belonging to an affected whole gate, pin, reward, selector equality, or probe. At most \(D_2|S|\) pairs need this treatment, where \(D_2=a(6+2J\Delta)+1\) and \(\Delta=8\). In the isolated conditional given \(x,\tau\), each gate or reward and all its private pairs are independent of the other groups. After these deletions the residual bridge expectation is therefore exactly the same, even at arbitrary physical order and fixed \(x\). Reinstating them gives distortion at most \(\rho^{2D_2|S|}\). Since \(\rho^{2D_1}\le2\) for \(D_1=a(5+2J\Delta)+1\), we have \(\rho^{2D_2}<3\). With \(Jh_{\rm sel}-5\ge1\), the resulting ratio is at most \(u^{|S|}\) for \(|S|\le N/2\), with \(u=6\lambda^5\). Each majority chart at fixed \(x\) consequently lies between its homogeneous mass and \((1+u)^N\) times that mass. [Group deletion for integrated private bits](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

Next change a set of \(j\) raw sites at homogeneous selectors. At most \(j\) pins and \(18j\) five-clause gates need group deletion, using at most \(91aj\) private pairs. Thus the physical ratio differs from the isolated ratio by factors between \(L_0^{-j}\) and \(L_0^j\), where \(L_0=\rho^{182a}\le 2^{91/21}<32\). This uses the same local deletion, now at fixed selectors. For every raw word,
\[
 \nu_0(x)\le
 \frac{(1+u)^N(32\lambda)^{|x|}}{(1+\lambda/32)^n}
 \le e^{-\lambda n/128}.                                        \tag{1}
\]
For the denominator sum the homogeneous-zero lower comparison against \(\widetilde W_0(0)\). For the exponent use \(N\le11n\), \(66\lambda^5\le\lambda/128\) and \(\ln(1+\lambda/32)\ge\lambda/64\).

Let \(h_*\) maximize \(\widetilde W_1\) among \(h,\bar h\). For a word at distance at most \(n/2\) from one of these two gauges, let \(D'\) be its difference set from that gauge. Its homogeneous-one weight relative to \(\widetilde W_1(h_*)\) is at most \(32^{|D'|}t^{|\partial D'|}\). We bound the sum over such sets. The raw double has expansion at least \((8-5\sqrt2)/2>2/5\) by the centered-indicator bound for its second eigenvalue. Every nontrivial cut also has at least two edges. Indeed the difference of left and right degree sums in the cut set is a multiple of nine, whereas a single leaving edge would make this signed difference \(1\) or \(-1\). Connectivity rules out zero. These facts allow parallel edges. [Bipartite double calculation](passive-escape-on-a-signed-expander.md#a-regular-bipartite-source-with-an-exact-loss-profile) · [Margulis spectral estimate](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

Each connected component of a minority difference set of size \(j\) has boundary at least \(\max(2,2j/5)\). The number of connected \(j\)-sets containing a given site is at most \(81^{j-1}\), by a canonical traversal of a spanning tree and the degree-nine port labels. Dropping compatibility between candidate components and using \(1+v\le e^v\) bounds the minority-set sum by \(e^{n a(t)}\), where
\[
 a(t)\le \sum_{j\ge1}81^{j-1}32^j t^{\max(2,2j/5)}
       \le (4\cdot81^3 32^4+2\cdot81^4 32^5)t^2
       \le 2^{52}t^2 .
\]
The tail starts at \(j=5\) and its ratio \(81\cdot32\,t^{2/5}\) is below one half. The full active-majority mass is therefore at most \(2(1+u)^N e^{n a(t)}\widetilde W_1(h_*)\). Its probability is at least \(31/32\) on the satisfiable instance. Using \(66\lambda^5\le\lambda/2048\) and \(a(t)\le2^{54}\lambda^2\le\lambda/2048\), we obtain
\[
                        \pi_X(h_*)\ge \tfrac13 e^{-\lambda n/1024}.   \tag{2}
\]
All estimates use only original compiler inequalities.

If a randomized output procedure can emit \(h_*\) from at most \(L\) starting words, (1) gives \(Q_X(h_*)\le L e^{-\lambda n/128}\), regardless of the choice probabilities on these words. Applying (2) to that atom proves the claimed moment lower bound. A fixed partition cell containing both gauges may give many passing outputs while its initial supply still obeys this bound. Allowing different partitions at successive updates requires counting the actual union of incoming initial words.

For prescribed successive raw kernels a sharper bound charges their incoming probabilities. Put \(L_t=\max_y\sum_x K_t(x,y)\). The elementary inequality \(\|qK_t\|_\infty\le L_t\|q\|_\infty\), followed by (1) and (2), gives
\[
                   C\ge\frac{\exp(3\lambda n/512)}
                                  {9\prod_{t=1}^T L_t}.
\]
For an arbitrary reported visited state, replace the denominator product by \(\sum_{s=0}^T\prod_{t=1}^s L_t\) with empty product one. Indeed its probability of returning \(h_*\) is at most the sum of all visit probabilities. A cell kernel on cells of size \(a_t\) has \(L_t\le a_t\), including when the partition changes at each step. Thus even a sequence of global two-word updates needs linearly many steps in \(n\) for polynomial full moment at fixed \(\lambda\). This argument uses the actual kernel column sums and also applies to nonstationary prescribed raw kernels.

The finite control sums 4,096 microscopic configurations and checks 160 integrated selector and raw ratios. It verifies 256 exact event dominations on a time-inhomogeneous trajectory, its column-sum bounds through every prefix, 1,024 incoming-set estimates, and all 155,543 nonempty minority cuts in two small bipartite doubles. Eighteen exact scaled binomial sums check the two passive tails. [Exact control](../experiments/escape_from_a_physical_passive_sector.py)

    python3 -B experiments/escape_from_a_physical_passive_sector.py
