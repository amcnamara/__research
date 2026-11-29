# Clone bias in arbitrarily correlated compact SAT words

On both promises of the genuine compact reduction, every joint law with exactly uniform complete words on its large exterior components has mean optimized loss strictly above \(3S/32\) at sufficiently large size. The probability of a strict pass is at most \(2\exp(-cN)\), where \(S\) counts ordinary clauses and \(N=\Theta(\sqrt{\log(S+3)})\) is the printed clone count. This includes arbitrary quantum dimension, unrestricted common information, and free completion of small components. On every perfect input the exponent is sharp given a reference, using one biased shared bit.

The same theorem holds simultaneously for all output laws on a common event of the original square-free random spread. For fixed \(t\ge2\), requiring only \(t\)-wise uniformity within each large component changes the sharp probability on perfect inputs to \(\Theta_t(N^{-\lfloor t/2\rfloor})\). Even two-wise uniformity rules out a passing mean. The lower bounds concern the representation of a supplied passing exterior. The actual bounded-bit samplers return named words for either native printer. [Sharp giant and biased-bit sampler](a-biased-shared-bit-at-the-compact-sat-verifier.md)

## A pointwise price for every assignment of the received sites

Take the 60-slot smoothed star system immediately before its tuple expansion. Include each of its \(H\) virtual copies from the connectivity construction. If the tuple expansion has several connected components, number the copies separately in each component and collect the copies with the same number into a virtual sheet. Restrict the final word to each sheet. A gluing of sites in different copies preserves every site within an individual original component. Give unused clone indices arbitrary bits. The new star and row multiplicities are equal across the original smoothed stars and sheets. [Tuple approximation, expansion and connections](growing-incidence-girth-at-the-hard-repair-shore.md) · [Compactness and pendant count](enumerating-every-exterior-component-in-the-balanced-sat-reduction.md)

At each such star and slot select the clones on its shore of the giant for the corresponding exterior pair. These \(m\ge(1-\beta)N\) distinct sites all belong to one observed large component, where \(\beta=(1-\sqrt{1-4\delta_0})/2\) and \(\delta_0=3\eta/2^{62}\). Counted with repetitions across slots, they define the following statistic of the actual word. On one slot put
\[
                    Y=\frac{1}{N}\left|\sum_{\rm selected}(x_v-1/2)\right|.
\]
Use literal truth bits in the recovered compiler gauge, including any fixed coordinate flips needed to undo a relabeling. Write \(\bar Y\) for the average over all 60 slots, sheets and stars with their printed weights. The absolute bias of the full slot of \(N\) clone bits is at most \(Y+\beta/2\), whatever values the unselected sites have.

For the product of 60 independent draws from the individual clone fibers, replace their Bernoulli truth probabilities one at a time by \(1/2\). The normalized optimized star loss changes by at most \(1/30\) times the sum of the absolute changes. Indeed, couple the changed bit monotonically. At most one critical indicator changes and the pivot's minimum changes by at most one. The fully fair product has normalized mean \(h=27065987806868645/288230376151711744\). For each fixed word the final tuple list approximates this star's product price to error at most \(\eta\). Its error on each of the \(2^{60}\) disjoint Boolean boxes is at most \(\delta_0\) and the normalized cost is in \([0,1]\). These are deterministic statements on every word.

Let \(L(x)\) be the loss optimized over all pivots at that exterior, and put \(b=h-20\eta-\beta\). Subsequent joins, optional divisibility padding and degree-disclosing pendants contribute at most \(19\eta\) of all ordinary rows. Dropping them still gives
\[
                         L(x)/S\ \ge\ b-2\bar Y(x).                    \tag{1}
\]
Indeed, if their fraction is \(j\), the original rows contribute at least \((1-j)(h-\eta-\beta-2\bar Y)\), and the bracket never exceeds one. The discarded rows have new pivots. A lower bound also holds for every unoptimized assignment of the pivots and for every microscopic completion. Equation (1) prices unrestricted integer assignments on the output of the compact tuple compiler, including its variant deleting repeated right questions before smoothing. It uses its actual sixty-slot tuple test. [Distinct-contact reduction](choosing-compatible-local-words-on-the-complete-balanced-printer.md) · [Pointwise microscopic loss](lean-pointwise-loss-for-both-five-row-printers.md)

## Correlation across every component is allowed

Under any joint law whose large complete words have uniform marginals, the selected \(m\) bits on one slot are independent and fair. Therefore \(\mathbb E Y\le1/(2\sqrt N)\). For \(z\ge0\), its two signed exponential moments give
\[
               \mathbb E e^{zY}\le 2\cosh(z/(2N))^m
                            \le 2 e^{z^2/(8N)}.
\]
Pointwise convexity gives \(e^{z\bar Y}\le\operatorname{avg} e^{zY}\), even when all slot statistics are identical. Combining with (1), for \(q<b\),
\[
  \mathbb E[L/S]\ge b-N^{-1/2},\qquad
  \Pr[L\le qS]\le 2\exp[-N(b-q)^2/2].                              \tag{2}
\]
The mean bound uses just unbiased pairwise independent bits within each slot. It applies as well to t-wise uniform full named words for every \(t\ge2\). If adaptive edits can touch at most \(eS\) clauses, replace \(q\) by \(q+e\). At \(\eta\le2^{-25}\), \(b-3/32>1/8000\). For example \(N=2^{36}\) gives a conservative exponent \(8388608/15625>536\). This numerical value illustrates the rate at the stated parameters.

The words may instead have nonuniform marginals \(\nu_C\). Average \(D(\nu_C\Vert U_C)\) in nats over the slot selections, counting a component once at every slot it supplies, with the same weights as in (1). Call the result \(\bar D\). The entropy variational inequality applied to \(zY\) on one entire component gives \(\mathbb E_{\nu_C}Y\le[D(\nu_C\Vert U_C)+\ln 2]/z+z/(8N)\). Optimize \(z\) after averaging. A normalized mean at most \(q<b\) requires
\[
                        \bar D\ge N(b-q)^2/2-\ln 2.                  \tag{3}
\]
This is a deficit in the entropy of the named words themselves. An arbitrarily large state producing perfectly uniform named marginals has zero deficit. A source assigning probability \(p>0\) to a strict pass must meet (3) for its **conditional** marginals on that event. Under unconditional uniformity each conditional density is at most \(1/p\), recovering the exponent in (2).

## The original random cover

Let \(s\) be the compact base size and \(K=\Theta(s^3)\) the published number of intact copies. Fix an arbitrary complete exterior \(x\) on the lifted sites before square switches. Choose one uniform copy independently at each base component to obtain an exterior \(X\) on the base, and let \(B(x)=\mathbb E_X L(X)\). The expected optimized loss of \(x\) under independent edge permutations is \(KB(x)\). Each base pivot has 30 distinct component contacts, giving the identity separately at that pivot. The same slot appears at many pivot copies, so a concentration argument is needed for the realized cover. Each revealed permutation entry has conditional difference at most two by transposing the two possible images. With \(\xi=(h-3/32)/8\), a union bound over the \(2^{Kn_E}\) possible exterior words gives the one-sided estimate
\[
       L_{\rm perm}(x)/(Ks)\ge B(x)/s-\xi\quad\hbox{for every }x
\]
except with probability at most \(\exp[-\xi^2 Ks/16]\). Here the published choice \(n_E\ln 2/s<\xi^2/16\) absorbs the union. This compares to each particular word's own projected price on either promise. [Permutation exposure and original strength choice](whole-component-pivot-laws-on-a-linear-cover-of-the-compact-verifier.md)

The base has \(O(Ds)\) squares, where \(D=O(\sqrt{\log s})\) is its maximum component incidence count, since a first pivot contact, another of its thirty contacts and another pivot at a component determine all but a bounded number of choices (the fourth incidence must be present). Each base square has one lifted square in expectation. Thus with probability \(1-o(1)\) at most \(s^2\) square switches are needed. At most \(K-1\) further switches connect the graph, changing the optimized loss at any fixed word by at most \(2(s^2+K)=o(Ks)\) altogether. The charged attachment adds \(o(Ks)\) rows and merges one old component with a cycle. The tree branch keeps the base. The exact permutations satisfy these properties with probability \(1-o(1)\), and the original worst-case bounded-bit permutation sampler loses at most \(1/64\) in this probability. [Sparse square count and actual edits](how-many-whole-components-can-one-source-reach-in-the-random-sat-cover.md)

After the compact base comparison (1), \(\mathbb E_X\bar Y(X)\) is exactly the average of the same slot statistics over the \(K\) intact component copies. Each selected clone group fits in one such copy, including restriction of the merged component at the attachment. For every fixed output of this common good event there is consequently a pointwise inequality (1) with \(b'=b-\xi-o(1)\), and with the copy average for \(\bar Y\). It holds for all assignments simultaneously, so a joint law may depend on **all** the realized wiring and signs. The \(o(1)\) can be taken as the normalized switch and attachment allowances. Equations (2) and (3) apply with \(b'\), which exceeds \(3/32+1/8000\) for sufficiently large sizes at the published small \(\eta\). The actual worst-case bounded-bit exceptional fraction is separate from the passing probability conditional on a good printed instance. For a specific wiring outside this common event the fair-product and restricted-source bounds from the preceding note still apply. [Bounds independent of wiring](a-biased-shared-bit-at-the-compact-sat-verifier.md)

## Exact rate for fixed local independence order

Set \(t=2d\) or \(2d+1\), \(d\ge1\) fixed. On one selected clone group of \(t\)-wise uniform bits, expand the \(2d\)th power of the sum of their signs. Every term survives only if all multiplicities are even. Pairing equal positions bounds the surviving terms by \((2d-1)!!\,m^d\). Jensen's inequality for \(\bar Y^{2d}\), followed by Markov, yields
\[
             \Pr[L\le qS]\le\frac{(2d-1)!!}{N^d(b-q)^{2d}}.        \tag{4}
\]
Use \(b'\) on a good spread. No central independence between words is needed.

To attain the order on perfect inputs, take a supplied passing exterior \(x^*\). If \(M\) is the maximum number of sites in a component, choose \(w=\lceil\log_2(M+1)\rceil\). Within each component index its sites by distinct nonzero \(a\in\mathbb F_{2^w}\). Print the site of \(x^*\) translated by the dot product of a common \(dw\)-bit seed with the binary column
\[
                                (a,a^3,\ldots,a^{2d-1}).
\]
Every set of up to \(2d\) columns is independent over \(\mathbb F_2\). A nonempty zero sum of \(j\le2d\) of them would give zero at each odd power through \(2d-1\). Squaring repeatedly gives all powers \(1,\ldots,j\). Their matrix on the distinct nonzero indices is an invertible Vandermonde matrix times an invertible diagonal, contradicting its action on the all-ones vector. For odd \(t\) add one common fair bit to every output site. All odd-sized parities are now fair, while nonempty even restrictions of size at most \(2d\) already had zero bias. This gives exact \(t\)-wise uniformity. At the zero seed the microscopic minimizing section passes, so the success probability is at least \(2^{-dw-(t\bmod 2)}=\Omega_t(N^{-d})\). The field, columns and literal words can all be computed in deterministic polynomial time from the reference and the random seed. For example one may enumerate irreducible binary polynomials through degree \(w\) by trial division in time polynomial in \(M\). The construction uses the classical binary BCH check columns. [Bose and Ray-Chaudhuri (1960)](https://www.sciencedirect.com/science/article/pii/S0019995860902874) · [Named-site sampler](../experiments/limited_independence_on_named_component_words.py)

For full-word uniformity, the bounded-time binary-label construction achieves at least \(2^{-M-1}\), matching (2) in exponent on the compact family and its good spreads. For fixed \(t\) the smaller seed above instead achieves the order in (4). Each statement gives an actual word when a reference is supplied. An input-only witness constructor for every reduced satisfiable instance remains open.

## Finite checks

On a 15+15 star with six variable slots and 27 fixed rows, all 262,144 prices of retained two-clone tuples matched the product calculation and its single-slot perturbation bound. In a three-copy spread, 41,472 whole-copy price terms and 13,824 pivot switches reproduced the base comparator. The checker tested 22,770 incomplete-group moment endpoints, 141,799 binary restriction ranks and 358 directly enumerated marginal probabilities.

On the 61-clone connected input of the preceding note, the constructor used seven fair shared bits at order two and fifteen at order five. Zero seeds returned actual zero loss each time. The other seeds lost 1,271 and 763 clauses on the 208,620-row bare print, and 1,108 and 1,207 on the 274,500-row decorated print. Every native score equaled its corresponding ordinary score. This finite control uses a binary implication solver to acquire its reference. Equations (1)–(4) make the asymptotic claims on the original compiler. [Literal checks and switches](../experiments/check_clone_bias_in_correlated_component_words.py)
