# Core sign parity from a balanced leaf Fourier outcome

On a growing connected family of proper bounded-degree XOR packets, a global Hadamard measurement of fresh warm records distinguishes a consistent signing from a far signing in **expected \(O(r)\) records with zero error**. Here \(r\) counts core equations. At \(\eta=7/8\) each supplied record has amplitudes proportional to \(\eta^{V(x)/2}\) on \(|x\rangle|V(x)\rangle\), where \(V\) is the actual printed clause loss. Measure the loss \(v\), apply Hadamards to every old qubit, and measure the output \(h\). The statistic uses \(v\) and one specified Hadamard bit per private-leaf pair. The two signings have opposite cold first-parity decisions and their cold \(\log_2 Z\) values differ by more than \(12m\) for \(m\) printed clauses. The previously established two-qubit and one-indexed-query restrictions on the same sources require exponentially many records.

The observable recovers the parity of the core signing for every signing on the constructed scopes. A consistent signing has even parity, and the far signing in this decision comparison has odd parity. Far signings of even parity also exist. The readout uses the supplied states and public scopes. [Fresh-record and access models](quantum-access-to-warm-clause-loss-records.md) · [Cold decision and partition gap](warm-scalar-loss-samples-with-local-pins.md#cold-precision-native-word-generation-and-the-third-pin) · [Executable readout and exact laws](../experiments/fourier_leaf_measurement_for_warm_loss.py)

## What the measured spectrum contains

Let \(D\) be the \(R\)-by-\(n\) binary row matrix, \(b\) its signing, and \(V_b(x)=|Dx+b|\). A failed XOR packet accounts for one false printed clause. Write \(Z=\sum_x\eta^{V_b(x)}\). On the measured shell all amplitudes are equal. The joint law is
\[
  \Pr_b(v,h)=\frac{\eta^v}{2^n Z}
        \left(\sum_{x: V_b(x)=v}(-1)^{h\cdot x}\right)^2 .
\]
The signed sum inside the square is also
\[
     2^{n-R}\!\sum_{a:D^\top a=h}(-1)^{a\cdot b} K_v(|a|),
     \qquad K_v(d)=[z^v]\,(1-z)^d(1+z)^{R-d}.
\]
Indeed the Fourier transform of the weight-\(v\) shell indicator on the full row cube is \(2^{-R}K_v(|a|)\) at \(a\). Substituting \(Dx+b\) and summing over \(x\) selects the stated class of row subsets. These two formulas permit independent exact evaluation of the complete measurement.

The public core will have even column degrees. Its loss \(w\) then has parity \(|b_{\rm core}|\bmod 2\) at every old word. There are \(L=r/16\) additional rows, each on a core host and two private old variables. In the warm diagonal law their failure bits are independent Bernoulli variables with \(p=\eta/(1+\eta)=7/15\), independent of the whole core. For any even \(t\le L\) monitor one specified Fourier bit from each of \(t\) distinct private pairs. Denote their bit string by \(g\).

To compute this marginal, trace out every other old qubit. Their Hadamards have no effect on this trace, so one can first condition in the computational basis on the core, the omitted rows' leaves and the partner of each monitored bit. With reported \(v\), the monitored bits are then a uniform superposition over a translate of an exact weight-\(\ell\) shell. The translation depends on the hosts, partners and signs and contributes only a Fourier phase. Here \(\ell=v-w-j\), where \(j\) is the loss in the omitted leaves. The conditional probability of an individual \(g\) is
\[
                   \frac{K_\ell(|g|)^2}{2^t\binom t\ell}.
\]
Equivalently start with the warm core loss \(w\), independent \(j\sim{\rm Bin}(L-t,p)\) and independent \(\ell\sim{\rm Bin}(t,p)\). Output \(v=w+j+\ell\) and draw \(g\) by the last formula. This recovers the entire marginal including its correlations with \(v\).

## Exact parity when half the leaf bits are one

Put \(t=2s>0\). For \(|g|=s\),
\[
            K_\ell(s)=[z^\ell]\,(1-z^2)^s.
\]
Every odd \(\ell\) has zero amplitude. The probability of observing this balanced outcome is independent of the core and the omitted leaves and equals
\[
 c_t=\frac{\binom{2s}s}{4^s}
        \sum_{i=0}^s\left[\binom si p^i(1-p)^{s-i}\right]^2 .                   \tag{1}
\]
This follows by summing the shell formula over the \(\binom{2s}s\) balanced words and over \(\ell=2i\). For every \(s\ge1\), the first factor is at least \(1/(2\sqrt s)\), by induction using its successive ratio \((2s+1)/(2s+2)\). A binomial \((s,p)\) puts at least \(3/4\) of its mass within \(\sqrt s\) of its mean by the variance bound \(s/4\). Cauchy–Schwarz on those at most \(2\sqrt s+1\) integers gives collision probability at least \(3/(16\sqrt s)\). Thus \(c_t\ge3/(16t)\). At the fixed \(p=7/15\), the usual factorial bounds give \(c_t=O(1/t)\), since both the fair central probability and the largest binomial \((s,p)\) point mass are \(O(s^{-1/2})\).

With \(t=L\) even, wait for a balanced leaf word and return \(v\bmod2\). This bit equals the core signing parity exactly. The public scopes identify each added row by its two degree-one old variables. Choose the smaller printed identifier from each pair and form their bit mask once. Each fresh record takes \(O(n)\) classical work to read and test. The mean wait is at most \(16L/3\), and \(\lceil(16L/3)\log(1/\delta)\rceil\) draws give a conclusive result with probability at least \(1-\delta\). The one-record total variation between an even and an odd signing is at least \(c_L\). The scalar parity on its own has bias only \(\pm15^{-L}\).

More generally let \(u=L-t\). Conditional on a balanced outcome the remaining \(u\) private failures still have their independent warm law. Hence
\[
  \mathbb E[(-1)^v\mid |g|=t/2]=(-1)^{|b_{\rm core}|}15^{-u}.                    \tag{2}
\]
With \(u=O(\log r)\) this gives an inverse-polynomial test, using \(O(c_t^{-1}15^{2u}\log(1/\delta))\) expected records for error at most \(\delta\).

There is a matching order-of-growth boundary when the retained observations are the scalar and these private-leaf outcomes. For \(|\theta|\le1/4096\), the characteristic functions of \(w\) for any two signings differ by \(e^{-\Omega(r)}\). This follows from the core's small-boundary weighted sum at \(z=\eta e^{i\theta}\), normalized at \(\eta\). Outside that arc the omitted binomial damps each characteristic function by \(\rho^u\) for an absolute \(\rho<1\), since \(|1-p+pe^{i\theta}|^2=1-4p(1-p)\sin^2(\theta/2)\). Fourier inversion bounds the total variation of \(w+j\) by \(O(r)(e^{-\Omega(r)}+\rho^u)\). The exact marginal construction above applies a common stochastic map to \(w+j\). Thus if \(u=\omega(\log r)\), polynomially many such records retain vanishing distinguishing advantage, also for adaptive choices of the monitored pairs subject to the same omission bound. For two signings of the same core parity the unpadded regular scalar theorem already gives exponentially close laws of \(w\) on the overlap-free cores below. It gives the same bound for these leaf-only records even at \(t=L\). Distinguishing a same-parity pair with the Fourier bits of the core still available is open. [Small-angle bound and regular same-parity comparison](warm-scalar-loss-samples-with-local-pins.md#the-regular-instance-without-private-leaves)

## A regular core inside the private-leaf construction

Take \(r\) a growing multiple of 96. In each of three colors independently partition the \(r\) labeled rows into bins of size 24. A row contains its one variable of each color. The earlier construction deletes pairs sharing two colors before taking a connected core. There are ensemble members for which this step deletes nothing. Here is a proof, allowing the even degrees to be used together with the previously proved warm indistinguishability bounds.

Count one bad event for each unordered pair of row labels and each of the three color pairs in which those labels occupy common bins. Its probability is \((23/(r-1))^2\), giving limiting mean \(\mu=3\cdot23^2/2\). For each fixed \(k\), the \(k\)th factorial moment of the bad-event count tends to \(\mu^k\). For ordered events on disjoint label pairs there are \((r)_{2k}3^k/2^k\) choices. In each color, exposing finitely many disjoint pairs gives probability \((23/r)^j(1+O_k(1/r))\) for its \(j\) required pair coincidences. Given previously exposed successful pairs, the first new slot lands in a previously touched bin with probability \(O_k(1/r)\). Otherwise exactly 23 of the remaining slots in its bin are available. Independence across colors gives the leading contribution.

For an overlapping tuple on \(d\) labels, form the graph of required bin identifications separately in each color. Its probability is \(O_k(r^{-a})\) with \(a\) the sum of the three graphic ranks, since each new label in a color's spanning forest must enter one specified bin. In a connected union on \(j\ge3\) labels, each edge of a spanning tree requires two colors, giving rank at least \(2(j-1)\ge j+1\) across colors. On two labels with distinct events all three colors are required, giving rank three. Disjoint ordinary pairs each contribute rank two. Thus every overlapping tuple has \(a\ge d+1\), and all such terms together are \(O_k(1/r)\). Taking consecutive finite Bonferroni bounds at each order, then letting the order grow, gives probability of zero bad events tending to \(e^{-\mu}>0\).

Connectivity holds with probability tending to one. A proper component side of \(24j\le r/2\) rows must be a union of complete bins in all colors. Its expected number is \(\binom{r/24}{j}^3/\binom r{24j}^2\le\binom{r/24}{j}^{-45}\), since the denominator's binomial factor is at least \(\binom{r/24}{j}^{24}\). Summing over \(j\) gives \(o(1)\). All of the required larger-set expansion and weighted small-boundary estimates hold with probability tending to one. They therefore occur together with zero overlaps and connectivity for all sufficiently large multiples of 96. The resulting regular component has exactly \(r/8\) vertices, all of even degree 24. Appending the prescribed \(L=r/16\) rows gives the original connected private-leaf family with \(L\) even. [Degree-24 estimates inherited by this subfamily](warm-scalar-loss-samples-with-local-pins.md#sparse-ternary-rows-that-remain-independent-after-two-pins)

Every consistent core signing has even weight. The image has size at most \(2^{r/8}\). The union of radius-\(\lfloor9r/32\rfloor\) balls about this image has size at most \(2^{(1/8+H_2(9/32))r}<2^{r-1}\) for large \(r\). Hence both parity classes contain far signings. Choose an odd one for the discriminator. Its minimum exceeds \(9r/32>(r+L)/4=m/16\), and the private variables allow all extra rows to be fulfilled given any core assignment. The prior cold reduction applies quantitatively. This construction is existential; the measurement test itself uses just the public private-leaf positions and the record.

## Translated witnesses and finite controls

For every translation \(a\) of the old word, replacing \(b\) by \(b+Da\) multiplies each shell sum by \((-1)^{h\cdot a}\). The complete law of \((v,h)\) is identical. Even unlimited records cannot resolve an unknown witness translation on a consistent coset. For a uniform core translation, the probability that any fixed proposed word solves the core is \(2^{-\operatorname{rank}D_{\rm core}}\le2^{-r/24}\), since the columns of one color have disjoint nonempty support. The private signs may stay fixed by compensating the host translation on one leaf of each pair. The same bounded-differences estimate as for the scalar source bounds the chance of a word with loss at most \(m/16\) by \(e^{-\Omega(r)}\), since the mean core loss is \(r/2\) and each translated bit changes at most 24 failures. A union bound covers polynomially many candidates chosen from any number of complete Fourier records. This gives the existing full physical moment obstruction for proposals retaining a candidate and allowing arbitrary later selection and completion. [Retained-word physical event](warm-scalar-loss-samples-with-local-pins.md#cold-precision-native-word-generation-and-the-third-pin)

Seven complete finite spectra agree exactly between literal old-word Hadamards and the row-subset formula, including all 2,484 positive joint entries. The checker also compares 464 traced outcome bins, 14 full translation identities, 538 central shell coefficients and 30 exact probabilities in (1). The earlier dense 120-row degree-24 fixture has core minima 0, 40 and 41. At its original seven private rows, monitoring six leaves gives the conditional biases \(+1/15,+1/15,-1/15\) on these three signings. The two far signs show the scope of the parity readout directly. [Exact finite controls](../experiments/check_fourier_leaf_measurement_for_warm_loss.py)

    python3 -B experiments/check_fourier_leaf_measurement_for_warm_loss.py
