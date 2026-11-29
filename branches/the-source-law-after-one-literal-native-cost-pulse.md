# The full source law after one literal native cost pulse

On the original sign-balanced SAT reduction, one cost pulse on either full microscopic five-row printer, followed by any product of \(X\) rotations and computational-basis measurement, returns **independent fair source bits**. This holds at every cost angle, even when the angles are chosen from the whole input. The initialization is uniform \(|+\rangle\) on the measured source and on the private path and helper qubits. The common anchor can start in any independent state. Giving the final selector every pivot bit for free, both global exterior orientations and \(N/30000\) additional informed edits among the \(N\) exterior bits still leaves exponentially small strict passage. This concerns the genuine perfectly satisfiable outputs of the degree-\(3{,}571{,}320\) construction. [Literal five-row weights](sat-loss-at-five-row-private-junctions.md) · [Sign quotas on the actual SAT image](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

## Tracing the actual printed private bits

Write the cost as \(\exp(i\theta V)\), where \(V\) counts failed **microscopic** clauses. Fix the private computational-basis bits during the pulse. Each native clause contains at most one source bit. Its diagonal action on the source is a product of unary phases, with a common scalar. Taking the partial trace gives a classical mixture over the initial private diagonal, also for a source entangled with an untouched reference. This uses product initialization between the source and the private registers. Private operations after the pulse disappear from the source marginal when their outcomes are discarded.

For a signed source occurrence with literal truth \(a\), consecutive path bits \(u,v\) and private right and helper bits \(r,z\), the source-dependent cost is exactly
\[
                   (1-a)\big[(u\oplus v)+{\bf1}_{r=z=0}\big].
\]
The remaining guard, the closing rows and optional triangles contribute a private-only phase. Conditional on any anchor value, the three successive differences of three independent fair path bits are independent fair bits. This holds independently in every original clause. Each fresh private pair contributes an independent Bernoulli \(1/4\). Thus the random source unaries are independent over **all occurrences**, including those that share a source name or the same common anchor. Averaging either anchor sector gives the same channel. Polarity gauges of the native names preserve the statement by conjugation with the corresponding bit flips.

Let \(z_\theta=e^{i\theta}\) and \(K=(1+z_\theta)(3+z_\theta)/8\). The exact channel is a tensor product over distinct source sites. At a site with \(d_+\) positive and \(d_-\) negative incidences it preserves diagonal entries and multiplies the \(01\) entry by \(K^{d_+}\overline K^{d_-}\). The \(10\) multiplier is its conjugate. This entrywise formula holds on arbitrary input density matrices with an independent private initialization, and hence with any reference as above. It also permits a separate angle per occurrence when both directions of its original-literal guard have the same angle and its helper angle equals that angle. A different common angle for the guard and for the helper replaces \(K\) by the product of the corresponding two characteristic functions.

From a uniform source input and a mixer \(\exp(-i\beta_v X_v)\), the probability of one at site \(v\) is
\[
             \tfrac12[1+\sin(2\beta_v)\operatorname{Im}
                              (K^{d_+}\overline K^{d_-})].
\]
At equal signed degree the density matrix is diagonal in the \(X\) basis, giving probability \(1/2\) for every mixer angle. More generally an arbitrary product of single-site measurements and mixers can be simulated from the product source density matrix when its angles are supplied to the required accuracy. [Source probabilities and addressed sampler](../experiments/source_bits_after_a_literal_native_cost_pulse.py)

## The original verifier after optimizing all pivots

In the signed 15+15 SAT preparation, each star uses sixty distinct exterior sites. After freely choosing its pivot, the loss at fair exterior bits has the distribution of the smaller of two independent \({\rm Bin}(15,1/4)\) variables. Its mean is
\[
              \mu=405989817103029675/144115188075855872
                 =2.8171202669446\ldots .
\]
There are \(P\) pivots, \(S=30P\) source clauses and \(N=60P/D\) exterior names of degree \(D=3{,}571{,}320\). The target cutoff per pivot is \(45/16\). Changing one exterior bit affects at most \(D\) clauses even after reoptimizing the pivots, by using the old optimum as a comparison in each direction. For any \(e\le N/30000\) informed exterior edits the margin satisfies \(\mu-45/16-De/P>1/400\). Bounded differences for the initial fair exterior gives probability at most \(\exp[-2(P/400)^2/(ND^2)]\) of reaching the required loss at one orientation. The same bound holds after complementing the initial exterior. Across \(T\) candidate words, the probability of a strict pass after optimal pivot and private completion is therefore at most
\[
                 2T\exp[-P/(4{,}800{,}000D)].
\]
Even correlated attempts obey the union bound when each has the stated marginal or conditional guarantee. The optimized pivot values and the choice of exterior edits can depend on all reported bits. This applies the existing star mean to an exact source readout of the physical unitary. [Sharp balanced-star loss](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)

On a perfect instance at native weight \(2^{-256 V}\) the unnormalized partition is at least one. The larger print uses at most \(16S+1\) total bits. Its true mass on microscopic loss \(\ge3S/32\) is at most \(2^{1-8S}\). The source loss is a lower bound on every microscopic completion. Cauchy–Schwarz on the event of a passing source word gives full reverse moment at least
\[
            \frac{(1-2^{1-8S})^2}{2T}\exp[P/(4{,}800{,}000D)]
\]
for any completion preserving the selected and edited source. Larger coherent depth on the arbitrary SAT-dependent input remains open.

## What individually weighted rows can change

For arbitrary real weights on the individual microscopic rows there is still a direct classical sampler of the source marginal. Sample the independent private computational-basis bits. For each source name, accumulate the signed angle contributions from rows whose other two private literals are false. Their sum is the difference \(h_v=E(x_v=0)-E(x_v=1)\). Conditional on the private word, draw the source bits independently with probabilities \((1+\sin(2\beta_v)\sin h_v)/2\). One pass over the row list suffices. This formula specifies the exact ideal law. The implementation evaluates the trigonometric probabilities numerically. With gate angles supplied by polynomial-bit rational approximations, per-site probability error \(O(\epsilon/N_{\rm src})\) gives total variation \(O(\epsilon)\) by coupling. The unconditional source product formula above uses the direction symmetry of the guards.

For an explicit boundary case take two consecutive rising guards of one positive source triple. Give only those two microscopic clauses angle \(\pi/2\), and take \(\beta=\pi/4\) at their source sites. The two oriented transitions of a fair path each occur with probability \(1/4\) and cannot occur together. Conditional on a transition, its source bit is one with certainty, and otherwise it is fair. Both single-site probabilities are \(5/8\), while the joint \(11\) probability is \(3/8\), giving covariance \(-1/64\). Both printers realize these exact values.

The independent checker scored 294,912 literal configurations and computed the complete integer Laurent polynomials of all 512 single-clause coherence entries across the two root values, sign orders and printers. Another 256 products tested opposite signed occurrences sharing the same source sites and physical anchor. The asymmetric fixture tested 18,432 actual private branches. [Complete energy difference and source-law tests](../experiments/check_source_law_after_one_literal_cost_pulse.py)
