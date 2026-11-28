# Switch crossings under the full physical affine evidence law

On the connected degree-eight quartet family, even exact one-site heat baths of the **physical decoded marginal** on \(x,y\), with all private spins, parents and helpers integrated, miss the old verifier through polynomial time with probability \(1-\exp[-\Omega(n)]\). The estimate holds at every original strength and private-edge order. More generally a stationary update can change arbitrary old or hidden coordinates while it stays in a switch sector. If each crossing from switch zero to one changes at most \(7n/40\) of the \(n\) clause heads, exponential suppression still holds. The starting law has uniform old bits and switch zero. A microscopic implementation may be supplied the exact physical conditional of all other coordinates at its initial decoded values. [Quartet and exact homogeneous exponent](heat-bathing-the-decoded-word-after-summing-guard-helpers.md) · [Original microscopic comparison](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Let \(M\) be the unnormalized physical law restricted to the affine observations, and \(M_y(x)\) its atom summed over every coordinate other than the decoded old bits \(x\) and switch \(y\). In common units there are positive constants \(c_b\) for the two homogeneous charts such that
\[
    c_0+c_1\le M_0(x)\le F(c_0+c_1),\qquad
    M_1(x)\le F\sum_b c_b\,\epsilon_b^{-n/8}\theta_b^{d(x)}.             \tag{1}
\]
Here \(d(x)\) is the number of false heads, \(\epsilon_b=r_b^4\le2^{-356}\), \(a_b=(1+\epsilon_b)/2\) and \(\theta_b=a_b^2\epsilon_b\). Indeed the switch-zero atom is constant in \(x\) within each chart, and the switched-to-unswitched ratio at \(x\) is exactly the corresponding factor in (1). The original pointwise physical lower and upper bounds can be summed over all compatible helper words. Set \(c=c_0+c_1\). There are \(2^{2n}\) old words, counting the \(n\) shared bits.

Keep the original numerical estimate before rounding it to bits per path edge. With \(k=7(2m+m/32)=455n/8\) path edges, the published \(N\le144k\), minority penalty \(\lambda\le2^{-96}\) and spacer bound \(D_0\theta_{\rm sp}<.01/1024\) give
\[
           \log F\le144k(2^{-96}+.01/1024)<(2/25)n.
\]
The coefficient before the final inequality is \(0.0799804687501\) or smaller. This is below both \(D(1/4\Vert1/2)\) and \(D(3/10\Vert1/2)\), respectively \(0.130812\ldots\) and \(0.082282\ldots\) in natural units.

## Domination of the law before its first exit

At initialization the probability of a particular full switch-zero atom \(\omega\) over \(x\) is
\[
              2^{-2n}\frac{M(\omega)}{M_0(x)}
                         \le \frac{M(\omega)}{2^{2n}c}.
\]
For the decoded-only chain the same domination follows immediately from (1). Propagating a measure bounded by this envelope through a kernel preserving \(M\) preserves the bound, by positivity and invariance. Removing trajectories which have already entered a rare set can only lower the measure. Consequently the same envelope controls all surviving and first-entrance masses at every scheduled step. No second factor \(F\) is incurred in passing from the uniform initializer to a probability at a later time. The calculation covers any exogenous schedule of \(M\)-invariant kernels, including nonreversible kernels and mixtures of predetermined schedules.

First suppose a crossing keeps all heads fixed. While the switch remains zero, the envelope bounds the chance per time of first seeing \(d<n/4\) by \(F p_n\), with \(p_n=\Pr[\operatorname{Bin}(n,1/2)<n/4]\). A crossing before that event ends at \(y=1,\ d\ge n/4\). By (1) the envelope mass of **all** such destinations is at most \(F(2^{-356})^{n/8}\). Thus the chance of ever passing by \(T\) is at most
\[
                       (T+1)F[p_n+2^{-356n/8}].                           \tag{2}
\]
For polynomial \(T\) its exponential rate of decay is at least \(D(1/4\Vert1/2)-0.0799804687501>0.0508\) per head. Taking \(T\) exponential just below this rate also lower-bounds the exponential rate of the mean first-passage time. The exact homogeneous reference rate was obtained separately.

For the simultaneous-edit statement, remove a trajectory on first reaching \(d<3n/10\) at switch zero or first crossing to switch one. The first type of event has probability per time at most \(F\exp[-n D(3/10\Vert1/2)]\). A crossing from \(d\ge3n/10\) changing at most \(7n/40\) heads reaches \(d'\ge n/8\). Hence \(\epsilon_b^{-n/8}\theta_b^{d'}\le a_b^{n/4}\le(0.51)^{n/4}\) in either chart. Its first-entrance probability per time is at most \(F(0.51)^{n/4}\). Both decay exponentially, and a verified pass requires one of the two exits. A union bound handles polynomial time and polynomially many attempts. Shared old bits and hidden microscopic coordinates have no edit cap in this comparison.

The true physical conditional passes with probability at least \(1-2^{-6m}\) on this YES family. Selecting an old word from the stipulated capped trajectories and then supplying any completion consequently costs exponential relative second moment on the physical law. Constructing fresh old words or making larger switch-crossing updates requires another analysis. The finite control verifies the inherited numerical constant and exact subinvariance and first-entrance bounds on nonreversible finite kernels with hidden variables. [Flow checker](../experiments/switch_flow_on_the_physical_affine_path.py)

    python3 -B experiments/switch_flow_on_the_physical_affine_path.py
