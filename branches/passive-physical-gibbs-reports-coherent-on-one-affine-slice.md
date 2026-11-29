# Passive Gibbs reports coherent within one affine slice

On a uniquely isolated old input of \(n\) bits, a numerical Gibbs category on either complete side-thirteen printer encodes a parity of the unique word. Suppose each supplied record keeps \(k\) mask bits coherent in one fixed public subspace and reveals a fresh uniform classical address of its coset. If the \(m=2^k\) numerical categories flip independently with probability \(1/4\) before the state is delivered, \(m\ge4(n+4)\) suffices for recovery and verification with \(O(n+1)\) records and polynomial quantum work at bounded error. If each four-address slice has **exactly one uniformly located flip**, two coherent mask bits suffice for the same conclusion for every \(n\ge2\). If the entire slice shares one flip of probability \(1/4\), the quotient experiment is exactly simulable from a measured classical parity example at error \(1/4\). Each model has the same numerical accuracy at every mask. The difference is visible in the density operator.

## The supplied record

Fix public coordinates splitting masks as \((s,z)\in\mathbb F_2^h\times\mathbb F_2^k\), \(h=n-k\). A public invertible change of coordinates permits any fixed subspace. Write the old word in the dual coordinates as \((u,v)\). Each record samples \(s\) uniformly and a fresh binary table \(e=(e_z)\) with permutation-invariant law, independent of the word, coset and other records. Its count \(W=\sum_z e_z\) can have any advertised law. Conditional on \(s,e\), the receiver has the pure state
\[
    m^{-1/2}\sum_z |z\rangle\,|s\cdot u+z\cdot v+e_z\rangle .
\]
Here and below the label arithmetic is binary. The full input density is the direct sum over \(s\), with weight \(2^{-h}\), of the average of these projectors over \(e\). This also describes preparing the full superposition over cosets, copying the quotient address and tracing that copy while preserving one readable address. The flip table is drawn before the superposition of numerical labels is emitted. Its random seed is unavailable. All other retained work registers are independent of \(z\) conditional on the public data, or have been uncomputed.

The two label values may be delivered as the exact public rational representatives of categories \(b\) and \(b+r\bmod3\) of the physical mean, with the registered tolerance \(2^{-26}\) at activity \(2^{-256}\). Each record reveals its common nonzero multiplier \(r\), trit offset \(b\), and affine constant bit. A reversible permutation of the two known number strings, followed by the known bit correction, implements the displayed representation. Tracing a copy of each individual mask instead gives the measured channel. Access to a numerical table, to a preparation unitary and its inverse, or to the original input for checking a final word provides different resources. [Physical category construction](when-only-endpoint-names-vary-in-the-complete-physical-gibbs-reduction.md) · [Measured passive records](learning-parity-from-passive-reports-of-physical-gibbs-means.md)

## Exact noise and yield after removing the slice parity

Let \(p=\mathbb EW/m<1/2\), \(c=1-2p\), and \(a=\mathbb E(1-2W/m)^2\). Thus \(c^2\le a\le1\). Suppose first that the receiver has \(v\), and removes \(z\cdot v\) from the label. Put \(B=s\cdot u\). A record then gives a measured example of \(B\) with retained error
\[
             \eta=\frac{1-c/\sqrt a}{2}
\]
and yield \(a\) for either value of \(B\). Among all one-record measurements with equal orientation priors, this is the smallest possible posterior error of a reported orientation. The displayed yield is the largest that can attain this error on both reported values. Conversely **one classical example at error \(\eta\) generates the entire quantum record** for a given \(v\), even for subsequent collective measurement on iid copies.

To see this, write \(|\hat d\rangle\) for the Walsh basis of the mask register and \(|+\rangle,|-\rangle\) for the corresponding binary label basis. The only signal block of the density, on \(|\hat0,+\rangle,|\hat0,-\rangle\), and its orthogonal remainder are
\[
 D_B=\frac12\begin{pmatrix}1&(-1)^B c\\(-1)^B c&a\end{pmatrix},
 \qquad
 T=\frac{1-a}{2(m-1)}\sum_{d\ne0}|\hat d,-\rangle\langle\hat d,-|.
\]
Take \(T=0\) for \(m=1\). Indeed the label-plus amplitude is constant. The signed label-minus amplitudes have common first moment \(c\), unit diagonal second moments and one common off-diagonal second moment. The Walsh basis diagonalizes that matrix. Its uniform entry is the squared signed slice mean averaged over tables, and its remaining diagonal entries follow by the trace.

Keep only uniform mask frequency. In the label Walsh basis apply a successful filter \(\operatorname{diag}(\sqrt a,1)\) and measure the label in the computational basis. The two report probabilities, in correct then incorrect order, are \((a+c\sqrt a)/2\) and \((a-c\sqrt a)/2\). Both are independent of \(s\). For the reverse simulation use a measured bit \(L=B\oplus\operatorname{Bernoulli}(\eta)\). Given \(L\), return \(T\) together with the unnormalized pure signal block having vector \((1,(-1)^L\sqrt a)/\sqrt2\). These two orthogonal parts have total trace one. Averaging gives \(D_B\oplus T\) exactly. The simulation samples a uniform nonzero Fourier mode on the remainder, then reinstates \(z\cdot v\) and the public numerical coding. With fixed or efficiently computable parameters this takes polynomial quantum work to any inverse-exponential trace tolerance. Thus the reduction from classical examples supplies the whole input to a quantum learner. For a hardness-direction reduction on unknown full words one may set \(v=0\).

For completeness, the entire one-record confidence tradeoff is explicit. Let \(y\) be the probability of a conclusive report for equal priors, and let \(d\) be the joint probability of a correct report minus that of an incorrect report. The optimal \(d\) is
\[
 d(y)=
 \begin{cases}
 cy/\sqrt a,&0\le y\le a,\\
 c\sqrt{2y-a},&a\le y\le(1+a)/2,\\
 c,&(1+a)/2\le y\le1 .
 \end{cases}
\]
Average a two-report POVM with its label-flipped version and interchange its report names in that version. This preserves \(y,d\). Its sum of conclusive effects on the signal is diagonal, say \((x,z)\) with \(0\le x,z\le1\). Positivity bounds the real off-diagonal of their difference by \(\sqrt{xz}\). The signal contributes at most \(c\sqrt{xz}\) to \(d\) at yield \((x+az)/2\). Cross terms to the remainder have zero expectation. The remainder adds yield with zero bias. At small \(y\) the product is largest for \(x=az=y\). Above \(a\), first take \(z=1,\ x=2y-a\), then take both equal to one and fill excess yield from the remainder. In each range the two rank-one effects on the signal attain the bound. Individual maximum confidence also follows from the classical simulation with equal priors. This specializes established maximum-confidence state discrimination to the two printed numerical orientations. [Herzog, Phys. Rev. A 79 (2009), arXiv v2](https://arxiv.org/abs/0812.3174v2)

## Recovering a verified old word

Obtain a candidate \(v\) from one separate record by measuring both registers in the Walsh basis. On a fixed table the label-minus and correct mask-frequency event has probability \((1-2W/m)^2/2\). Averaging gives \(a/2\) for every coset and every old word. On fresh records remove the candidate slope, run the filter and collect \(h+4\) conclusive quotient equations. With the correct candidate their directions are iid uniform and their errors iid \(\operatorname{Bernoulli}(\eta)\), independent of the directions. Failure of full rank has probability at most \(1/16\), by a union bound over nonzero orthogonal words. Conditional on full rank and zero errors, Gaussian elimination and the public change of coordinates recover the named word. Verify its literal original clauses. A wrong slope or noisy system can only cause a failed attempt or yield an independently verified solution.

At \(p=1/4\) all yields satisfy \(a\ge1/4\). A cap of \(16(h+4)\) records for the equations has probability at least \(3/4\) of sufficing, by Markov's inequality for the waiting time. When \(h=0\) the slope itself is the entire word. The following cases follow from the same receiver.

- Independent flips give \(a=c^2+(1-c^2)/m\). The retained error is at most \((1-c^2)/(4mc^2)=3/(4m)\) at the registered test error \(p=1/4\). With \(m\ge4(n+4)\), the chance of any error in the retained rows is at most \(3/16\). A constant number of attempts gives bounded-error recovery. More generally \(m=\Omega(n/\log(n+2))\) gives inverse-polynomial all-correct probability, since \((1-\eta)^{h+4}\ge\exp[-2\eta(h+4)]\). Polynomially many bounded attempts suffice.
- A fixed count has \(a=c^2\), hence \(\eta=0\). With \(m=4\) and one uniformly located error the receiver obtains an exact equation with probability \(1/4\) at the correct slope. The signed mean is fixed even when successive records have different incorrect addresses.
- A common flip has \(a=1\), hence \(\eta=p\). The record is generated from one measured quotient parity with this noise, once the slice slope is supplied. For \(k=n\) there is no quotient left to learn. Dephasing the *whole mask* instead recovers the original measured \(n\)-dimensional channel for every flip law above.

These are exact density-operator statements. A finite gate receiver can approximate the public filter and numerical relabeling to total error \(o(1)\) over its polynomial number of records. For an attenuation \(f\) the exact conclusive error exceeds the optimum by \(c(f-\sqrt a)^2/[2\sqrt a(f^2+a)]\). A dyadic approximation needs only polynomially many precision bits. The actual bounded receiver caps its attempts and tests its outputs on every input. Correct preparation on every isolated image with sufficient trace accuracy and inverse-polynomial isolation probability would place SAT in BQP and yield \(P=NP\) under the external premise \(P=BQP\). The record-preparation hypothesis on arbitrary inputs remains open.

Full-mask quantum examples for parity with output depolarization and coherent noisy linear equations over finite fields have published efficient algorithms. Here the quotient was measured before delivery and the slice noise is a random truth table. The exact simulation and the fixed-count case identify the additional information carried by this particular partially coherent input. [Cross, Smith and Smolin, Phys. Rev. A 92 (2015), arXiv v1](https://arxiv.org/abs/1407.5088v1) · [Grilo, Kerenidis and Zijlstra, Phys. Rev. A 99 (2019), arXiv v2](https://arxiv.org/abs/1702.08255v2)

## Literal controls

Measuring the numerical register still allows the independent-flip recovery guarantee if one coherent coordinate carries the known affine bit. A separate Gram-matrix calculation prices work registers that retain address information. [Measured numerical output and residual mask coherence](reading-a-measured-gibbs-number-with-a-coherent-mask.md)

The checker sums complete pure-state outer products before applying the exchangeable average. It reproduced 120 density tables with 6,160 exact entries and 360 failed positivity tests for attempted simulations from a noisier bit. It checked 3,888 feasible measurement bounds, 432 attaining effects and 8,896 literal flip-table measurements at four dyadic precisions.

Eight distinct uniquely satisfying three-bit clause systems provided the old words. The two complete indexed printers have 2,578,216,704 and 3,392,390,400 rows. Reading their changing endpoint names identifies the nested-predicate choices and certified numerical levels. On these fixtures 3,072 numerical labels and 1,536 fixed-count filtered profiles matched the native categories. The receiver verified all sixteen old words using 1,150 simulated records across both printers. A separate 25-bit test with seven coherent mask bits verified eight words with independently flipped labels. The physical checks address actual indexed rows and use the established intervals for the true means. [Receiver and literal-record simulator](../experiments/coherent_slices_of_passive_physical_gibbs_reports.py) · [Independent density and physical-word tests](../experiments/check_coherent_slices_of_passive_physical_gibbs_reports.py)

~~~sh
python3.13 -B experiments/check_coherent_slices_of_passive_physical_gibbs_reports.py
~~~

