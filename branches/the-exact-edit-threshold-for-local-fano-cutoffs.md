# The exact edit threshold for local score cutoffs on the physical Fano cycle

Let \(P_m\) be either registered cold law on the connected \(m\)-block stitched Fano source, with 1,024 repetitions and \(t=2^{-256}\). Each seven-bit candidate block uses an informed variable order and a normalized decreasing function of the unstitched ordered binary score. A sampler can use the entire instance, prior draws and private randomness, expose blocks adaptively, select one of \(R\) whole candidate words, edit at most \(B\) source bits, and complete the other physical bits. Measure its full law \(Q\) by \(C(P_m,Q)=\sum_z P_m(z)^2/Q(z)\). [Source, printers and admissible proposals](full-physical-cost-of-local-binary-score-cutoffs.md)

Write \(D=\{29,39,58,78,83,105,116\}\) for the seven preferred words in the little-endian seven-bit representation. Set
\[
 \mu=21/16,\qquad f(x)=\min\{\operatorname{dist}(x,D),\,|x|-2/3\},
 \qquad b_*=\mu-\mathbb E_{\rm stat} f(Y).
\]
The expectation uses the infinite-volume stationary marginal of the **unrestricted positive physical transfer** of the chosen printer.

* Every fixed edit rate below \(b_*\) gives exponential full second moment with polynomial whole-word retries.
* At \(B=\lfloor b_*m\rfloor\) a single expected-polynomial-time candidate gives \(C(P_m,Q)=O(1)\).
* At every fixed rate above \(b_*\) the same construction gives \(C(P_m,Q)\le 1+e^{-\Omega(m)}\).

These are edits per seven source bits. The base-two logarithm of \(b_*-21/16\) lies between \(-7960966/256\) and \(-7960965/256\) for the bare printer, and between \(-8903320/256\) and \(-8903319/256\) for the decorated printer. The independently certified lower bound uses the 1-Lipschitz function \(f\), whose candidate mean is at least \(\mu\) under every cutoff. Tilting its two-state transfer gives the exponential converse for every fixed rate below \(b_*\), with a factor \(1/R\). This note constructs the matching sampler, including at equality. [Signed-distance converse and certified stationary values](the-signed-distance-budget-on-the-stitched-fano-source.md) · [Adaptive distance controls](optimal-adaptive-distance-tails-for-the-fano-cutoffs.md)

## Reverse exposure and the four thermal weights

Let \(a(x)\) be the source bit at site 3. The last clause has literals \((-7,-1,-3)\), with its third port moved into the next block. Let \(A(x,b)\) be the owned product of thermal weights with the next port \(b\), and \(M_{ab}=\sum_{a(x)=a}A(x,b)\). The raw law has partition \(\operatorname{tr}(M^m)\). Draw the anchor port \(a_0\) with weights \((M^m)_{a_0 a_0}\). Process blocks from \(m-1\) down to 0. At block \(i\) the next port \(b\) is known. Its target weights are \((M^i)_{a_0,a(x)}A(x,b)\). This follows by summing the unexposed initial segment. Reserve the last four draws in this reverse order for uniform seven-bit candidates and exact target conditionals. They require at most 28 edits.

For \(i\ge4\) put \(\rho=(M^i)_{a_0,1}/(M^i)_{a_0,0}\). Divide the local weights by \((M^i)_{a_0,0}A(58,0)\) and denote the result by \(w_x\). Write \(A_1=\{29,39,78,116\}\), \(B_0=\{58,83,105\}\), \(c=58\), and \(L=\{83,105\}\). With \(h_j\) the thermal weight for \(j\) true literals, the preferred weights per word are

| Next bit | \(c\) | Each of \(L\) | Each of \(A_1\) |
|---|---:|---:|---:|
| 0 | \(1\) | \(1\) | \(\rho h_2/h_1\) |
| 1 | \(h_2/h_3\) | \(h_0/h_1\) | \(\rho\) |

Directly, every preferred word has the same unstitched row product. The stabilizer of site 3 and its line \(\{7,1,3\}\) permutes the original signed rows before stitching and preserves the replacement factor. Its orbits on \(D\) are the three columns above. In either row of the table,
\[
 0<w_0<2^{-100}\min_{y\in D}w_y,\qquad
 0<w_x<2^{-100}w_0 \quad (x\notin D\cup\{0\}).
\]
The certified bounds for \(\rho\) are \([.258,.262]\) bare and \([.237,.243]\) decorated. Every positive row vector multiplied by \(M^4\) has a coordinate ratio between its two row ratios. The checker encloses those two ratios by directed arithmetic, also enclosing every intermediate repetition between one copy and the preferred-only matrix after division by the common preferred weight per repetition. Every unstitched nonpreferred word has strictly smaller mass at one repetition. The inequalities on \(w_0,w_x\) use the registered entries themselves in both seam columns. The conditional mass outside \(D\) is at most \(\xi=2^{-20000}\) in every exterior by the earlier comparison. [Literal weights and independent transfer enclosures](../experiments/check_reverse_cutoff_transport_on_fano_blocks.py) · [Uniform exterior estimate](full-physical-cost-of-local-binary-score-cutoffs.md)

## Five nearest-word policies and their conjugates

Use the local cutoffs \(j\le4\) of orders \(u=(7,1,5,2,6,3,4)\) and \(v=(3,7,4,2,5,1,6)\), where \(j\) counts the retained pairs missing an endpoint. Each cutoff is uniform on 32 words and has distance counts \((4,15,12,1)\) at distances \(0,1,2,3\) from \(D\). Choose a nearest label within the indicated groups, then symmetrize the joint \((X,Y)\) by a uniform Fano automorphism preserving both groups. This chooses the conjugated order before drawing the candidate. Within each group the labels are transitive. The following are counts by distance of words which force the first group, and words which allow either group.

| Order | First group | Second group | Forced first | Both |
|---|---|---|---|---|
| \(u\) | \(B_0\) | \(A_1\) | \(1,3,1,0\) | \(0,0,10,1\) |
| \(v\) | \(B_0\) | \(A_1\) | \(3,9,1,0\) | \(0,0,11,1\) |
| \(u\) | \(\{c\}\) | \(A_1\) | \(1,3,1,0\) | \(0,0,6,1\) |

In the first row give the distance-three tie to \(B_0\) with probability \(25/27\). In the second row give the distance-two ties to \(B_0\) with probability \(97/121\). Give the other ties to \(A_1\). The two resulting first-group masses are \(5/27,15/22\). Each has conditional mean distance \(\mu\) at **every** returned label. The third row with the first row's tie rule also has first-group mass \(5/27\) and conditional mean \(\mu\) at each label. Conjugating gives the same policy for any singleton of \(B_0\).

Two further policies on the third row assign none or all of the distance-two ties to \(c\) and send the distance-three tie to \(A_1\). Their singleton probabilities are \(5/32,11/32\). In their mixture at probability \(p\) the joint distance masses times 32 on the singleton are \((1,3,32p-4,0)\). Subtract from \((4,15,12,1)\) for the other group. Finally, symmetrizing any nearest choice on the full set \(D\) under all 168 automorphisms gives uniform labels with conditional distance law \((4,15,12,1)/32\).

All these policies have \(\mathbb E f(X)=\mu\) and satisfy \(d_H(X,Y)=f(X)-f(Y)\) pointwise. Indeed \(f\le\operatorname{dist}(\cdot,D)\), the mean distance is \(\mu\), and the signed-distance certificate bounds the mean of \(f\) below by \(\mu\) for each sublevel. [Finite policy tables](../experiments/reverse_cutoff_transport_on_fano_blocks.py)

## Supplying every physical atom

Use the uniform arrival suggested by the signed-distance construction. Draw \(X\) uniformly on the full cube, let \(Z=\{x:|x|\le\operatorname{dist}(x,D)\}\), and assign \(Y=0\) on \(Z\). Else choose a nearest label in \(D\), symmetrizing under the full Fano group. Write \(R(y\mid x)\) for this decoder. Exactly 36 inputs go to zero, so its marginal masses are \(u_0=9/32\) and \(u_y=23/224\) for each \(y\in D\). The integer distance test gives \(d_H(x,y)=f(x)-f(y)\) on every used pair. Its uniform candidate has mean \(f\) equal to \(\mu\). [Uniform-cube certificate](the-signed-distance-budget-on-the-stitched-fano-source.md)

Let \(I=\{0,\ldots,127\}\setminus(D\cup\{0\})\). In the unnormalized conditional weights put
\[
 t_y=\sum_{x\in I} w_x R(y\mid x),\qquad V=(w_0+t_0)/u_0 .
\]
Give the uniform candidate component weight \(V\). On each \(x\in I\), redirect mass \(w_x\) to label \(x\) and apply the old decoder to the remaining \(V/128-w_x\). This is positive by the thermal bounds. The zero label receives exactly \(w_0\). Every imperfect label receives exactly \(w_x\) with zero edit cost. The remaining demand on \(D\) is \(s_y=w_y-Vu_y+t_y\). It has the same three orbit classes because both the input weights and the symmetrized decoder preserve the seam stabilizer.

For \(b=0\), put \(d=\min_{j\in B_0}s_j\). For each such \(j\) give the balanced singleton-plus-\(A_1\) policy weight \((27/5)(s_j-d)\). Each remaining \(B_0\) label now needs \(d\), and all four \(A_1\) labels have a common residual. Interpolate the two balanced \(B_0,A_1\) policies to meet the remaining group masses. For \(b=1\), give the uniform seven-label policy weight \(7s_{83}=7s_{105}\). What remains is a demand on \(c\) and uniform \(A_1\). Interpolate the two singleton cutoffs at its prescribed singleton fraction.

Here all coefficients are nonnegative. With \(V=t_y=0\), the \(b=0\) group fraction is \(3/(3+4\rho h_2/h_1)\), between \(.50\) and \(.56\). With \(b=1\) the residual singleton fraction is
\[
 \frac{h_2/h_3-h_0/h_1}{h_2/h_3-h_0/h_1+4(\rho-h_0/h_1)}\in(.27,.32).
\]
The closed ratio intervals above put both fractions strictly inside the interpolation ranges. Each \(s_y\) differs from \(w_y\) by at most \(5w_0\), with \(w_0<2^{-100}\min_D w_y\). Even a perturbation \(10^5 w_0\) leaves these margins intact. Specifically each minimum changes by at most the largest coordinate change, the singleton weights have slope \(27/5\), and the two interpolation denominators exceed \(3/16\) or equal \(3/16\). These bounds also give a change below \(2^{-60}\) in the conditional preferred distance probabilities, including normalization at the two rare \(b=1\) labels. The initial unperturbed margins can be checked at the endpoints of the ratio intervals. Thus for each \(y\in D\), the resulting conditional distance has mean in \([6/5,97/64]\), variance at least \(39/100\), and mass at zero at least \(1/64\). To check the variance before perturbation, use the two balanced endpoint tables and the singleton tables at \(p=.27,.32\). Conditioning a mixture on a returned label mixes its conditional laws. Their variances are at least \(2/5\). The zero label has probability at least \(1/36\) of distance zero, from the input \(x=0\). Outside the four boundary blocks every distance is at most three.

Given the reverse history, normalize these component weights, choose a component, draw its legitimate cutoff and decode its target label. The displayed marginals are the exact next physical conditional. Every used policy, including the modified uniform decoder, has \(\mathbb E f(X)=\mu\) and pointwise edit cost \(f(X)-f(Y)\). The mean cost conditional on the current seam \(b\) is therefore
\[
 h_i(b)=\mu-\mathbb E[f(Y_i)\mid a_0,b].
\]
The construction may equivalently draw the complete desired \(Y\) first and then independently draw the candidate at each site from this joint law conditional on its label, anchor and next seam. This is the implementation. It returns \(Y\) when the source distance meets the hard cap and the candidate otherwise. Exact private completion at the returned source gives the same reverse moment on the full law. [Sampler](../experiments/reverse_cutoff_transport_on_fano_blocks.py)

## Pricing the hard cap at its stationary mean

Write \(F_Y\) for the conditional probability of delivering \(Y\) by the cap test. Atomwise \(Q_{\rm raw}(y)\ge P_{\rm raw}(y)F_y\), so \(C(P_m,Q)\le\mathbb E(1/F_Y)\). Let \(H\) be the sum over \(i\ge4\) of the means \(H_i(Y_i)\) of the independent distances conditional on the desired word. Put \(K_i(b,a)=(M^i)_{a_0,a}M_{ab}/(M^{i+1})_{a_0,b}\). Its limit \(K\) is the reverse transition formed using the left Perron vector, and \(h_i\) has limit \(h\). The errors in both are summable uniformly in the two anchors. Indeed the positive two-by-two matrix has a simple leading eigenvalue of strictly largest modulus, and all limiting denominators are positive. The stationary average of \(h\) is \(b_*\). Equivalently, for positive left and right vectors \(l,r\), the local atom at \(y,b\) has probability \(l_{a(y)}A(y,b)r_b/(\lambda lr)\).

Solve \(g-Kg=h-b_*\) on the two seam states. Its oscillation is \(|h(1)-h(0)|/(K(0,1)+K(1,0))\le24\xi\), since \(|h-\mu|\le4\xi\) and \(K(0,1)\ge1/3\). The checker verifies \(\rho M_{10}/M_{00}\ge1/2\) also at the limiting ratio. The centered successive values of \(H_i(Y_i)+g(a(Y_i))\) are martingale differences under reverse exposure. Their sum differs from \(H-mb_*\) by a bounded constant, by telescoping \(g\) and summing the finite-prefix errors.

For a difference \(U\) and \(0\le s\le8\), \(\mathbb E(e^{sU}\mid\text{history})\le e^{s^2/64}\). On the preferred labels the uncentered range is smaller than \(8/25\), giving the bounded-variable factor \(\exp((8/25)^2s^2/8)\) after centering on their conditional mean. The remaining mass is at most \(\xi\), within distance 4 of that mean. Subtracting the overall mean adds to the logarithmic bound at most \(8e^{32}\xi s^2\), using \(e^v-1-v\le v^2e^{|v|}/2\) on those atoms. Consequently, for some constant \(c_0\),
\[
 \Pr\{H-mb_*>c_0+u\}\le e^{-16u^2/m},\qquad 0\le u\le m/4 .
\]

Let \(r\) count nonpreferred labels in the processed portion. Successive conditioning gives \(\Pr(r>m/1000)\le2^m\xi^{m/1000}=2^{-19m}\). Even there \(F_Y\ge128^{-m}\) by requiring zero edits at every block. On the complementary event the preferred distances have total variance \(V_Y>(19/50)m\) for all sufficiently large \(m\). Put \(B' = B-28\) and
\[
 t_Y=\frac{(H-B')_++3\sqrt m}{V_Y}.
\]
At or above \(B=\lfloor b_*m\rfloor\), \(t_Y<5/9\) for large \(m\), using \(b_*\ge21/16\), \(H\le (97/64)m+3m/1000\), and the variance bound. Independently tilt each preferred distance \(D_i\) by the probability factor \(1+t_Y(H_i-D_i)\). It is nonnegative because \(H_i\ge6/5\) and \(D_i\le3\). Its expectation is one. The sum of the means falls by \(t_Y V_Y\) and the variance of the tilted sum is at most \(9m/4\). The probability of meeting \(B'\) under the tilt is at least \(3/4\) by Chebyshev. Cauchy–Schwarz and \(\prod_i(1+t_Y^2\operatorname{Var}D_i)\le e^{t_Y^2V_Y}\) give
\[
 F_Y^{-2}\le 16\exp\bigl(2[(H-B')_++3\sqrt m]^2/V_Y\bigr).
\]

On \(r\le m/1000\), put \(u=(H-mb_*-c_0)_+\). Here \(u<m/4\). The last display is at most a constant times \(\exp(11u^2/m)\), by \((a+b)^2\le2a^2+2b^2\) and \(4/(19/50)<11\). Integrating against the \(e^{-16u^2/m}\) tail bounds \(\mathbb E F_Y^{-2}\) uniformly at the endpoint. The large-\(r\) contribution is at most \(2^{-5m}\). Above the endpoint by any fixed rate \(\varepsilon>0\), words with \(u\le\varepsilon m/3\) have \(F_Y\ge1-e^{-\Omega(m)}\) by bounded independent distances. Integration of the same exponent difference on \(u>\varepsilon m/3\) costs \(e^{-\Omega(m)}\). This proves both upper bounds while charging all target words.

On the stationary model conditioned at every site to the eight perfect labels, the same construction gives the exact threshold \(\mu+(2/3)\Pr_{\rm stat}(Y=0)\), using its own transfer. On the seven preferred labels it is exactly \(\mu\). For the unstitched uniform seven-word control, the fully symmetrized nearest policy has independent conditional distances with counts \((4,15,12,1)/32\) at every target word. Its cap success probability is their sum's lower-tail probability and its full reverse moment is the reciprocal, because failed candidates lie outside the target support. The threshold and its bounded endpoint follow immediately, or from the preceding argument.

## Executable certificates

The implementation uses the original directed two-state transfer. For the posterior of a preferred word it encloses all 128 unnormalized weights relative to the preferred baseline. For a zero or uniform-arrival posterior it scales the imperfect weights by the zero mass instead. Absolute dyadic rounding in either chart avoids constructing denominators with millions of bits on typical draws. If each input weight is accurate to \(\delta\), the outgoing branch weights above are accurate to \(10^5\delta\). Each redirected sum has error at most \(120\delta\), \(V\) at most \(431\delta\), any preferred residual at most \(166\delta\), and each singleton weight at most \(1800\delta\). Applying the two interpolation denominators gives the stated allowance. In the zero chart the retained uniform density per input is \((1+\sum_{Z\cap I}w_x/w_0)/36-w_x{\bf1}_I/w_0\), with error at most \(2\delta\). Multiplication by \(R(y\mid x)\le1\) preserves that bound. A uniform mark is refined along with the precision whenever it straddles a probability boundary. The inherited transfer enclosure is \(O(m\,2^{-p})\) at fixed printing. The normalized branch denominators for preferred words have a positive fixed lower bound, and the zero-chart uniform-arrival row also has a positive fixed mass on each ordinary label. Refinement thus costs expected polynomial work. The executable takes the integer cap directly. If the endpoint cap must be computed from $m$, the entries of the fixed transfer and its signed insertion are rational. The Perron expression for $b_*$ lies in the real quadratic field generated by the leading eigenvalue. Bisection over integer caps with exact quadratic comparisons, including equality, gives its floor after multiplication by $m$ in polynomial bit time.

The checker recovers the tie tables and every marginal on positive rational controls, checks pointwise equality in the signed-distance bound, and compares exact two-step full moments at every integer radius. It exercises both original transfers and reads all named source and auxiliary bits on two smaller repeated physical printers. [Checker](../experiments/check_reverse_cutoff_transport_on_fano_blocks.py)

    python3 -Bu experiments/check_reverse_cutoff_transport_on_fano_blocks.py
