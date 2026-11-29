# Recovering an isolated word from equality of reported physical checks

On the original 31:97 side-thirteen Gibbs writer, encode \(d\) independent binary affine measurements of the same isolated SAT word and print their signed sum modulo three. Here \(d\) can be any positive polynomial. A single numerical prediction accurate with probability \(\pi_d+\delta\), averaged over the measurement matrices and their public signs and offsets, gives a polynomial-time verified witness search for every inverse-polynomial \(\delta>0\). The reduction compares independently generated replies to two related prints. A fixed secret permutation of their category names may depend on their shared public data. It has no effect on this comparison.

There is a second sufficient observation. A joint device given both prints can report one bit indicating whether their true categories differ. Its threshold for the reduction is an advantage \(\delta\) in accuracy above the exact success \((2+4^{-d})/3\) of declaring equality every time. A one-sided certificate that detects a true difference with inverse-polynomial probability gives a nonadaptive verification procedure using linear equations. These statements require acquisition on every isolated input of the reduction. The sparse mask alone attains \(\pi_d\). A uniform predictor or difference certificate with the required excess remains open. [Sharp mask benchmark on the actual numbered clauses](what-the-mask-alone-predicts-on-a-sparse-physical-checksum.md) · [Dense ternary reduction and isolation](recovering-a-sat-witness-from-weak-numerical-gibbs-predictions.md)

## Two recoded records

Write \(w\in\{0,1\}^n\) for the unique old word on a successful isolation attempt and \(w_*=(w,1)\in\mathbb F_2^h\) with \(h=n+1\). Sample a uniform binary \(d\times h\) matrix \(X\). Its \(d\) new Boolean output sites have values \(V=Xw_*\), independent fair bits even if \(w=0\). The last column supplies affine offsets. Use public coins \(c=(r,b)\) independent of \(X\), where the coefficient signs \(r_i\) are independently fair and \(b\) is a uniform trit. The true category is \(G_c(V)=b+\sum_i r_iV_i\bmod3\).

The reduction can write this input from the old formula and the coins alone. Each row of \(X\) becomes a chain of XORs with one new designated output. Its equation fixes the parity of the selected old names and that output to the specified constant term. The sum-modulo-three predicates read these new sites using a three-state propagation with proper clauses. The broad predicate accepts residues \(0,1\), and the narrow predicate accepts residue \(0\). The existing perfect-completeness gap compiler and weighted physical writer turn them into one genuine unconditioned bare or decorated microscopic instance at activity \(2^{-256}\). Their public thresholds map any estimate within \(2^{-26}\) of its own true failure fraction to the correct category. The six public mask bits can be printed by loss-preserving permutations of existing literals. The reduction retains its own thresholds for each print. To compare measured numbers, decode each with its own thresholds before comparing categories. [Affine and physical writer](../experiments/equality_of_recoded_physical_measurement_replies.py) · [Weighted physical separation](three-values-of-one-physical-mean-on-adjacent-sat-restrictions.md)

For a chosen test \(t\in\mathbb F_2^h\), sample \(a\) uniformly in \(\mathbb F_2^d\), independently of \(X,c\). The two records use the matrices \(X\) and \(X+a t^T\) and the same \(c\). When \(t\cdot w_*=0\), their underlying binary vectors are identical. When \(t\cdot w_*=1\), those vectors are \(V,V+a\), independent uniform elements of \(\mathbb F_2^d\).

## The Fourier mass of paired replies

For a returned finite label \(y\), write \(f_{c,y}(X)=\Pr(Y=y\mid X,c)\). Its randomness can come from a measured quantum circuit. Let \(p_{c,y}=\Pr(G_c(V)=y)\) and \(g_{c,y}(v)=\mathbb E[f_{c,y}(X)\mid Xw_*=v]\). The modal mass \(\max_y p_{c,y}=\pi_d\) is the same at every \(c\). The contribution to success from an independent label of the same frequency is at most \(\pi_d\). Centering the conditional label and the true label indicator gives
\[
 \begin{split}
 \delta
 &\le \mathbb E_{c,v}\sum_y
       (g_{c,y}(v)-\mathbb E g_{c,y})({\bf1}_{G_c(v)=y}-p_{c,y}),\\
 M &:= \mathbb E_c\sum_y\operatorname{Var}_v g_{c,y}(v)
       \ \ge\ \frac{\delta^2}{\mathbb E_c(1-\sum_y p_{c,y}^2)}\ \ge\ \delta^2 .
 \end{split} \tag{1}
\]
This is Cauchy–Schwarz under uniform \(v\). The same proof applies to any efficiently printable finite-valued function \(G_c\) of \(V\), using its averaged modal mass. The physical construction here implements the stated trit.

Use the normalized Walsh transform \(\widehat f(B)=\mathbb E_X f(X)(-1)^{\langle B,X\rangle}\) on the binary matrix entries. The functions of \(Xw_*\) have orthonormal character basis indexed by \(B=s w_*^T\), \(s\in\mathbb F_2^d\). Conditional expectation is the orthogonal projection onto these functions. Thus
\[
 M=\sum_{s\ne0}c_{s w_*^T},\qquad
 c_B=\mathbb E_c\sum_y |\widehat f_{c,y}(B)|^2 .
\]
Let \(H(t)\) be the probability that the two reports agree. Conditional on the common public data and the two inputs, generate their replies with independent randomness, also when the inputs coincide. Averaging their product first over \(X\) and then over \(a\) gives
\[
 H(t)=\sum_B c_B{\bf1}_{Bt=0},\qquad
 \nu(u):=\widehat H(u)=
 \sum_{B:\ u\in\mathrm{rowspan}(B)}2^{-\operatorname{rank}B}c_B . \tag{2}
\]
Indeed \(\mathbb E_a(-1)^{a^TBt}\) is the first indicator, and the normalized transform of a binary kernel indicator is uniform weight \(2^{-\operatorname{rank} B}\) on the row space. All \(\nu(u)\) are nonnegative, and their sum is \(H(0)\le1\). The nonconstant terms in (1) have rank one and put half their mass at \(w_*\). Consequently \(\nu(w_*)\ge\delta^2/2\), independently of \(d\).

More generally, the sufficient premise for (2) is \(M\) inverse polynomial. An unknown permutation common to paired calls preserves \(H(t)\) under every change of labels. The numerical success premise can be checked in the original calibrated labels before applying such a permutation. Independent relabelings on the two calls can erase the signal. Disjoint conditional supports by themselves also give no quantitative bound. Returning the entire public matrix has disjoint supports at distinct \(V\), but \(M=(2^d-1)/2^{dh}\) and \(\nu(u)=(1-2^{-d})2^{-h}\) for every nonzero \(u\).

## Extracting and verifying the word

For a prefix \(p\in\mathbb F_2^j\), the total mass of its extensions equals
\[
       \sum_{u_{1:j}=p}\nu(u)
       =\mathbb E_{v\in\mathbb F_2^j}(-1)^{p\cdot v}H((v,0)).
       \tag{3}
\]
One signed equality indicator estimates one term with absolute value at most one. Set \(\gamma=\delta^2/2\). Estimate each surviving child's mass to \(\gamma/4\) and retain measured values at least \(3\gamma/4\). On the joint good event the true prefix of \(w_*\) survives, and each surviving prefix has mass at least \(\gamma/2\). Positivity bounds their number by \(2/\gamma\). Enforce this cap on every run. Hoeffding's inequality with fresh independent pairs gives total failure probability at most \(\eta\) using \(O(n\gamma^{-3}\log(n/(\gamma\eta)))\) pairs. Stop after \(n\) coordinates and check each surviving Boolean word on the original old clauses. This uses only measured classical interfaces to fresh runs.

With coherent access to the generating circuit there is also a direct transformation. Prepare uniform \(X\), run the estimator and its public decoding, copy its label to a clean register, then undo the computation. For fixed \(X\), label \(y\) and reset workspace the amplitude factor is \(\langle0|U_X^\dagger\Pi_yU_X|0\rangle=f_{c,y}(X)\). Apply Hadamards to the \(dh\) matrix bits. The total probability of observing a true nonzero rank-one frequency and reset workspace, summed over labels and averaged over \(c\), is exactly \(M\). Read any nonzero row, remove its final constant coordinate and verify it. Other outcomes can be discarded after verification. Polynomial-precision implementations with total error smaller than the inverse-polynomial success margin suffice.

An ordinary randomized affine isolation of any satisfiable original formula leaves one old word with probability at least \(3/[16(n+1)]\). On the other attempts the program may get arbitrary replies and still checks the original verifier. With \(\eta=1/6\), \(16(n+1)\) independent attempts give overall success greater than \(2/3\) on every YES instance and zero false acceptance on NO. All inputs, prints and computations have polynomial size and time when \(d,\delta^{-1}\) are polynomially bounded and a uniform polynomial-time prediction procedure is available. Classical prediction gives \(SAT\in RP\). Quantum prediction gives \(SAT\in BQP\), which would give \(P=NP\) under the additional external premise \(P=BQP\). [Original isolation probability and gap compiler scope](recovering-a-sat-witness-from-weak-numerical-gibbs-predictions.md#printing-affine-measurements-of-one-old-word)

## A device that reports only whether two categories differ

Let \(E\) indicate a genuine difference between the two true categories, and now choose \(t\) uniformly in all \(h\) coordinates. The two cases \(t\cdot w_*=0,1\) each have probability \(1/2\). At \(1\), the independent uniform binary rows give equal trits with probability \(\sum_y p_{c,y}^2=(1+2\,4^{-d})/3\), by the squared modulus of their two nonconstant ternary characteristic coefficients. The always-equal answer has accuracy
\[
                     \Pr(E=0)=(2+4^{-d})/3 .
\]
Suppose a joint circuit on the pair declares a difference with bit \(D\). It may use both inputs in one computation. If its measured accuracy exceeds this benchmark by \(\delta\), the implication \(E=1\Rightarrow t\cdot w_*=1\) gives
\[
 \delta\le2\Pr(D=1,E=1)-\Pr(D=1)
        \le -\mathbb E [D(-1)^{t\cdot w_*}] .
\]
Writing \(f(t)=\Pr(D=1\mid t)\), the autocorrelation \(H_f(v)=\mathbb E_t f(t)f(t+v)\) therefore has nonnegative Fourier coefficients \(\widehat f(u)^2\), with at least \(\delta^2\) at \(w_*\). Two fresh executions of the joint comparator sample the product. Equation (3) and the same original verification recover the witness. This route permits entanglement within a single prescribed pair comparison. Repeated experiments use fresh preparations.

A sound positive difference certificate with density at least \(\alpha\) gives a shorter classical procedure. Each positive \(t\) supplies the equation \(t\cdot w_*=1\). While the span of certified rows has size less than \(\alpha 2^h/2\), a fresh uniform test grows the span with probability at least \(\alpha/2\). The expected time to reach this size is at most \(2h/\alpha\). Fix a nonadaptive batch of \(\lceil12h/\alpha\rceil\) tests. By Markov's inequality, with probability at least \(5/6\) the resulting consistent equations leave at most \(2/\alpha\) candidate words. Impose the known final bit, enumerate that affine space and verify all old words. Abort on inconsistency or an excessive enumeration size. Soundness and density here are required on successfully isolated attempts. Original verification applies throughout.

The finite checker recomputes (2) from 150 rational conditional laws, directly enumerating both reports and every Fourier coefficient. For three positive coefficient signs on a \(3\times3\) matrix and \(w_*=101\), the only masses for an exact report are \(\nu(0)=43/64\) and \(\nu(w_*)=21/64\). The same masses occur when every category is shifted by one. The printed control compiles proper XOR and residue predicates. Its finite truth-table gap adapter supplies actual satisfying and gap-NO bodies, and its oracle identifies the resulting layouts from literal rows. At both printer choices every one of the 96 numerical reports is deliberately mapped to the next category. Paired comparisons recover the original verified word \(011\) in each printer. This limited oracle distinguishes only the three fixture layouts. The complete isolation and verification entry point accepts the YES and rejects the NO fixture for each printer across 384 distinct native calculations. An additional 97-row measurement control checks affine propagation at growing checksum width. [Finite tests and complete physical controls](../experiments/check_equality_of_recoded_physical_measurement_replies.py)

    python3.13 -B experiments/check_equality_of_recoded_physical_measurement_replies.py
