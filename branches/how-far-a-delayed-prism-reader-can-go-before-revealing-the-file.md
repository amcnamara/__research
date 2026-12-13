# How far a delayed prism reader can go before revealing the file

For two classes that differ in a linear statistic, even the first exact hidden query is impossible. At small error there are two different scales. The error here includes any later disclosure of the **same entire file** to a caller who kept all previous phases.

* With a uniform mark in one of two halves of size \(b\), the optimal error through \(t\ge1\) calls is \(\Theta(\min(1,t^2/b))\), with leading term \(4t^2/b\) when \(t=o(\sqrt b)\). Blank replies followed by writing a fresh mark have error of order \(t/\sqrt b\) in that range. A simulator retaining only \(b\) dimensions attains the first bound. Retaining only a classical record of \(2b\) possible values suffices up to a factor three. Order \(b\) dimensions are necessary for error \(O(t^2/b)\) there.
* For a uniform word of weight \(k\) or \(k+1\) at \(n=2k+1\) sites, the error is \(\Theta(\min(1,t/n))\). It is asymptotic to \(t/n\) for growing \(t=o(n)\). At the cut one may keep just \(\binom nt\) dimensions for \(t\le k\). Every simulator of vanishing error needs at least \((1-o(1))\binom nt\) dimensions for \(t=o(n)\).

## What is being simulated

Use the [coherent file interface](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) with an XOR response, equivalently a phase on the addressed sign controlled by the Hadamard-basis response bit. Public fields are free of oracle charges. For each fixed class \(h=0,1\), the reference samples its law once and answers indefinitely. The simulator is independent of \(h\) through reply \(t\). After this cut it is given \(h\). Compare with the corresponding reference in half trace norm, taking the worst class, caller, stopping time and finite continuation. The caller may be adaptive, fully entangled and computationally unbounded. It has no reset. We compare the two fixed choices separately. We do not condition either reference on a rare prefix event.

To prove an upper bound it suffices to prepare the caller's state and a classical label for the file at the cut. Every further controlled read contracts their joint error. Pad any earlier stop with inactive calls. For necessity the caller may retain its entire prefix state and use fresh registers to read and record all fields. Map any malformed string to an arbitrary legal file of the requested class. Thus the later read induces a POVM \(F_w\) on the private memory at the cut. All records carried over this cut, including classical ones, count toward dimension \(m\). They may be mixed, with an inaccessible discarded environment. Independent new ancillas afterward are free. There is no claim on minimum peak workspace.

This tests more than a fixed-error query decision lower bound. We use [Beals et al., Lemmas 4.1–2](https://arxiv.org/pdf/quant-ph/9802049#page=5) for the standard degree interpretation of query histories and [Nayak and Wu, Corollary 1.2](https://arxiv.org/pdf/quant-ph/9804066#page=3) as the decision comparator for adjacent weights. The [strategy purification theorem of Gutoski, Rosmanis and Sikora, Theorem 10](https://arxiv.org/pdf/1704.04033v2#page=7) supplies general existential comparisons. Below we synthesize the operations and test the file after release. Both examples have threshold degree one and have distinct first moments, so the [exact Gram criterion](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) permits zero hidden calls.

## One mark in a chosen half

Let \(b\ge2\). Draw the mark uniformly on the chosen side. It is the only one in the file. There is an immediate way to delay the choice. Put one independent uniform provisional mark on **each** side. Answer honestly until the cut and discard the mark from the unrequested side. The caller could retain a coherent trace of that mark. We first quantify how small that trace is while reducing the retained dimension.

### A common initial direction

Write \(u\) for the uniform unit vector on \(b\) positions and
\[
 g_i=\frac{|i\rangle-u/\sqrt b}{\sqrt{1-1/b}}.
\]
Take two orthogonal copies \(Q_0,Q_1\) of \(u^\perp\), both orthogonal to a common unit vector \(\omega\). Also use the subspace names as projections. The private state starts at \(\omega\). In \(P_h=|\omega\rangle\langle\omega|+Q_h\) the vectors
\[
 \gamma_{h,i}=\omega/\sqrt b+\sqrt{1-1/b}\,g_{h,i}
\]
form an orthonormal basis. Reply at \((h,i)\) with the reflection \(I-2|\gamma_{h,i}\rangle\langle\gamma_{h,i}|\) on the phase branch. At the cut project on the selected \(P_h\), measuring its basis on success. On rejection output an independent uniform label on the selected side. No postselection is needed.

Purify the tester. Let \(\Psi_r\) be the joint state after \(r\) calls and \(\Phi_r\) the ideal state using the selected side only, with every opposite-side reflection replaced by identity. This ideal state is a purification of the right law, since \(\omega\) is uniform on the selected labels. Define \(q_r=\|Q_{1-h}\Psi_r\|\) and \(f_r=\|P_h\Psi_r-\Phi_r\|\). The unwanted reflections have off-diagonal block norm at most \(2/\sqrt b\), and their compression to \(P_h\) differs from identity by at most \(2/b\). The selected reflections preserve both spaces. These estimates hold under coherent address controls since the queried blocks are in direct sum. Caller gates preserve both norms. Thus
\[
 q_{r+1}\le q_r+2/\sqrt b,\qquad
 f_{r+1}\le f_r+2/b+2q_r/\sqrt b .
\]
Both start at zero, giving \(q_t\le2t/\sqrt b\) and \(f_t\le2t^2/b\). The half trace norm for the projected, subnormalized pure state against the ideal pure state is at most \(f_t\) by expanding their difference of outer products. The rejected state contributes \(q_t^2/2\). Consequently the entire disclosed error is at most \(4t^2/b\).

For the two independent provisional marks, condition on the mark kept, then purify the opposite mark with initial uniform vector \(u\). Project on \(u\) and its orthogonal complement when discarding that register. Exactly the same two block bounds apply. Averaging over the kept mark proves the same error for that \(b^2\)-record construction.

### Disclosure forces both the coefficient and storage

On one fixed side, use the [Grover rotation](https://arxiv.org/pdf/quant-ph/9711070) on \(u\) for \(t\) calls. With the mark there at \(i\), the caller holds
\[
 \psi_i=c u+s g_i,\qquad
 (c,s)=(\cos(2t\theta),\sin(2t\theta)),\qquad
 \theta=\arcsin(1/\sqrt b).
\]
With the mark elsewhere it holds \(u\). For blank-then-write the disclosed trace distance on the first experiment is \(|s|\), by comparing the pure states conditional on each tag. The standard hybrid replacing each blank-call state by its marked reply gives at most \(2t/\sqrt b\) on average over the later uniform mark, by Cauchy–Schwarz on address probabilities. The caller who knows the future tag can use the corresponding pure-state test. Even with an arbitrary new tag distribution, blank replies eliminate the off-diagonal signal below.

Let \(\rho_i\) be the actual caller states, including their probabilities, conditioned on the eventual disclosed mark \(i\) on this side. Their sum \(\rho\) is the common prefix marginal. If the worst error is \(\epsilon\), then \(p=\mathrm{Tr}((I-uu^*)\rho)\le\epsilon\), by the other class. Use the conditional Hermitian contraction \(g_i u^*+u g_i^*\). Positivity and Cauchy–Schwarz give
\[
 sc-\epsilon\le L=\sum_i\Re\langle g_i|\rho_i|u\rangle
       \le\sqrt{p(1-p)}\le\sqrt\epsilon .
\]
For \(sc>0\), this proves
\[
 \epsilon\ge\left(\frac{2sc}{1+\sqrt{1+4sc}}\right)^2.
\]
The lower bound is asymptotic to \(4t^2/b\) throughout the stated small-error range. For larger \(t\) use a shorter test of order \(\sqrt b\) with a small constant and pad. At bounded \(b\), even a single classical address has a positive class gap.

For the dimension lower bound purify the joint cut state, including any discarded environment. Contract the caller register with \(\langle u|\) to obtain \(a\), and with \(\langle g_i|\) to obtain \(b_i\). Extend the later effects \(F_i\) by identity on the environment. Then
\[
 L=\Re\sum_i\langle b_i|F_i a\rangle,\qquad
 \sum_i\|b_i\|^2=bp/(b-1).
\]
The second formula follows from the tight frame of the centered vectors. Since \(F_i^2\preceq\|F_i\|F_i\) and the disclosed probabilities are within total variation \(\epsilon\) of uniform,
\[
 \sum_i\|F_i a\|^2\le \sum_i\|F_i\|\mathrm{Tr}\rho_i
       \le m/b+\epsilon.
\]
Here \(\sum_i\|F_i\|\le\sum_i\mathrm{Tr}_{\rm memory}F_i=m\) refers to the original effects before extension. Thus for positive \(\epsilon\),
\[
 \frac m b\ge(1-1/b)\frac{(sc-\epsilon)_+^2}{\epsilon}-\epsilon .
\]
At the achieved upper bound the right side tends to one for \(1\le t=o(\sqrt b)\). The next construction attains that leading dimension.

### Reaching the leading memory bound with two bases

No part of the \(b\)-dimensional private register needs to be a designated vacuum. Start it in \(I/b\). Use the computational basis for the first half and the discrete Fourier basis for the second. In each case the sign reply is a reflection on the addressed basis vector. When the class arrives, measure in that basis and keep the label.

To prove the error bound, purify the initial state to a maximally entangled pair with an inaccessible environment. In the requested basis \(e_i\), the initial vector is \(\sum_i e_i\otimes\overline{e_i}/\sqrt b\). Use the projection \(P\) onto the span of those \(b\) matching pairs. The requested queries preserve this space and on it give precisely the ideal oracle. For any opposite basis vector \(f\), the projector \(\Pi=|f\rangle\langle f|\otimes I\) satisfies
\[
           P\Pi P=P/b,\qquad
           \|(I-P)\Pi P\|=\sqrt{(1-1/b)/b}.
\]
Indeed the environment cancels all off-diagonal entries of the compression, and mutual unbiasedness sets each diagonal. The norm follows by squaring. Thus the same \(q_r,f_r\) recurrence holds with \(I-P,P\). Measuring the requested basis on the actual register and tracing out the environment kills the cross terms between \(P\) and its complement. For each disclosed \(i\), the matching environment vector \(\overline{e_i}\) is orthogonal to all unmatched environment vectors. The projected term and the discarded weight again give total error at most \(4t^2/b\). The purifying register enters only the proof. Preparing a uniform mixture and immediately erasing the preparation record suffices.

The result also works for any supplied family of pairwise mutually unbiased bases, with one mark in one of the corresponding disjoint arms. For each fixed choice, the same opposite-query bound applies in direct sum over all other addresses, independent of the number of arms.

### A classical record after coherent queries

Here the retained state is diagonal at the cut, with no promise of classical implementation before it. Choose one active side fairly. On that side suppress \(h\) in the notation for the basis. Define \(O_1\) to be the ordinary reflection on \(\gamma_i\), \(O_0\) the reflection on \(g_i\) fixing the initial direction, and \(O_2=O_1O_0O_1\). Use identity elsewhere, including on idle calls. Run \(O_2\), measure the \(\gamma\) basis and retain only the active side and label. Reveal the retained label if its side is requested, otherwise reveal a fresh uniform label on the requested side.

For fixed active side write \(\mathcal O_j\) for the controlled unitary channel, \(\sigma_j\) for the joint state in the program with reply rule \(j\). The successive differences of the reply channels in diamond norm are at most \(4/\sqrt b\) since \(\|O_1-O_0\|=2/\sqrt b\). Also \(\mathcal O_j=(\mathcal O_1\mathcal O_0)^j\mathcal O_0\) for \(j=0,1,2\), so the second difference has norm at most \(16/b\). At step \(r\) successive state differences have trace norm at most \(4r/\sqrt b\). Put \(D=\sigma_2-2\sigma_1+\sigma_0\). A reply updates \(D\) to
\[
 \mathcal O_2D+2(\mathcal O_2-\mathcal O_1)(\sigma_1-\sigma_0)
       +(\mathcal O_2-2\mathcal O_1+\mathcal O_0)\sigma_0 .
\]
Caller operations common to all three programs contract the trace norm. Summing the increments \(16(2r+1)/b\) gives \(\|D_t\|_1\le16t^2/b\). Measuring the label in program one is ideal. In program zero it gives a uniform label independent of the blank replies. Thus combining the active branch with a half-weight **blank** alternative costs at most \(4t^2/b\).

The true wrong-side branch uses the enhanced reflection, whose normal has vacuum coefficient \(2\sqrt{b-1}/b\) up to sign. Repeating the projection proof with coefficient bounded by \(2/\sqrt b\) gives error at most \(16t^2/b\) from that blank alternative when its record is ignored. It has probability half. The total is at most \(12t^2/b\). Merely choosing which ordinary provisional mark to keep at random before seeing the requested class would lose a first-order disclosed signal.

## Uniform adjacent central layers

Take \(n=2k+1\) with \(k\ge1\). The complete word is uniform on the layer of weight \(k+h\). Write \(\epsilon_*(n,t)\) for the minimum error. For \(1\le t\le k\) we have
\[
 \tfrac12|\sin((2t-1)\arcsin(1/n))|
      \ \le\epsilon_*(n,t)\le\frac{t}{n-2t+2}.
\]

For the lower bound take the uniform initial vector on the \(n\) addresses. If \(G\) is the Grover iterate, coherently choose \(G^t\) or \(G^{-(t-1)}\) with equal amplitudes. Both branches fit into \(t\) calls by interleaving the known reflections appropriately and padding with identity. The relative overlap on layer \(k+h\) is
\[
 \cos((2t-1)(\pi/2+(-1)^{1-h}\arcsin(1/n))).
\]
Testing the plus state of the branch qubit gives a probability difference twice the displayed lower bound. Both classes share the simulated prefix. This proves the lower bound even before disclosure.

### Computing the switch

Use the [Boolean lattice chains and signed rotations](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) from the exact case. At weight \(\ell\) denote a chain basis vector by \(|j,\alpha,\ell\rangle\), where \(j\) is its starting weight and \(\alpha\) its coupling path. There are \(\binom nj-\binom n{j-1}\) such paths of type \(j\), with \(\binom n{-1}=0\). On either central layer the history from \(r\) phase queries has only \(j\le r\). Indeed each coefficient as a function of the label is a polynomial of degree at most \(r\). A squarefree monomial of degree \(s\) is a column of the inclusion matrix from weight \(s\), hence uses only chains starting at \(j\le s\). This holds with arbitrary vector coefficients.

Choose an independent fair initial layer and prepare its uniform superposition. Answer by the usual controlled sign. At the cut transform to the chain basis and retain only \(j,\alpha\), erasing the known weight in each branch and discarding the random coin. For either requested layer supply that weight and invert the chain transform, then measure the label. There are \(D=\binom nt\) paths to keep by telescoping. Ranking and unranking them takes polynomial time using the ballot recurrence from the exact case. Crucially the inter-layer map \(T|j,\alpha,k\rangle=|j,\alpha,k+1\rangle\) is the polar part of the raising inclusion matrix. The latter acts with strictly positive coefficient \(k+1-j\) between corresponding vectors, so is invertible. Consequently \(T\) is permutation equivariant. In analyzing a particular query we may couple its bit last.

On the other \(n-1\) bits take a chain starting at \(j\) and write \(a=k-j\). On the two last-bit states, the two successive coupling rotations at total weights \(k,k+1\) have squared sines \(a/(2a+1),(a+1)/(2a+1)\), with positive first columns in compatible order. This is the qubit coupling rule obtained by raising from the first vector of the longer chain, with its orthogonal complement chosen consistently. Thus \(T\) on this block is \(R_{a+1} R_a^\top\) and has sine of magnitude \(1/(2a+1)\). For a sign query, the norm of the difference between applying the sign before or after \(T\) is twice that value, since the sign is diagonal with entries \(1,-1\). Before call \(r+1\) only \(j\le r\le t-1\) can occur, so \(a\ge1\). The endpoint with one state never enters this estimate. The block bound holds for a controlled superposition of addresses and for the inverse direction.

The map sends the initial uniform vector to its counterpart. Moving it through \(t\) calls therefore costs at most \(\sum_{r<t}2/(n-2r)\) in pure-state norm. The common caller gates commute with it, and the bound also limits trace distance after decoding. The initial layer required a change only half the time. This proves the upper bound. It gives the stated asymptotic coefficient for growing \(t=o(n)\). For larger \(t\) the trivial error bound one and a padded test of length a small fixed fraction of \(n\) suffice for order estimates.

### A dimension lower bound that survives discarded work

The caller makes \(t\) phase queries on a uniform superposition of all \(t\)-subsets, keeping the subset register. For a fixed word \(w\), the resulting vector is
\[
 \psi_w=D^{-1/2}\sum_{|S|=t}(-1)^{|S\cap w|}|S\rangle .
\]
Let \(P\) project onto chains starting at \(t\) in that register. Its rank is \(r=D-\binom n{t-1}\). For the ideal marginal \(\rho\) on either requested layer,
\[
 P\rho P=(p/r)P,\qquad
 \|P\psi_w\|^2=p=\frac rD\,4^t\frac{\binom{n-2t}{k-t}}{\binom nk}\ge r/D .
\]
To see this, expand each character into inclusion columns. All the terms below degree \(t\) disappear under \(P\), leaving
\[
 P\psi_w=\frac{(-2)^t}{\sqrt D}\,
      P\sum_{|S|=t,\ S\subseteq w}|S\rangle .
\]
On each top chain the inclusion to layer \(\ell\) acts by \(\sqrt{\binom{n-2t}{\ell-t}}\), from multiplying raising factors and dividing by \((\ell-t)!\). The two middle coefficients agree. Equivariance gives equal projected norm for every label in the layer. The multiplier of \(r/D\) is \(4^t(k)_t(k+1)_t/(n)_{2t}\) in falling factorials. Its consecutive factors are \((n-2i+1)/(n-2i)\).

Let \(\sigma\) be the actual caller marginal at the cut and take \(\alpha>\epsilon\). Within \(P\) keep the spectral projection \(R\) of \(P\sigma P\) at eigenvalues at most \((1+\alpha)/r\). The discarded fraction of the \(r\) dimensions is at most \(\epsilon/\alpha\) since measuring just that high-eigenvalue space would distinguish the two marginals by more than \(\alpha/r\) per discarded dimension if any are discarded. After disclosure of \(w\), test the effect
\[
                     R|\psi_w\rangle\langle\psi_w|R/p .
\]
It has norm at most one. Ideal success is the average of \(\|R\psi_w\|^4/p\), at least \(p(1-\epsilon/\alpha)^2\) by Jensen. The actual subnormalized caller state for output \(w\) is bounded by \(\|F_w\|\sigma\) in positive order. On \(R\) the marginal has norm at most \((1+\alpha)/r\) after compression. Summing over tags bounds actual success by \((1+\alpha)m/r\). Hence
\[
 \frac{m}{D}\ \ge\
 \frac{r}{D}\frac{(r/D)(1-\epsilon/\alpha)^2-\epsilon}{1+\alpha}.
\]
Take \(\alpha=\sqrt\epsilon\) for positive vanishing error. When \(t=o(n)\), \(r/D=1-t/(n-t+1)\) tends to one. In particular charging only the entropy of the choice between two classes would miss nearly all of the information the caller can demand.

## What changes when the retained memory must be classical?

A classical cut of size \(m\) means that the caller and retained record are jointly classical on the latter register in one fixed basis. Arbitrary private quantum operations and discarded work are allowed before the cut. With the fresh-register disclosure test, for either \(h\) every subnormalized caller state for output label \(w\) has the form
\[
       \sigma_{h,w}=\sum_{j=1}^m p_j q_h(w\mid j)\tau_j,
\]
where \(p\) is a distribution and \(\tau_j\) are normalized states independent of \(h\). This is stronger than separately measuring an \(m\)-dimensional quantum program in a basis chosen after the cut.

### The one-mark cost doubles

Use both Grover tests in superposition on disjoint arms, with initial vector \(\xi=(u\oplus u)/\sqrt2\). On revealed label \(i\) in arm \(h\), the ideal final vector is the sum of \(cu+sg_i\) in that arm and \(u\) in the other, divided by \(\sqrt2\). Project onto the direct sum of the two excitation spaces by \(J\). For each ideal output the column obtained by applying its subnormalized state to \(\xi\) and then \(J\) is
\[
        (A/b)\,g_{h,i},\qquad A=s(1+c)/(2\sqrt2).
\]
For either class the actual columns differ by a sum of vector norms at most \(2\epsilon\), by the trace-norm test on the entire disclosure. All actual columns lie in a common space \(V\) of dimension at most \(m\), spanned by \(J\tau_j\xi\). The same conclusion holds for a pure joint state at the cut when **every** purifying register is counted. In that case all disclosed states are supported on the caller's Schmidt support of dimension at most \(m\), so take its image by \(J\).

For \(A\ne0\), the sum over both arms of squared distances from \(g_{h,i}\) to \(V\) is at most \(4b\epsilon/|A|\), since each distance is at most one. Taking the trace against the two tight frames gives
\[
               m\ \ge\ 2(b-1)(1-2\epsilon/|A|).
\]
Thus for \(1\le t=o(\sqrt b)\) and any error \(O(t^2/b)\), a classical record needs \((2-o(1))b\) possible labels. The enhanced reflection construction uses \(2b\). For a fully purified program the common-direction construction uses \(2b-1\). This explains why keeping the inaccessible environment in the two-basis proof as *charged* storage would change the result.

### An exponential difference on the middle layers

Put \(L=\binom nk\). For \(t\ge1\), use \(t\) fresh identical phase probes. Each probe has an extra idle coordinate, giving the tensor power of
\[
 v_w=(|{\rm idle}\rangle+\sum_i(-1)^{w_i}|i\rangle)/\sqrt{n+1}.
\]
Accept by testing this pure state after disclosure. Two distinct words on the same central layer differ on an even number of sites from 2 through \(n-1\). Their absolute overlap on the full tensor power is at most \(r_0=(1-4/(n+1))^t\), including near complements. Denote the tensor-power projector by \(A_w\). Assign each target \(w\) of one requested layer to the record \(j\) maximizing \(\mathrm{Tr}(A_w\tau_j)\). Write \(d_w=1-\max_j\mathrm{Tr}(A_w\tau_j)\).

A group of \(l\ge1\) words assigned to the same record has sum of projectors of norm at most \(1+(l-1)r_0\), by the absolute row sums of their Gram matrix. This holds on **every subgroup** as well. Put \(a=1-r_0\). The group's sum of deficits truncated at \(a\) is at least \((l-1)a\). Charge \(a\) on each word at or above that threshold and apply the subgroup estimate to all remaining words. For the actual tag law \(q\), one has \(\sum_w q_w d_w\le\epsilon\), since the ideal rejection probability is zero. Total variation from uniform is at most \(\epsilon\). Transferring the **truncated** deficits costs at most \(a\epsilon\), even if a simulated record never emits some labels. Hence
\[
 (1-m/L)a\le L^{-1}\sum_w\min(d_w,a)\le(1+a)\epsilon,
 \qquad
 \frac mL\ge1-\frac{(2-r_0)\epsilon}{1-r_0}.
\]
In particular \(\epsilon\sim t/n\), \(t=o(n)\), requires at least \((3/4-o(1))L\) classical labels.

For arbitrary \(\epsilon=o(1)\) use just one probe and pad with inactive calls. At least a fraction \(1-\epsilon-\epsilon/\delta\) under the uniform law have \(d_w\le\delta\), for any \(0<\delta<1/2\). Two such words assigned to the same record have overlap at least \(1-2\delta\) in absolute value by the two-projector bound. They are within \(\delta(n+1)\) in Hamming distance of each other or of each other's complement. Thus each record handles at most \(2\sum_{i\le\delta(n+1)}\binom ni\) such words. Choosing \(\delta=\sqrt\epsilon\) for positive vanishing error gives \(\log_2 m\ge n-o(n)\), even for a single query. By comparison the quantum program retains only \(\lceil\log_2 n\rceil\) qubits at one query and \(\log_2\binom nt+O(1)=o(n)\) for \(t=o(n)\).

### A classical procedure of the same error order

Choose the initial layer fairly and a uniform file from it. Answer with that actual file. Retain only the file, including its layer, in \(2L\) possible classical records. If the other layer is requested, flip a uniform eligible bit. Once the changed file is revealed, the original file is conditionally uniform among its \(k+1\) neighbors on the original layer. For each revealed label one could use the unwanted-mark projection bound, conjugating the replies by the revealed signs, to obtain an overall bound \(2t^2/(k+1)\). Averaging over the labels before estimating the coherent change improves this to
\[
       \epsilon\le t/(n-2t+2)+t/(k+1),\qquad 1\le t\le k .
\]

Indeed let \(f\) be the array of normalized pure caller states on the initial layer after \(t\) calls, and \(g\) its counterpart on the target layer. Use the uniform mean squared norm on arrays. Averaging over neighbors sends \(f\) to \(z=Af\), where \(A\) is the raising matrix or its adjoint divided by \(k+1\). Relative to the polar identification the multipliers are \(1-j/(k+1)\) on the reached chains \(j\le t\). Consequently
\[
 \|z-g\|\le t/(k+1)+2t/(n-2t+2),
 \qquad 1-\|z\|^2\le 2t/(k+1).
\]
At each target label \(w\) the conditional mixture of old pure states dominates \(z_w z_w^*\) by positivity of the covariance. Its excess has mean trace \(1-\|z\|^2\). Comparing the two outer products as in the projection estimate and taking the mean yields error at most \(\|z-g\|+(1-\|z\|^2)/2\) in the switched branch. This branch has probability half. In particular, for \(t=o(n)\) the classical procedure needs at most \((3+o(1))t/n\) error. The record lower bound at this guarantee is still \((1/4-o(1))L\). The comparison concerns storage across a cut. With polynomial explicit file size the exponential dimension is only a linear number of classical bits.

The [classical-record checker](../experiments/check_classical_record_prices_at_delayed_prism_disclosure.py) checked 36 two-arm programs, 49,230 groups of tensor-power projectors, 150 nonuniform tag controls and 96 full readouts after the adjacent-bit correction. In 75 of the changed tag controls the actual mean projection deficit was below its uniform surrogate. At \(n=4097,t=8\) the classical guarantee is \(16352/2788689\). At that error the label bound requires 4,089 classical bits, the explicit procedure retains 4,092, and the quantum construction needs 81 qubits at its smaller error. The bit comparison uses exact integers and rational bounds, while the small density matrices were checked numerically.

## Implementation and the original oracle comparison

In the one-mark algorithm a basis change sending the uniform vector to the first coordinate implements the two frames. A controlled reflection is a basis change, a sign on equality and the inverse change. For the centered vectors one can use a permutation taking the address to the first position and a rotation against the uniform vector on the remaining positions. These operations use a polynomial number of gates in \(b\). They need only polynomial in \(\log b\) gates with binary-indexed arithmetic and uniform interval preparation, by choosing successive binary digits with probabilities given by the remaining counts in the two child intervals. In the centered case the basis vector at the distinguished position and the uniform vector on its complement form an orthogonal pair, so the signed rotation is explicit. Computing the child sizes and angles, then uncomputing the workspace, suffices. For the two-basis method the inverse Fourier transform can always be synthesized by a polynomial in \(b\) number of two-level rotations, and at powers of two the usual binary Fourier circuit costs \(O(\log^2 b)\) ideal gates. For arbitrary \(b\) the phase on a Fourier address can instead be implemented by a reversible phase gradient on the uniform interval and its inverse. Approximate final Fourier measurement requires only phase estimation of the cyclic shift. Each controlled power is modular addition, and precision finer than \(1/(3b)\) identifies the nearest multiple of \(1/b\). Use guard bits for arbitrarily small failure, and trace out the eigenvector, which removes cross terms between distinct labels. The adjacent-layer procedure uses the [qubit Schur recursion](https://arxiv.org/pdf/quant-ph/0407082#page=3) with \(O(n^3)\) individually controlled rotations and polynomial-size address arithmetic. No dense singular value decomposition enters the implementation. Dimension counts are for the supported spaces, with qubit counts given by rounding their binary logarithms up. They use exact ideal rotations. For a fixed universal gate set approximating each elementary operation to \(\eta/L\) for \(L\) operations adds at most \(O(\eta)\) error by telescoping. One may map any mass escaping the intended compressed space to a fixed record. After measurement the ordinary file can be used indefinitely with exact reversible Boolean access.

Suppose the required class is the OR of a zero-or-one-mark opaque table of size \(N\). Write \(p_0\) for preprocessing calls into that table and \(q\) for the maximum calls per field request. Under a fixed error less than half on the whole interaction,
\[
 p_0+O(\sqrt b)\,q=\Omega(\sqrt N)
       \quad\hbox{or}\quad
 p_0+n q=\Omega(\sqrt N)
\]
respectively. For the first use search on one half with a verified hit, with enough constant repetitions or exact promised search. For the second read all sites and count. Apply the [one-mark hybrid](the-cost-of-exposing-a-two-name-prism-from-an-opaque-gate.md) to these decision tests. Conversely, at any fixed positive target error use a sufficiently small constant times \(\sqrt b\) or \(n\) hidden calls. Split exact promised search over these calls and the following one, finishing before answering that next request. Search uses independent workspace. Earlier stops are covered by the prefix estimate. With no preprocessing this gives per-request costs \(O(\lceil\sqrt{N/b}\rceil)\) and \(O(\lceil\sqrt N/n\rceil)\). These source-query prices include no free access to a readout of the class. The search workspace is separate from the cut dimensions for delaying the choice itself.

In the [reproducible first-read model](the-cost-of-exposing-a-two-name-prism-from-an-opaque-gate.md), the fractional certificate number on a zero file is one in the first experiment. All opposite marks differ at the original position. In the second it is \(k+1\). Each singleton change of a zero to one is possible and every change of class consumes some zero. The corresponding lower bounds are \(p_0+q=\Omega(\sqrt N)\) and \(p_0+\sqrt{k+1}\,q=\Omega(\sqrt N)\). Forgetting the original choice while keeping the right correlations with the caller is the operation that permits different rates.

For physical sign inputs the [existing programmable exact-one rows](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) fix \(z=0\) by \(E(z,z,\neg z)\) and set a new \(a_i=w_i\) by \(E(z\oplus w_i,z,\neg a_i)\). Here \(E\) requires exactly one true literal. A fixed Boolean circuit computes half membership on one-hot inputs or compares the population count with \(k\), using the earlier deterministic gate rows. There is one variable sign per written bit. The other fields and the two probe locations are public. This is a polynomial expansion, including the physical printer, and does not assume that arbitrary circuits can already be read from two names. With \(N=2^m\), a polynomial number of fields in \(m\) still leaves an exponential source cost. The step using explicit gate predecessors in the ordinary input remains unavailable from opaque queries. Neither these simulators nor their lower bounds resolve the ordinary sampler or either P versus NP objective.

## Checks and limits

The [small implementation](../experiments/approximate_prism_interfaces_against_disclosure.py) and [full-disclosure tests](../experiments/check_coherent_prism_choices_against_file_disclosure.py) compare the unnormalized caller density separately for every revealed label. Run the latter with Python, NumPy and assertions enabled. The mixed-register routine keeps an unused purification axis for checking the output. No reply or measurement uses it. With both class choices and all four one-mark procedures, 640 random coherent comparisons passed, including half sizes 3 and 13. Separate Grover controls through \(b=64\) matched the exact disclosed trace distances. For center sizes 3, 5, 7 and 9 the polar matrix from dense singular value decomposition matched the coupling-path transform. Seventy projected commutator norms and 140 full output comparisons passed. Numerical equalities have tolerances between \(10^{-12}\) and \(10^{-10}\).

Two large checks evaluate the scalar formulas only. At \(b=2^{60}\) and \(t=2^{20}\) blank-then-write gave 0.00195312376 on the selected Grover test. The optimal error lies between 0.00000379984 and 0.00000381470, with \(m/b\ge0.99608\) required at the constructive bound. At \(n=1,073,741,825\), \(t=1,024\), the central error lies between \(9.53208\cdot10^{-7}\) and \(9.53677\cdot10^{-7}\). At least 0.99707 of the stated dimension is necessary at the latter construction's error.

[ProvisionalSignBudget.lean](../lean/ProvisionalSignBudget.lean) checks the integer estimates. For the first projection argument take ceilings of \(\sqrt b\,q_r/2\) and \(b f_r/2\). For the enhanced wrong-side branch use \(\sqrt b\,q_r/4\) and \(b f_r/8\). For channel differences take ceilings of \(\sqrt b/4\) times the maximum consecutive trace norm and \(b/16\) times the second-difference trace norm. Each pair obeys the two integer recurrences of **Envelope**. The first bound on \(b\epsilon\) is checked by **single_space** and the classical-record bound by **classical_record**, both using **prefix_bounds**. The falling-factor estimate is **harmonic_mass**. Under pinned Lean 4.19.0 run `lean --trust=0 -DwarningAsError=true ProvisionalSignBudget.lean` from the lean directory. All four axiom reports contain only propext and Quot.sound. The channel, dimension and gate arguments are mathematical proofs.

## The same experiments on the measured signs

The [numbered control](../experiments/check_one_mark_and_middle_layer_observations_on_signed_prisms.py) uses the [four-toggle host](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) and reads all four bits back from **each returned word**. In least-significant order the signs are \(c,a,b,d\) at comparison indices 510, 600, 930 and 960. In each layout the template and all clauses are fixed. The only toggles are the four target bits. The zero or one ground-sector XOR is
\[
           H=d\oplus((c\oplus a)\wedge(c\oplus b)).
\]
At \(b_{\rm half}=2\) the one-hot masks 2 and 4 give zero, 1 and 8 give one. The four provisional pairs are 3, 5, 10, 12. Erasing one of the two marks in each pair gives the requested class, and a chronological blank prefix is mask 0. The provisional and blank masks are legitimate settings of the device outside this one-mark promise. On tying \(d=c\) the central layers of the three independent bits are 2, 4, 9 and 6, 11, 13. Querying either copy of \(c\) costs one underlying bit request.

With seeds 45321 and 45322 the physical pairs are (760136, 765015) and (905085, 986630). For each of these 13 masks in each layout exactly one sector has floor count 27,648 and the other count is zero. Each conditional draw used seed \(9011+\text{mask}\). Its original score and the score after the [simultaneous repair](rank-of-named-measurements-and-native-passage-on-the-planar-sat-source.md) were measured separately. Both words preserve the toggles, pins, reported XOR and logical spins. Repair changes the distribution.

The verifier computes every signed literal on the received streams of 1,407,900 and 1,852,500 clauses. [The multiplicity check](../experiments/check_signed_cover_samples_on_original_sat_prisms.py) identifies the source triple by the private names, weights repeated banks by 791 and fixed padding once, and checks the resulting costs against the independently recovered local charges. This scores the repeated assignments by exact multiplicity. It does not enumerate every separately renamed private copy. At \(P=1,053,170\) the strict cutoff is \(45P/16=2,962,040.625\).

| Layout | Repeated clauses | Passing draw masks | Largest repaired loss |
|---|---:|---|---:|
| Ordinary | 600,306,900 | 4, 8, 9 | 203,193 |
| Decorated | 789,877,500 | 0, 2, 6, 8, 9 | 175,614 |

All 26 repairs passed. The conditional samples test the disclosed structure and literal verifier. This finite count of passing seeds is not an estimate of the thermal probability. The simulation guarantee is for the sign interface. Recovering an XOR by sampling an ordinary, otherwise unrestricted physical input remains the missing operation.
