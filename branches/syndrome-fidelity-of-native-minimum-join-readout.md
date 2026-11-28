# A syndrome fidelity bound for the native minimum-join readout

The canonical minimum-join circuit with the fixed, positive three-word OR filter has exponentially small probability of producing any *individual* physical comparison word on every bounded-occurrence proper signed NAE instance with linearly many used sites. The bound holds for every covariant decoder with the same filter, including a decoder chosen using the target word. It applies on the original instance. A separate connected extension of any bounded-occurrence gap reduction makes even the chance of reaching its raw loss threshold exponentially small on every YES. Both conclusions follow from a quantity unchanged by coherent decoding, namely the distribution of the premeasurement noise syndrome. [Dual circuit and native minimum join](dual-channel-decoding-for-an-affine-bank-of-ors.md) · [Earlier bound for decoders of low nonlinear rank](how-many-nonlinear-directions-change-the-dual-decoder-readout.md)

## A bound on every projected atom

Let \(W=\mathbb F_2^{2m}\) be the two-bit error space, \(D=\operatorname{im}H^\top\), and \(V=W/D\). The output word lies in the affine space \(Hx=b\). The independent noise has amplitude \(A(e)=\prod_i\alpha(e_i)\), with \(\alpha(0)=3/\sqrt{12}\) and \(\alpha(q)=-1/\sqrt{12}\) at the other three symbols. Write
\[
P(p)=\sum_{e\in p}|A(e)|^2,\qquad p\in V.
\]
Choose a linear representative \(s(p)\) for each coset. Translations by \(D\) give the known target character on the pre-Walsh state. The normalized, character-weighted sum on \(s(p)+D\) therefore represents one quotient basis state. In this basis the joint premeasurement state is \(\sum_p|p\rangle|\xi_p\rangle\), where \(\|\xi_p\|^2=P(p)\). Indeed each noise word in \(p\) maps to its own residual \(d(e)\), and \(d\) bijects each coset with the label space by covariance. Summing the squares over these orthogonal residuals gives \(P(p)\). Output on the affine bank is an ordinary unitary Walsh measurement of \(V\), with a fixed affine identification of its characters. Equivalently choose one \(x_0\) with \(Hx_0=b\), absorbing its known signs into the \(\xi_p\), and label \(x-x_0\) by its character on \(V\). This argument also holds with mixed states by purification whenever the same diagonal syndrome law is retained.

For any subspace \(T\subseteq V\) and any prescribed character on \(T\), the projected output probability is at most
\[
M_T(P)=\frac1{|T|}\sum_{C\in V/T}\left(\sum_{p\in C}\sqrt{P(p)}\right)^2. \tag{1}
\]
Sum over the extensions of the prescribed character to \(V\). Orthogonality retains the coherences only within each coset \(C\), with its contribution \( |T|^{-1}\|\sum_{p\in C}\pm\xi_p\|^2\). The triangle inequality gives (1). For \(T=V\) this is the squared classical fidelity of \(P\) with uniform. In particular the bound depends on neither the target signs nor the decoder's computational resources. Arbitrary operations that transport mass between different syndromes do not have this invariance.

## Every bounded-degree native instance

For a proper clause \((u,v,w)\) the two label bits name one of the empty set or the three endpoint pairs \(uv,uw,vw\). Let \(B:W\to\mathbb F_2^n\) sum those endpoint sets. Then \(D=\ker B\) and \(V\simeq\operatorname{im}B\), the even site subsets on each connected component. A source sign change affects the affine target while preserving \(P\). At a used site \(v\) of degree \(d_v\), a single incident noisy label selects \(v\) with probability \(1/6\), so
\[
\mathbb E_P(-1)^{p_v}=(2/3)^{d_v}.
\]
Choose a set \(I\) of vertices no two of which lie in the same clause. These syndrome bits are independent under \(P\) since they read disjoint noise blocks. They are independent fair bits under a uniform syndrome since their pullbacks to \(W\) have nonempty, disjoint supports. Fidelity with uniform can only increase upon projecting to these bits, by Cauchy–Schwarz on each fiber. For a bit of bias \(\mu\), its squared fidelity with fair is \((1+\sqrt{1-\mu^2})/2\le\exp(-\mu^2/4)\). Consequently, for every single comparison word \(x\),
\[
\Pr_b[x]\le
\prod_{v\in I}\frac{1+\sqrt{1-(2/3)^{2d_v}}}{2}
\le\exp\!\left[-\frac{n(2/3)^{2D_{\max}}}{4(2D_{\max}+1)}\right] . \tag{2}
\]
For the second bound take a greedy independent set in the site graph of maximum degree \(2D_{\max}\), with \(n\) counting only used sites. A union bound applies to arbitrary sets of comparison words. At fixed degree the output has exponentially small chance of finding a perfect comparison assignment on every input with only \(\exp(o(n))\) such assignments, including an isolated relative witness. The same numerical bounds (1) and (2) apply if the three allowed amplitudes of *every* clause have arbitrary real signs and magnitude \(1/\sqrt3\). For each nonzero local truth shift exactly two ordered terms survive in the autocorrelation. Their product with its reverse gives \(\pm2/3\), so every selected site retains precisely the same absolute bias and independence. Evaluating the bound in (1) uses the syndrome law of the chosen signs. The native comparison encoding identifies componentwise raw complementation. Inputs with exponentially many perfect or near-perfect words require a separate count or bound.

## A connected extension that suppresses the original loss threshold

A five-site gadget has the nine **unsigned, distinct** triples on its sites other than \(ABC\), where the other two sites are \(D,E\). In every two-coloring some color has at least three sites. Its sole possible monochromatic triple is the omitted \(ABC\); a fourth site of that color would produce another. Thus the unique passing relative word puts \(A,B,C\) together and \(D,E\) opposite. Either choice of a single attachment spin extends perfectly.

Write \(P_g\) for its noise syndrome distribution on the sixteen even site subsets. Let \(\lambda=(\sum_p\sqrt{P_g(p)})^2/16\). A vertex among \(A,B,C\) has degree five. Projecting to its syndrome bit as in (2) gives \(\lambda\le1-\delta\) for \(\delta=(2/3)^{10}/4\). The parameters here concern the fixed quantum resource. They use no output independence.

Given a native signed NAE source with \(m\ge1\) raw clauses and positive NO budget at most \(m/4\), append \(L=128m\) gadgets. Share one gadget site with the existing source, then attach each successive gadget at one fresh site of its predecessor, using distinct incoming and outgoing sites in each copy. If the source is connected so is the result. Unused attachment sites are fresh and all degrees are bounded by \(\max(D_{\max}+6,12)\). All new clauses have three distinct sites and the new scopes are pairwise distinct. Any word on the original sites extends with zero added loss by orienting successive gadgets. Restriction cannot increase loss on the original clauses. The minimum raw *count* is preserved exactly, so the NO fraction loses only the stated constant factor \(1+9\cdot128\).

On extending a connected incidence graph at one common site, the even-syndrome spaces of its two pieces span a direct sum inside the global site space. Their only possible shared support is the common singleton, which cannot have even parity. This reasoning also applies to attachment at a site of one of several components. The induced product noise syndromes are therefore independent **in these direct-sum coordinates**. For any subset \(S\) of gadgets let \(T\) be the sum of their full syndrome factors. The event that all gadgets of \(S\) pass prescribes exactly one character on \(T\), even when the decoder couples all the gadgets and the source. In (1) the remaining factors sum to one and the selected factors contribute \(\lambda^{|S|}\).

Let \(Z_i\) indicate that gadget \(i\) passes every clause. For \(t>0\), expand \(\prod_i(1+(e^t-1)Z_i)\). The preceding joint bounds give
\[
\mathbb E e^{t\sum_i Z_i}\le(1-\lambda+\lambda e^t)^L.
\]
Every imperfect gadget incurs at least one raw failure. Output loss at most \(m/4\) therefore requires passing at least the fraction \(1-1/512\) of the gadgets. Since \(\delta>1/512\), the ordinary exponential Markov bound optimized in \(t\) gives probability at most
\[
\exp[-L\,D_{\rm KL}(\operatorname{Bern}(1-1/512)\,\|\,\operatorname{Bern}(1-\delta))]=\exp[-\Omega(m)].
\]
This includes every YES and every choice of covariant decoder for the fixed filter. With arbitrary real signs on the allowed amplitudes, each gadget may have a different fidelity, but the same bound with \(1-\delta\) holds for every one. The added blocks are efficiently removable when the construction is given. Finding a low-loss word of the old unrestricted source remains the original problem.

## A phase choice removing the syndrome obstruction

The three allowed local truth symbols can be given relative phases \(1,1,i\) while retaining equal magnitudes and the same forbidden symbol. For a nonzero cut \(u\) on a clause, the characteristic of its Fourier-noise probability is the autocorrelation of the truth amplitude at \(u\). Exactly one unordered pair of allowed symbols differs by \(u\). Its contribution with its reverse equals \(2/3\) times the cosine of their phase difference. Thus two nonzero cut directions have zero characteristic, and the third has characteristic \(2/3\). Choosing which allowed symbol has phase \(i\) can realize any choice of the surviving direction.

The locally surviving cuts, including zero, are precisely the cuts in which a designated pair of the three raw vertices is monochromatic. Choose one pair in each clause. If the chosen edges span every original connected component, only componentwise constant raw cuts survive on all clauses. The independent product then has zero characteristic on every *nontrivial* character of the quotient syndrome \(V\). Its syndrome law is exactly uniform, and (1) gives one for every projection. The appropriate choice is computable by graphic and partition matroid intersection on the three edges per clause, with success exactly when a spanning forest can use distinct clause colors; clauses unused by this forest may choose any edge. The nine-test rigid gadget admits such a forest. This changes the resource used in (2). It supplies neither an accepted word nor a universal decoder for the changed resource.

## Reproduction

Run \(\texttt{python3 experiments/syndrome_fidelity_of_native_minimum_join_readout.py}\). The nine-test gadget has exact native minimum-join success \(18665/209952\) on its unique relative word for the implemented minimum-cardinality, residual-lex tie rule. Its squared syndrome fidelity is about \(0.982958852\). The phase construction gives sixteen exactly equal syndrome masses. On two three-clause gadgets sharing a site the checker verifies the projected inequalities against the exact Fourier output of both a canonical minimum join and an intentionally coupled decoder. [Checker](../experiments/syndrome_fidelity_of_native_minimum_join_readout.py)
