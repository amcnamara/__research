# Dual-channel decoding for an affine bank of two-bit ORs

Given a full-row-rank binary matrix \(H\) of size \(r\) by \(2m\) and a target \(b\), seek \(Hx=b\) with \(x_i\ne00\) in each of \(m\) disjoint two-bit blocks. Redundant consistent equations can be removed by elimination. An inconsistent affine system is immediately infeasible. This bank includes signed NAE by taking the two relative literal bits of every row and enforcing their joint affine image. A permitted output lifts by one affine solve. [Native encoding](gluing-affine-codes-using-terminal-periods.md)

Using decoded quantum interferometry, a coherent decoder for the **dual** \(D=\operatorname{im}H^\top\) gives a circuit whose every output satisfies the affine equations. Stability under changing one received symbol controls the chance of violating its OR, uniformly over the target \(b\). A classical independent-transversal algorithm achieves at least the same certified loss on every bank. The circuit can nevertheless prepare a distribution concentrated on exact solutions of an explicit positive-rate family where directly postselecting the syndrome is exponentially expensive. [Jordan et al., decoded quantum interferometry](https://doi.org/10.1038/s41586-025-09527-5) · [Related retained-residual circuit on signed blocks](retaining-fourier-residuals-on-signed-blocks.md) · [Earlier native incidence decoder](native-fourier-decoding.md)

## Preparing the affine word

Write \(c(s)=H^\top s\). Use a polynomial-time classical decoder \(d(y)\) with values in \(\mathbb F_2^r\) satisfying
\[
d(y+c(s))=d(y)+s
\]
on the entire ambient cube. For example, choosing a canonical representative of each error coset gives this covariance. An efficient decoder performing nearest-word search on a special family can break ties by the *residual*. Define real normalized amplitudes
\[
\alpha(0)=\frac{3}{2\sqrt3},\qquad
\alpha(1)=\alpha(2)=\alpha(3)=-\frac1{2\sqrt3},
\qquad A(e)=\prod_i\alpha(e_i).
\]
They are the unitary Walsh transform of a flat amplitude on the three allowed symbols. The associated independent errors \(E_i\) have probabilities \(3/4,1/12,1/12,1/12\). One may prepare the flat three-symbol state by repeatedly preparing two fair qubits and measuring the single allowed/forbidden flag. Preparing each local state separately takes \(4/3\) trials on average. A logarithmic cutoff per factor gives any specified inverse-polynomial failure probability by increasing its constant.

Prepare the uniform sum over \(s\) with phase \((-1)^{s\cdot b}\) and an independent amplitude \(A(e)\). Add \(c(s)\) to the error register, yielding \(y=e+c(s)\). Then add \(d(y)\) into the first register by a reversible computation, uncomputing its workspace. The resulting first register is \(R=s+d(y)=d(e)\). Keep it. Apply Hadamards to every bit of \(y\) and measure \(x\). For fixed \(R,y\), the unique original label is \(s=R+d(y)\). Translating \(y\) by \(c(t)\) changes \(s\) by \(t\), preserving \(e\) and multiplying the amplitude by \((-1)^{t\cdot b}\). Its Walsh transform is therefore supported on \(Hx=b\) for every \(R\).

Let
\[
I_i=\Pr_{E_{-i}}\bigl[q\longmapsto d(E_{-i},q)\ \text{takes at least two values}\bigr].
\]
Then, for every \(b\),
\[
\Pr_b[x_i=00]\le I_i,\qquad
\Pr_b[\text{all ORs pass}]\ge1-\sum_i I_i.
\]
To compute the first probability, apply Walsh on the two bits of site \(i\) and trace out all other bits. For fixed \(R,y_{-i}\) on a stable four-point slice, the contributing \(s=R+d(y)\) stays constant. All outside amplitudes factor out and the four local amplitudes sum to zero. On an unstable slice, the squared amplitude of its zero output is at most the entire slice probability, by Cauchy–Schwarz. Translation of the outside slice by \(c(s)_{-i}\) preserves instability, since its inside translation just permutes four symbols and the decoder labels translate together. Thus its total premeasurement probability is exactly \(I_i\) under the stated noise law. If \(\epsilon=\Pr[d(E)\ne0]\), then \(I_i\le12\epsilon\) because at least one input on each unstable slice decodes away from zero. For a rejection threshold \(gm>0\), the probability of fewer than \(gm\) failed ORs is at least \(1-\sum I_i/(gm)\).

Averaging over a uniform target gives a converse for this same statistic. The target phases cancel all terms from two different original labels \(s\ne s'\). On a fixed noisy outside word, partition the four symbols by their decoded label. Let \(u\) be the number of the three nonzero symbols outside the class of zero, and \(n_j\) the sizes of the other nonempty classes. The conditional contribution to the average zero probability is \((u^2+\sum_j n_j^2)/48\), from squaring the signed sums within classes. It vanishes for \(u=0\) and lies between \(1/24\) and \(3/8\) for \(u>0\). Consequently \(I_i/24\le\mathbb E_b\Pr_b[x_i=00]\le3I_i/8\). The average includes infeasible targets when they exist.

## Deterministic extraction from the same stability guarantee

Let \(S\) be any subset of sites, and \(k_S=\dim\{w\in D:\operatorname{supp}(w)\subseteq S\}\). Put \(\gamma=\frac12\log_2 3\). The four-symbol additive noise has entropy \(h=2-\gamma\) and channel capacity \(\gamma\) bits per use. For every decoder above,
\[
k_S\le \gamma|S|+h\sum_{i\in S} I_i. \tag{1}
\]
Indeed send a uniform label \(U\) of the shortened subcode and observe \(Y=c(U)+E\). Since its coordinates outside \(S\) equal the independent noise there, the mutual information about \(U\) is at most \(\gamma|S|\). Conditional on \(Y\), the residual \(d(E)=d(Y)+U\) determines \(U\). Hence the remaining entropy is at most \(H(d(E)\mid E_{-S})\). For independent coordinates,
\[
H(d(E)\mid E_{-S})\le \sum_{i\in S} H(d(E)\mid E_{-i}).
\]
For a proof, expand the mutual information of \(d(E)\) with \(E_S\) given \(E_{-S}\) in any site order. In each term, additionally conditioning on the later independent site noises can only increase the information about the current site. When all other sites are fixed, the decoder output is constant on a stable slice and otherwise has entropy at most \(h\). This proves (1).

The two coordinate forms of each site, restricted to \(\ker H\), form a pair in a represented binary matroid. The rank of the forms on \(S\) is \(2|S|-k_S\) by orthogonality. By the independent-transversal theorem and polynomial-time matroid intersection one can choose one independent form at each of \(m-\Delta\) distinct sites, where
\[
\Delta=\max_S(k_S-|S|).
\]
On \(Hx=b\) assign every chosen coordinate the value one by linear algebra. At most \(\Delta\) ORs can then fail. In particular
\[
\Delta \le\sum_i\max\{0,hI_i-(1-\gamma)\}\le\sum_i I_i.
\]
The last inequality uses \(0\le I_i\le1\) and \(h=2-\gamma\). If every \(I_i\le(1-\gamma)/h\), this method satisfies *all* ORs for every target. The algorithm only needs \(H,b\). It can compute \(\Delta\) and the word even when no decoder or influence estimates are supplied. This compares the certified thresholds. Further interference on unstable slices can improve the circuit's actual loss. [Independent-transversal theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf) · [Use in native search](native-fourier-decoding.md)

For the relative-pair representation of a proper signed NAE formula with \(n\) used variables and \(\ell\) connected components, \(\dim\ker H=n-\ell\). Indeed a vertex-sign toggle induces zero relative differences exactly when it is constant on each component. With \(S\) the whole bank, (1) forces
\[
\sum_i I_i\ \ge\ m-\frac{n-\ell}{2-\gamma}.
\]
This bound holds for every signing and on satisfiable formulas. If each variable has degree three, \(n=m\) and the bound exceeds \(0.171m\). At minimum degree four, \(n\le3m/4\) and the bound exceeds \(0.378m\), above the elementary random-word NAE loss \(m/4\). In this regime additional cancellation beyond the stable-slice certificate would be essential. The four monotone triples on four variables give a satisfiable cubic finite control with \(\sum I_i=181/54\) for residual-lex nearest decoding.

An efficient covariant decoder does exist on the native relative-pair image itself. Writing its affine parametrization as \(x=B^\top z+a\), we have \(D=\ker B\). For received \(y\), compute a minimum-block-weight \(e\) with \(Be=By\). Each nonzero pair label contributes its two incidence edges at a ternary row, so a minimum graph join gives exactly this minimum, with any deterministic tie rule depending only on \(By\). Solve \(c(d(y))=y+e\). This decoder is covariant on the full cube. The issue on general signed NAE is the probability of passing the ORs after interference. [Exact minimum-join dictionary](native-fourier-decoding.md)

## An explicit code with exponentially reliable quantum preparation

Let \(q=4^t,\ N=q,\ K=N/2\). The outer code evaluates polynomials of degree less than \(K\) on the \(N\) field points. Each symbol is expanded to \(Ct\) quaternary symbols, with \(C=32\). Choose \(C\) multipliers \(a_j\) in the field and concatenate the \(\mathbb F_4\)-coordinates of \(a_jz\) in a fixed basis. For a fixed \(z\ne0\), independent uniform multipliers give \(Ct\) independent uniform quaternary symbols. Hoeffding bounds the probability of weight below \(0.55Ct\) by \(\exp(-0.08Ct)\). Multiplying by \(4^t-1\) still gives less than one. Enumerating the \(q^C\) lists of multipliers and all nonzero inputs therefore finds a suitable inner code deterministically in polynomial time. A field representation can likewise be found by enumerating monic degree-\(t\) polynomials over the fixed base and testing irreducibility.

Decode each received inner word to a nearest symbol by enumerating all \(q\), breaking ties lexicographically by the error word. If fewer than \(0.275Ct\) symbols were corrupted, the inner answer is correct. The independent channel in the circuit exceeds this radius with probability at most \(\exp(-Ct/800)\), by Hoeffding about its mean \(Ct/4\). The outer code has distance \(N-K+1\). Use unique decoding through \(u=\lfloor(N-K)/2\rfloor\) errors, with interpolation through the first \(K\) positions as a fallback when no such codeword exists. This is translation covariant even off the correctable region. For completeness, solve for a monic locator \(E\) of degree \(u\) and polynomial \(Q\) of degree less than \(K+u\) with \(Q(j)=E(j)y_j\) at every point. If a nearby polynomial \(f\) exists, multiply its error locator by a monic factor to reach degree \(u\). On the \(N-u\ge K+u\) good positions, every solution then forces \(Q=Ef\) identically. Test divisibility, quotient degree and distance, and take the fallback on failure. Express the decoded outer message in the binary basis used for the rows of \(H\).

The independent inner blocks give outer error probability at most \(2^N\exp[-(Ct/800)(u+1)]\), which is \(\exp[-\Omega(m)]\) for all sufficiently large \(t\), where \(m=CtN\). The \(12m\epsilon\) bound proves the claimed probability of measuring an exact word, with no witness used to specify the code or the target. Here \(r=2tK=\Theta(m)\), and every nonzero dual word has block weight at least \(d_* =0.55Ct(N-K+1)=\Omega(m)\). If instead one samples independent uniform nonzero symbols \(X\), then for every \(b\)
\[
\Pr[HX=b]=2^{-r}\sum_s(-1)^{s\cdot b}(-1/3)^{\mathrm{wt}(H^\top s)}
\le 2^{-r}+3^{-d_*}.
\]
Thus simple syndrome postselection has exponential cost on the same family. Its efficient classical search follows from (1). The circuit's output probabilities need not be uniform among witnesses.

## A classical estimator for every output parity

For a query mask \(t\), set \(k=d(e)+d(e+t)\) and \(e'=e+t+c(k)\). Covariance gives \(d(e')=d(e)\), and the same \(k\) on \(e'\); hence the pairing \(e\mapsto e'\) is an involution. In a fixed residual, pairing the amplitudes at \(y,y+t\) in the Walsh characteristic shifts the original label by \(k\). Summing over the initial labels gives
\[
\mathbb E_b(-1)^{t\cdot x}=\sum_e (-1)^{b\cdot k}A(e)A(e').
\]
Sample \(e\) from \(|A|^2\) and return
\[
(-1)^{b\cdot k}\frac{2A(e)A(e')}{|A(e)|^2+|A(e')|^2}.
\]
Its magnitude is at most one, and pairing the contributions at \(e,e'\) gives the displayed mean, including fixed points. The common normalization cancels; the remaining numbers have \(O(m)\) bits. This estimates arbitrary parities with additive accuracy independent of their weight.

As a function of \(t\), the characteristic has normalized Walsh coefficients precisely \(\Pr_b[x=w]\). The classical Goldreich–Levin list algorithm with fresh bounded samples therefore lists all individual words of mass at least \(1/\operatorname{poly}(m)\) in randomized polynomial time, at any specified inverse-polynomial threshold. Check each word directly. The randomized oracle can be made sign-valued with the same mean using an independent coin at each call, or one can estimate queried means to inverse-polynomial accuracy. An efficient covariant decoder construction whose circuit finds an exact word with inverse-polynomial probability on **all uniquely satisfiable banks** would thus yield randomized classical search there. For a putative algorithm on all satisfiable banks one may first add affine isolation constraints to the word and apply this argument to the isolating outcomes. The usual pairwise-independent hashing lemma gives inverse-polynomial isolation probability using a random hash length, and verification suppresses false positives. The unrestricted native SAT reduction would then imply \(\mathrm{NP}=\mathrm{RP}\). The local stability theorem supplies no such decoder on arbitrary input. A large total success probability spread over exponentially many words alone gives no heavy individual word on the original bank. [List decoder and proof](one-relative-active-sign-of-an-isolated-native-word.md) · [Valiant–Vazirani isolation](https://doi.org/10.1016/0304-3975(86)90135-0)

## Reproduction

Run \(\texttt{python3 experiments/dual_channel_decoding_for_an_affine_bank_of_ors.py}\). The checker explicitly simulates the integer circuit amplitudes on four banks and every target. It compares all output parities with the paired classical estimator, every site loss with the slice bound, the postselection identity with exact word counts, and every shortened-code rank with (1). An independent search for a largest transversal checks the Hall deficit, including an infeasible target. A quaternary \([4,2]\) Reed–Solomon example with length-three repetition inners checks both decoders on every received word of their respective alphabets; the exact concatenated decoder error is \(115/1536\). [Exact finite control](../experiments/dual_channel_decoding_for_an_affine_bank_of_ors.py)
