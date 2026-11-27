# Constructing native words from syndrome phases

Consider the [retained-residual circuit](retaining-fourier-residuals-on-signed-blocks.md) with site-by-block incidence matrix \(A\) over the binary field. Three properties distinguish an efficiently scored quantum proposal from an efficient direct classical word constructor.

* At fair input amplitudes, on every instance whose preferred parities are inconsistent, a change of decoder in **one fixed kernel direction** can implement the Fourier spectrum of any efficiently evaluable Boolean phase on the reachable syndromes. This holds on the original signed input.
* For explicitly given cubic phases at fair amplitudes, all native logarithmic-order marginals are deterministically evaluable. A uniform construction attaining a below-budget word with inverse-polynomial probability and fixed slack on every YES would give P=NP.
* For independent input qubits with arbitrary biases, a decoder given by polynomially many affine pieces admits a direct deterministic word extractor on the **same native instance** under this success guarantee. The number of parity equations defining each piece can be large. The proof uses domination of events and the independence of the classical generator's seeds.

## A single kernel direction controls the whole phase

Write \(S=\operatorname{im} A\), \(K=\ker A\), and fix a linear section \(T:S\to\mathbb F_2^m\) with \(ATs=s\). At fair independent input amplitudes with phase \((-1)^{v\cdot z}\), take any exact section \(D\), possibly nonlinear. Changing coordinates from \(z\) to \((s,r)=(Az,z+D(Az))\) is then a bijection to \(S\times K\). The pre-Hadamard state factors as
\[
    |S|^{-1/2}\sum_{s\in S}(-1)^{v\cdot D(s)}|s\rangle
       \ \otimes\ |K|^{-1/2}\sum_{r\in K}(-1)^{v\cdot r}|r\rangle .
\]
Gaussian elimination either gives a word \(x\) with \(A^Tx=v\) or gives \(k\in K\) with \(v\cdot k=1\). In the former case the [all-word tracking estimate](high-girth-near-parity-moments.md) gives raw loss at most \(\alpha\). In the latter case, given any Boolean function \(f\) on \(S\), set
\[
       D_f(s)=Ts+[f(s)+v\cdot Ts]k .
\]
It is an exact section and \(v\cdot D_f(s)=f(s)\). Thus the measured word restricts to a character distributed as \(|\widehat{(-1)^f}|^2\) on the dual of \(S\), and is uniform over extensions of that character to the site coordinates. Both the chosen kernel vector and the section are efficiently obtained on **every** unresolved input. The variable computational resource in this construction is the function \(f\). In particular, a rank-one range for the nonlinear correction does not imply an affine or stabilizer output. The circuit realizes an arbitrary classical phase oracle on this syndrome space.

For \(u\in S\) the word moment is \(\mathbb E_{s\in S}(-1)^{f(s)+f(s+u)}\); for \(u\notin S\) it is zero. If \(f\) is explicitly printed as a Boolean polynomial of degree at most three in linear coordinates on \(S\), every nonzero-direction formula is a binary quadratic Gauss sum. It can be computed exactly in polynomial time. For example, for a quadratic containing a term \(xy\) write it as \(xy+xL+yM+R\) in those two variables. Averaging them gives the factor \(\tfrac12(-1)^{LM}\) times \((-1)^R\), with \(L,M\) affine in the remaining variables. Iterate; an affine remainder has mean zero unless it is constant. This needs polynomial coefficient arithmetic and linear bit precision in the answer. The character expansion of any logarithmic-size marginal has polynomially many terms. The deterministic [native walk transfer](verifier-walk-marginals.md) now applies even if only an inverse-polynomial portion of the Fourier output improves the raw threshold by fixed slack. This proves the cubic-phase implication. There is no known choice of those cubic coefficients with that guarantee on every YES. Quadratic Gauss computation and weak simulation for this circuit type have established precedents. [Bremner, Montanaro and Shepherd on degree-three IQP amplitudes](https://arxiv.org/abs/1504.07999)

## Direct word extraction with an affine partition

The decoder may now be inexact and the input may have any product amplitude \(a(z)=\prod_i a_i(z_i)\), including arbitrary known local phases. Suppose an explicit list of \(L\) affine syndrome cells partitions \(S\). On cell \(j\) the decoder agrees with an efficiently printed affine rule \(D_j(s)=C_js+d_j\). Each cell is described by independent equations on \(S\); general defining equations can first be reduced by elimination. Include branches of probability zero if desired. A listed parity decision tree with polynomially many leaves is one example.

For each leaf expand its indicator by averaging signed Walsh characters of its defining equations. In a term with character \(\lambda\), the scalar offset contributes only a constant phase and the character on \(Az\) contributes a product of one-bit phases. The remaining *unrestricted* embedding is affine with injective linear part
\[
              T_j z=(Az,\ z+C_j Az).
\]
Sum these terms with their coefficients to recover the original pre-Hadamard state, exactly once for each input string. Apply Hadamards also to the residual register; discarding its outcomes keeps the native law. A single unrestricted term is a normalized pure state. It has an explicit joint classical output sampler:

1. Sample the character of the leaf equations uniformly, using independent fair coefficient bits.
2. Sample independent edge bits \(b_i\) from the Walsh probabilities of \(a_i\).
3. Output a uniform site-and-residual label \(w\) solving \(T_j^T w=b+A^T\lambda\), where \(b\) denotes the original unshifted sample. Gaussian elimination gives an affine right inverse and a kernel basis. Retain the site part.

To see the law, the joint amplitude at \(w\) is its affine-offset phase times the Fourier transform of the shifted input at \(T_j^Tw\), divided by the square root of the fiber size. Injectivity gives equal nonempty fibers for every edge label. No leaf conditioning or division by a small syndrome probability is used.

Let \(Q\) be the intended quantum word law and let \(P\) mix these samplers with a **uniform choice of leaf**. Pointwise on joint measurement outcomes,
\[
                         Q(w)\le L^2 P(w).
\]
Indeed each leaf's character coefficients have total absolute value one regardless of codimension. Weighted Cauchy–Schwarz on the sum of amplitudes proves the displayed inequality; summing out residuals preserves it. For a list covering all except input probability \(\delta\), the omitted component has squared norm \(\delta\) by injectivity of the original encoding. For any event of intended probability \(p\), the mixture then assigns it probability at least \((\max\{0,\sqrt p-\sqrt\delta\})^2/L^2\).

Conditional on its leaf, the sampler outputs an affine function of **independent** biased and unbiased bits. Thus after fixing any prefix of these generating bits, each signed character mean is still an explicitly signed product of known biases. This gives all conditional native marginal atoms on \(O(\log n)\) sites by Walsh inversion. If \(L\) is polynomial and \(Q\) beats the NO threshold \(\gamma\) by fixed slack with inverse-polynomial probability, some listed generator has that guarantee with polynomially reduced probability. Enumerate the list and compute the expected all-pass walk statistic for each generator. Use the [walk bound and threshold](verifier-walk-marginals.md#recovering-a-word-on-the-same-native-instance) with the reduced probability guarantee. In the best generator, fix its independent seed bits one at a time to keep their conditional expected statistic above the cutoff for every word of loss at least \(\gamma\). This constructs and verifies a word of native loss strictly below \(\gamma\) on this same instance, also when the biased bits produce exponentially small complete seed probabilities. Polynomially accurate deterministic estimates of the individual biases suffice: their effect on each product is at most the sum of their individual errors, and there are polynomially many terms and decisions. Equivalently use explicit rational independent biases approximating the proposal to smaller total variation than its inverse-polynomial success margin. A uniform construction under these conditions gives P=NP unconditionally. The method does not require an efficient exact sampler for the full quantum output.

There is a second direct-word case at fair amplitudes. Suppose the phase \(f\) is quadratic on each of polynomially many explicitly specified affine cells. On a cell the normalized pre-Hadamard state is uniform on an affine subspace with quadratic phase. Its Fourier law is uniform on an affine subspace as well. In subspace coordinates, shifts in the radical of the quadratic polar form have constant derivatives and impose affine equations on the Fourier labels. The other shifts have zero mean derivative. These character moments specify precisely the uniform solution law to the equations, including free ambient extensions. The restricted states have coefficients \(\sqrt{p_j}\) where \(p_j\) is the uniform input mass of each cell. Cauchy–Schwarz bounds every event probability by \(L\) times its probability in the mixture with weights \(p_j\). The seed-fixing argument again extracts a native word. For instance, a printed representation of the cubic part as \(\sum_{a=1}^k l_a q_a\), with \(l_a\) linear and \(q_a\) quadratic, gives at most \(2^k\) such cells by fixing those linear forms. This gives direct polynomial extraction at \(k=O(\log n)\), even when the whole phase polynomial contains many cubic monomials.

[Finite phase, dominance and word controls](../experiments/word_extraction_from_syndrome_phases.py)
