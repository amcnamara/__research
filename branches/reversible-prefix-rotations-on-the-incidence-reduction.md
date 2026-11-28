# Reversible conditional preparation circuits can implement a logical Hadamard

On the complete bounded-occurrence incidence reduction, the two conditional reflections and their specified self-inverse preparations have exponentially small leakage from the passive low-weight region. A different implementation of the same two state preparations can implement ordinary quantum gates on every raw bit. The additional access is to the full reversible **prefix-rotation circuit** in either direction, with a specified free bit placed first in the order. One order for each possible first site suffices with efficiently computed diagonal phases between calls. Alternatively, one fixed order per half suffices if the permitted interleavings include ordinary coordinate swaps within each half, as in the previous low-subspace-preserving oracle model. This applies at the same common strong fixed compiler constants on YES and NO. [Conditional counts and preparations](two-conditional-updates-on-the-full-spin-reduction.md) · [Reflection bound and its domain](quantum-conditional-updates-from-the-passive-word.md)

## Expose a single rotation

Fix either half as exterior \(l\), choose site \(i\) first in the free half and order the remaining sites arbitrarily. Define the ideal circuit \(V=G_s\cdots G_1\), where \(G_j\) applies the real rotation
\[
 R(\theta)=\begin{pmatrix}\cos\theta&-\sin\theta\\
                             \sin\theta&\cos\theta\end{pmatrix},
 \qquad \sin^2\theta=\Pr_\pi(x_j=1\mid l,\text{earlier free bits}).
\]
Here \(j\) indexes the chosen order. Each gate changes its designated bit and leaves exterior and preceding bits intact. This specifies its action for both initial values of that bit. On a zero free register the product prepares the positive square-root conditional. Each prefix extension is counted by the deterministic relative approximation scheme on bounded residual components, including after reordering. This is the usual method of preparing a state by conditional rotations. [Grover and Rudolph](https://arxiv.org/abs/quant-ph/0208112)

Write \(D(z)=\operatorname{diag}(e^{iz},e^{-iz})\) on site \(i\). The angle \(z\) may depend on \(l\). Every gate after the first leaves \(i\) and \(l\) fixed, and hence commutes with \(D(z)\). On the **entire** raw register
\[
            V^\dagger D(z)V=G_1^\dagger D(z)G_1 .
\]
This identity holds for every superposition of the exterior and of the remaining free bits. In particular those other free bits disappear from this conjugation.

Let \(p=\Pr_\pi(x_i=1\mid l)\). There is an explicit input-independent constant \(\epsilon>0\) with \(\epsilon\le p\le1-\epsilon\). Conditional on every other microscopic coordinate, changing one raw bit affects at most \(b\) controlled edges. Their individual ratios are at most \(342/341\) in either direction. All other factors cancel. One can use \(\epsilon=1/(1+(342/341)^b)\) from the bounded occurrence and fixed compiler strengths. Averaging the one-site probability over unspecified coordinates preserves the interval at every frozen exterior. [Finite-energy calculation](heat-baths-preserving-the-incidence-errors.md)

## Implement the same gate on every exterior

Choose \(h=\lceil 1/\sqrt{\epsilon(1-\epsilon)}\rceil\), \(\beta=\pi/(4h)\), and \(t=2\sqrt{p(1-p)}\). Set \(\phi=\arcsin(\sin\beta/t)\). The argument is at most \(1/2\) by the choice of \(h\). The exposed conjugation has the matrix
\[
 G_1^\dagger D(\phi)G_1=
 \begin{pmatrix}
 z&-i\sin\beta\\-i\sin\beta&\overline z
 \end{pmatrix},\qquad
 z=\cos\phi+i(1-2p)\sin\phi .
\]
Thus \(|z|=\cos\beta\). Put \(\alpha=\arg z\), \(a=(-\alpha-\pi/2)/2\), \(d=(-\alpha+\pi/2)/2\). Direct multiplication gives
\[
        D(a)V^\dagger D(\phi)V D(d)= R(\beta)_i\otimes I .
\]
The phases on the two diagonal entries cancel since \(a+d=-\alpha\); the two off-diagonal entries become \(-\sin\beta\) and \(+\sin\beta\) since \(a-d=-\pi/2\). The result includes the same global phase on every exterior. Applying a Pauli \(Z_i\) first and then this product \(h\) times gives exactly \(H_i=R(\pi/4)Z_i\) in ideal arithmetic. Each use of \(D\) is diagonal in the raw computational basis, controlled by \(l\) alone in its choice of angle. The construction uses \(2h\) whole-circuit calls per Hadamard; \(h\) can be large as a function of fixed physical constants. Both \(T\) and controlled \(Z\) are ordinary diagonal gates. Conjugating controlled \(Z\) by target Hadamards yields CNOT, giving a universal gate set on the raw register. [Boykin et al.](https://arxiv.org/abs/quant-ph/9906054)

If only one order per half is provided, let \(j\) denote that half's first site. The argument has already synthesized \(H_j\otimes I\) independently of the values of every other site. To target \(i\) in the same half, apply the site swap \(S_{ij}\), the synthesized \(H_j\), and \(S_{ij}\) again. The result is \(H_i\). Each swap preserves both half weights exactly, and hence preserves the former low subspace with its complement. This requires no permutation symmetry of the physical law. Thus in the model allowing those interleavings, replacing the four small-leakage unitaries by the two ordinary fixed-order prefix circuits and their adjoints suffices for universality.

The dependence on one-site mixing has a matching elementary control. For a single bit with \(p=\epsilon\), each call to the ideal real loader or its inverse can increase the norm on \(\lvert1\rangle\) by at most \(\sqrt{\epsilon}\). Diagonal phases preserve it. Preparing \(H\lvert0\rangle\) to fixed small error needs \(\Omega(1/\sqrt\epsilon)\) calls in this one-bit model. The construction above has the same order as \(\epsilon\) decreases. This is a check on the dependence of this synthesis on the physical odds.

## Uniform implementation and implication

For \(s\) free sites and a circuit of \(G\) logical gates, take additive operator accuracy \(O(\eta/[hG(s+1)])\) for each elementary controlled rotation or diagonal phase, with a sufficiently small constant. Approximating both prefix masses relatively and normalizing gives this precision in \(p\) with polynomial work. The same finite-energy interval holds after any prefix is pinned, so \(p\mapsto\arcsin\sqrt p\) has bounded derivative at fixed strengths. Clamp numerical probabilities to this interval. The additional angles have bounded derivatives at those strengths since \(t\ge2\sqrt{\epsilon(1-\epsilon)}\), \(\sin\beta/t\le1/2\) and \(\Re z\ge\sqrt3/2\). Angle arithmetic and elementary gate synthesis use polynomially many bits and gates in the input size and inverse requested accuracy. Compute each angle reversibly from unaltered controls, apply the rotation, and uncompute its workspace before the next call. The resulting unitary acts on arbitrary raw input states with clean work registers at the call boundaries. Uniform per-control errors bound each gate's operator error by the maximum over its control blocks. A telescoping sum gives at most \(\eta\) error on the whole circuit. All overhead is polynomial for fixed strength and inverse-polynomial \(\eta\).

For example \(X_i=H_iZ_iH_i\) writes any known raw word from zero and can take a state completely outside the low-weight region. Efficient prefix counts gave the gate synthesis without knowing a passing word. A uniform algorithm in this larger model finding a passing word with inverse-polynomial probability on every YES would still imply SAT in BQP by running the constructed circuits and checking the clauses. With ordinary BQP workspace the converse uses a BQP SAT decision procedure and self-reduction to construct a witness, then writes it into the raw register. The external premise \(P=\mathrm{BQP}\) supplies no witness construction by itself. The shell result for the four previously specified reflections remains valid. The access used here includes the full action and adjoint of the reordered circuits on nonzero inputs. Access only to conditional samples or fresh-state preparation has different hypotheses. For one unchangeable order per half with only diagonal interleavings, the swap argument needs an additional operation. [Whole-register and mixing controls](../experiments/reversible_conditional_prefix_rotations.py)
