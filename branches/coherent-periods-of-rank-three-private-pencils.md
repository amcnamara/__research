# Recovering a live word from global periods of a private determinant

There is an explicit family of binary symmetric private pencils of update rank at most three for which one coherently evaluated anchor determinant returns global linear equations on the accepting word. A bounded-error quantum algorithm needs \(O(r)\) Fourier measurements for \(r\) unknown bits, including when every individual real Fourier amplitude is exponentially small. The verifier can have a unique full private completion or none. The local tables, measured coordinates and work required to prepare the phase are specified below. The result concerns pencils with a global period promise. The [rank-three encoding of arbitrary NAE](symmetric-private-equations-at-ranks-two-and-three.md) need not have this promise.

## One native anchor furnishes the phase

Let the two live registers \(u,v\) have \(r\) bits each. Take a Boolean function
\[
           p(u,v)=g(v+Au)
\]
with an unknown linear map \(A:\mathbb F_2^r\to\mathbb F_2^r\). Suppose for every nonzero \(d\) the disagreement fraction of \(g(z+d)\) and \(g(z)\) is at least \(\delta>0\). The evaluator for an anchor test is supplied as an explicit determinant or an affine branching matrix with its marked coordinates; the decoder is given neither \(A\) nor \(g\). A translation of \(p\) or addition of a constant to it changes none of the measured linear equations.

Fix a public \(u_*\ne0\). Include anchors \(a_j\in\mathbb F_2^{2r}\) with tests
\[
                 p(a_j+(u_*,v))=p(a_j).
\]
The word \(v=Au_*\) passes them all. For independent uniform anchors, the probability that some other \(v\) passes is at most \((2^r-1)(1-\delta)^k\) for \(k\) anchors. One may freely add a zero anchor in addition to the random anchors. For the decision and complete witness guarantee assume the anchor list separates the true translation from the others. The probability bound gives an explicit way to produce instances with this property. An additional efficiently checkable condition, for example a pin on a bit of \(v\), can accept or reject that unique word. This gives YES and NO instances using the same anchor blocks. The full native tests are always checked on the proposed word.

Evaluate a single anchor on unrestricted \(u,v\) in superposition, with the argument pins released for this diagnostic. Given the binary entries, reversible elimination computes its determinant, writes its sign as a phase and uncomputes all working registers. Apply Hadamards to the \(2r\) live bits. For the zero anchor, up to a common sign, the amplitude at \((\alpha,\beta)\) is
\[
 \mathbb E_{u,v}(-1)^{p(u,v)+\alpha\cdot u+\beta\cdot v}
               =[\,\alpha=A^\top\beta\,]\,\widehat{(-1)^g}(\beta).
\]
A nonzero anchor multiplies these amplitudes by a character and a constant sign. Every observed row therefore supplies \(\beta\cdot v=\alpha\cdot u_*\) for the true \(v\). For each nonzero \(d\) the probability of \(\beta\cdot d=1\) equals \(\Pr[g(z+d)\ne g(z)]\), by Fourier orthogonality applied to the translation autocorrelation. After \(T\) independent samples the probability of omitting a necessary direction is at most \((2^r-1)(1-\delta)^T\). With constant \(\delta\), \(O(r+\log(1/\eta))\) samples recover \(v\) with probability \(1-\eta\). One then sets the physical copy guards and solves for the private bits. The circuit has no rejection, state normalization by a rare count, or readout of a particular Fourier outcome. This is a scalar-output Fourier period algorithm with a disagreement condition. The original oracle separation for coherent binary periods is due to Simon. [Simon](https://doi.org/10.1137/S0097539796298637) · [Earlier readout with coherently retained private coins](quantum-readout-with-unerased-sampler-coins.md)

## Symmetric private equations with a fixed right side

An acyclic binary branching program has a strictly upper triangular adjacency matrix \(D(h)\), with affine linear forms in the live guard bits \(h\) as entries. Its source-to-target path sum is \(e_s^\top(I+D)^{-1}e_t\), since \(D\) is nilpotent. It can be read in one determinant
\[
            M(h)=\begin{pmatrix}I+D(h)&e_t\\ e_s^\top&c\end{pmatrix}.
\]
Its determinant is \(c+e_s^\top(I+D)^{-1}e_t\). Translating the edge labels by a public anchor and taking \(c=1+p(a_j)\) makes this bit one exactly when its anchor passes. Write \(b\) for the unit vector on the bottom coordinate. Eliminating the invertible top block shows \(M(h)y=b\) is inconsistent at determinant zero and has a unique solution at determinant one. The symmetric double with off-diagonal blocks \(M,M^\top\) and right side \((b,0)\) has the same zero-or-one completion property.

Put the doubled anchor matrices on the diagonal of one common private pencil. Introduce a separate occurrence guard for **each** use of a live bit in an upper-right entry of such a double, with the same guard used for the transposed entry. At that leaf the update to the doubled block is rank two. Connect all leaves of a common input coordinate, across every anchor, using a tree of auxiliary guards and scalar equations with coefficient \(1+g_i+g_j\) and right side one. A leaf has at most one equality edge. An internal guard needs at most three. For example attach the leaves individually to a path of internal guards, one leaf per path vertex; an endpoint can be the designated logical root of degree at most two, with room for one additional scalar pin. This gives update rank at most three, a common symmetric presentation, polynomial size and a fixed right side. On accepted inputs all copies and all private solutions are unique. One can add a separately verified Boolean test by the usual parsimonious circuit compilation and by continuing the copy trees with fresh occurrences. A single bit pin suffices for the stated YES/NO pair.

The query interface uses a named anchor block and the marked input groups of this construction. At a test input it sets the corresponding copies coherently by fanout and evaluates the block, or directly evaluates the block with those columns identified. The other anchors and the logical pins are used for full verification. None of these operations evaluate a general unrestricted free-guard face of a rank-three pencil.

## Explicit phases with diffuse outcomes

Identify \(r\)-bit words with the field \(K=\mathbb F_{2^r}\). For \(8\le t\le |K|\) take independent uniform coefficients in
\[
                 g(z)=\operatorname{Tr}_{K/\mathbb F_2}
                         \left(\sum_{j=0}^{t-1} c_j z^j\right).
\]
At \(t\) distinct field points polynomial interpolation gives independent uniform field values, and their traces are independent fair bits. Horner evaluation is an affine-edge branching program of width \(r+1\). Each layer multiplies an \(r\)-bit accumulator by the input field element, then adds a constant using one carried unit coordinate. Each entry of the multiplication matrix is a binary linear form in \(v+Au\). A linear final layer gives the trace. The explicit verifier can publish the resulting affine anchor matrices alone. Its size is polynomial in \(r,t,k\); the Fourier algorithm works on any equivalent evaluator satisfying the period promise.

Write \(N=2^r\). For each nonzero \(d\), choose the \(N/2\) disjoint pairs \(\{z,z+d\}\). Their disagreement indicators are four-wise independent fair bits. For \(m=N/2\) such indicators the fourth central moment of their sum is \((3m^2-2m)/16\). The probability of a disagreement fraction below \(1/4\) is at most \(48/m^2\), and a union bound over all \(d\ne0\) is \(O(1/N)\). Likewise for each \(\beta\) the signed Walsh coefficient has eighth moment at most \(105/N^4\). In the expanded eighth power only index tuples in which every point appears an even number of times contribute, and they are covered by the 105 pairings. With probability \(1-O(1/N)\) all coefficients simultaneously have magnitude at most \(N^{-1/4}\). Thus an exponentially small probability of **every** individual outcome coexists with a constant chance of separating every false candidate per global measurement. The finite controls check this escape identity exactly; the asymptotic amplitude bound uses the moment argument.

## What a scalar classical probe sees

For a uniform \(A\), a classical algorithm with access only to \(Q\le t\) values of \(p\) has probability at most
\[
                     2^{-r}+\binom Q2\,2^{-r}
\]
of outputting \(Au_*\) before conditioning the construction on the typical promises. For the proof run the algorithm against an independently lazy-sampled fair answer per distinct input, fixing its internal randomness. These trial queries are independent of \(A\). A pair with distinct first registers collides on the hidden value \(v+Au\) with probability \(2^{-r}\); two different inputs with the same first register cannot collide. Up to the first collision the real transcript can be coupled to the trial transcript by \(t\)-wise independence, adaptivity included. In the trial transcript even the guessed output is independent of the uniform \(Au_*\). The union bound proves the claim. Conditioning on an event of probability \(1-o(1)\) divides the upper bound by at most that event's probability. Applying this argument to a verifier comparison charges both scalar evaluations, and any disclosed anchor values used by a scalar-only algorithm must likewise be charged. Public anchor locations drawn independently of \(A,g\) require no such queries.

A truly random \(g\) gives the usual exponential birthday scale for scalar access. The succinct trace-polynomial family proves the displayed bound only through its chosen independence order \(t\); one can take \(t\) polynomial for any prespecified polynomial value-query budget. This does not lower-bound algorithms inspecting the explicit matrices, and the construction itself can expose classical shortcuts. In particular supplying the generation map \(A\) separately would immediately give the word. A uniform construction of informative periods from every isolated rank-three SAT pencil remains open.

The checker evaluates the branching determinant on every live input for \(r=3,4,5\), computes all Fourier amplitudes and every disagreement identity by integer sums, samples the resulting equations and verifies the recovered word against the anchors. On a full split anchor it checks all 434 guard update ranks, all 64 consistent copy patterns and one broken copy pattern against a 501-row symmetric private system with the fixed right side, including solvability at singular specializations. [Reproducer](../experiments/coherent_periods_of_rank_three_private_pencils.py)
