# Deciding perfect quantum play and finite attainment

December 15, 2026. Family 885. Working proof for `deciding-perfect-rank-one-games-with-and-without-finite-attainment`.

## Two decisions

Let $P,Q$ be unit vectors on $ABR$ and $A'B'R$. Only the referee holds $R$. In the rank-one game, the players receive $A,B$ of $P$, act separately with arbitrary prior entanglement and send back $A',B'$. They win on the projection onto $Q$ including $R$. Unused local outputs can be discarded. Use **finite** for a perfect strategy with finite prior and **limit** for supremum one over such strategies. Dimensions can differ between input and output, with local zero padding.

Both decisions are in **deterministic polynomial time** on explicit rational complex vectors, allowing normalization of each by its own length. Here and below the bit count includes the full lists of amplitudes or matrix entries.

* **Limit** is equivalent to two separate one-way values being one. In the first game only Alice may send a message to Bob. In the second only Bob may send a message to Alice. It is also equivalent to one perfect bipartite no-signalling channel on the quantum inputs and outputs. Approaching one is possible while returning the entire shared state in vector norm.
* **Finite** is equivalent to product isometries, up to local padding, carrying $`P\otimes \mathrm{pur}(Q_A)`$ to $`Q\otimes\mathrm{pur}(P_A)`$. Here $`P_A,Q_A`$ denote the respective Alice densities, including the prime on the output implicitly. The purifications are bipartite auxiliary pairs, independent of $R$. Thus when a finite perfect strategy exists, prior Schmidt rank $`\mathrm{rank}(Q_A)`$ suffices. One may also use Bob's rank bound.
* For an explicit Hermitian **quantum XOR** matrix $M$ of trace norm at most one over $`\mathbb Q(i)`$, both decisions at **bias** one are in deterministic polynomial time as well. A finite perfect strategy exists exactly when unentangled Hermitian signs already work. A commuting perfect strategy exists exactly in the limit case. The two tests can disagree.

These are exact tests at the endpoint. The algorithm makes no comparison with an arbitrary value threshold. Its input size can be exponential in a circuit description. The [dimension-independent near-one estimates](near-perfect-quantum-xor-games-from-two-matrix-bounds.md) and [unentangled rounding](alternating-matrix-words-give-local-signs-near-unit-bias.md) are unnecessary here.

## The two directed problems

Grant the game conventions and norm identities of [Cooney, Junge, Palazuelos and Pérez-García, v2, May 5, 2013, Theorem 3.2](https://arxiv.org/pdf/1112.3563v2#page=17). Work directly with the states. A one-way protocol with Alice sending has an output marginal on $A'R$ of the form

```math
 (\mathcal E\otimes\mathrm{id}_R)(P_{AR})=Q_{A'R}.\qquad(1)
```

Here equality is for perfect play. The local input of any shared pair is a fixed density independent of $P$. Bob's operations have no effect on this marginal. Even with only a sequence approaching one, the final density converges to the target since the test is pure. Compactness of channels from $A$ to $A'$ gives an exact channel in (1). Conversely dilate that channel to an isometry $`X:A\to A'E`$. Bob, given $E$, can change one purification of $`Q_{A'R}`$ into the specified one by acting on $EB$, with a fixed clean remainder. The reverse direction gives a separate channel from $B$ to $B'$.

A no-signalling channel means a joint channel whose local reductions factor through the respective local partial traces, as maps. It therefore implies both marginal conditions, even holding the reference. Conversely a limit of finite local protocols has such a channel by compactness on the displayed input and output spaces. We next derive the local protocols from the two marginal conditions.

By data processing both $I(R:A)$ and $I(R:B)$ can only decrease between the displayed states. Their sum is twice the entropy of the unchanged $R$ on each pure state. Both are preserved. In the state after $X$, therefore,

```math
 I(R:E\mid A')=I(R:A'E)-I(R:A')=0.
```

Apply [Hayden, Jozsa, Petz and Winter, v2, August 22, 2003, Theorem 6](https://arxiv.org/pdf/quant-ph/0304007v2#page=4), the established equality theorem for strong subadditivity. Ignoring null directions, the before and after marginals on Alice and the referee have a common form up to local isometries,

```math
 \bigoplus_j p_j D^j_{L_jR}\otimes \alpha_j,
 \qquad
 \bigoplus_j p_j D^j_{L_jR}\otimes \beta_j . \qquad(2)
```

Indeed $A'$ splits as a direct sum of $`L_j\otimes K_j`$. The first display in (2) is on $A'ER$ with $`\alpha_j`$ on $`K_j E`$. The second traces out $E$. The local factors may have different ranks. No assumption on coherent access to an externally given label is needed.

Conversely, purify (2) with an orthogonal copy of $j$ at Bob, identical purifications of $`D^j`$ and arbitrary purifications of the last factors. These are the actual pure states up to isometries of the purifying party and the displayed local changes of basis. On both sides the label is now available coherently. Use [van Dam and Hayden, January 10, 2002, pp. 1–2](https://arxiv.org/pdf/quant-ph/0201041#page=2) with one sufficiently large finite pair. Their universal Schmidt vector lets local permutations prepare any of these finitely many auxiliary purifications and return the pair to arbitrarily small vector error. Undo preparation of the old purification, then prepare the new one, controlled by $j$. Errors add within each block and squared errors average across the labels. All additional registers can be compared against a specified clean output. The changes on the occupied subspaces extend to local unitaries after padding. This proves limit play, including return. The use of embezzlement for a single zero-information transfer is also recorded by [Anshu et al., v2, October 12, 2023, Section 1.2](https://arxiv.org/pdf/2104.08753v2#page=4).

This argument also gives a test for ordinary statistical equivalence. In (2) either side can replace its last density locally by the other, with $R$ unchanged. Thus it suffices to compare the two marginals on **one** side for interconversion by channels in both directions. Such interconversion gives (1) and equality in data processing on Alice, which was the only further input to the equality theorem.

## An exact rational test for the limit

Write $`P=\sum_i |P_i\rangle |i\rangle_R`$, identifying bipartite vectors with rectangular matrices in fixed bases. Put

```math
 C_{ij}=P_iP_j^*,\qquad \rho=\sum_i C_{ii}.
```

These matrices are precisely the reference blocks of $`P_{AR}`$ and its Alice marginal. Use $`D_{ij},\sigma`$ for $Q$. Work first on the respective supports. All the blocks vanish off support, as follows from positivity or their displayed factorizations. Define

```math
 E_{ij}=\rho^{-1/2}C_{ij}\rho^{-1/2},
 \qquad E_{ij,k}=\rho^k E_{ij}\rho^{-k}\quad(k\in\mathbb Z).
```

Use $`F_{ij,k}`$ on the other side. Test all words on this shared alphabet by

```math
 \mathrm{Tr}\big(\rho\, w(E)\big)=\mathrm{Tr}\big(\sigma\,w(F)\big).
 \qquad (3)
```

These are weighted traces. In (2) the normalized generators and every conjugate are identical on the left factors and identity on the auxiliary factors. Taking a weighted trace contributes the scalar one from each normalized auxiliary density. Thus (3) is necessary.

For sufficiency let $`\mathcal A`$ and $`\mathcal B`$ be the unital generated algebras. Taking adjoints exchanges $`(i,j,k)`$ with $`(j,i,-k)`$. The tests on products $`p^*p`$ of polynomials and faithfulness of the densities show that the two kernels of evaluation agree. So the generator correspondence is a unital star isomorphism preserving the states $`\mathrm{Tr}(\rho\,\cdot)`$ and $`\mathrm{Tr}(\sigma\,\cdot)`$.

Here is why this suffices even when the simple matrix blocks have different multiplicities. In a representation
$`\mathcal A=\bigoplus_j \mathcal L(L_j)\otimes I_{K_j}`$, conjugation by $`\rho^{it}`$ preserves the algebra for every real $t$. Indeed conjugation by $\rho$ acts diagonally in matrix units in an eigenbasis, with positive eigenvalue ratios. Interpolating on these finitely many ratios expresses the imaginary power of conjugation as a polynomial in conjugation. Differentiating at zero gives $`[\log\rho,\mathcal A]\subset\mathcal A`$. Applying this to the central block projectors first shows that $`\log\rho`$ is block diagonal, since a commutator with a block projector has only off-diagonal blocks. In each block expand $`\log\rho`$ on a Hermitian basis of the right factor starting with identity. Every coefficient of a nonidentity basis element must commute with the full left matrix algebra, hence is scalar. Exponentiating proves

```math
 \rho=\bigoplus_j h_j\otimes\alpha_j,
 \qquad h_j\gt0,\quad \mathrm{Tr}\,\alpha_j=1 .
```

Identify the abstract simple factors for $`\mathcal B`$ by the isomorphism. Their matrix sizes agree and the identifications are unitary, as one sees by transporting matrix units. Preservation of the weighted trace fixes every $`h_j`$ by testing all left matrix units. Consequently $`\sigma=\bigoplus_j h_j\otimes\beta_j`$ on the second representation. The unrotated $`E_{ij}`$ and $`F_{ij}`$ agree on those same left factors. Multiplying on both sides by the respective square roots to restore the original reference blocks gives (2) with $`p_j=\mathrm{Tr}\,h_j`$. The common left-reference blocks are positive because they are partial traces of positive blocks. This proves sufficiency.

For computation simultaneously conjugate every generator by $`\rho^{1/2}`$ on the first side, and correspondingly by $`\sigma^{1/2}`$ on the second. The weighted traces are unchanged. The first side now starts from $`C_{ij}\rho^+`$ and uses iterates of $`Z\mapsto \rho Z\rho^+`$, with $+$ the inverse on support and zero elsewhere. These are rational operations, including in singular cases. For instance, if $V$ is a basis of density columns, the support projector is $`H=V(V^*V)^{-1}V^*`$ and $`\rho^+=(\rho+I-H)^{-1}H`$.

Take the **paired** span of the two sets of starting blocks, keeping the two entries of each letter together. Add forward iterates until invariant. The map is invertible on supported pairs. On a finite-dimensional invariant subspace its image has the same dimension, so this captures negative powers too. Now generate the unital algebra of pairs by multiplying a retained basis of words on the right by each retained generator, starting at the pair of support projectors. Test equality of the two weighted traces on a basis. No numerical diagonalization, logarithms, or comparison of small eigenvalue gaps enter this test.

## The finite test

Let $`u_w,v_w`$ denote **ordinary** traces of the word $w$ in $`C_{ij},D_{ij}`$, without normalization of the blocks by a marginal. For a word of length $`k\ge1`$ the test is

```math
 u_w\,\mathrm{Tr}(\sigma^k)
   =v_w\,\mathrm{Tr}(\rho^k).\qquad(4)
```

Purify all finite resources and local operations by keeping local environments. A pure perfect marginal forces a product of that target and a pure bipartite remainder. Thus local isometries carry $`P\otimes\theta`$ to $`Q\otimes\eta`$ for finite pure pairs. If $a,b$ are the Alice densities of these pairs, taking reference blocks shows

```math
 u_w\,\mathrm{Tr}(a^k)=v_w\,\mathrm{Tr}(b^k).
```

Isometric embeddings preserve the traces at positive lengths. Sum over the words consisting of $k$ arbitrary diagonal letters. This also gives $`\mathrm{Tr}(\rho^k)\mathrm{Tr}(a^k)=\mathrm{Tr}(\sigma^k)\mathrm{Tr}(b^k)`$. Cancellation of the strictly positive moment of $a$ proves (4).

Conversely (4) equates ordinary word traces of $`C_{ij}\otimes\sigma`$ and $`D_{ij}\otimes\rho`$. These lists are closed under adjoint, with the same adjoint indexing. The empty traces agree by equality of the product dimensions. By [Gerasimova, Horn and Sergeichuk, December 19, 2011, Corollary 4](https://arxiv.org/pdf/1112.4446#page=5) the lists are simultaneously unitarily similar. Alice applies that unitary. The two purifications of the resulting Alice-reference density differ only by an isometry on Bob's side after zero padding. These are exactly the two states in the finite test. Use the same paired word algorithm with these tensor letters and ordinary traces. There is no search over the prior size.

Two useful refinements follow.

1. If the shared pair must return unchanged, cancel its moment directly. Ordinary word equality on the two original lists gives a product isometry without any pair, padding the smaller Alice dimension to the larger for the empty word. This is a statement about returning *all* other registers clean, including the remainder.
2. One can instead contract both states against any fixed referee vector with nonzero probability. The resulting pure slices have equal norm under a perfect transformation. Use the normalized Alice densities of those slices in the moment cancellation in place of the full marginals. Indeed the perfect product transformation also carries one contracted input to the contracted output with the same auxiliary pairs. After padding, the same argument gives a sufficient prior of Schmidt rank at most the selected output slice rank. In particular a product output slice suffices to remove the initial pair, allowing a discarded remainder.

## From a signed question to the two states

Take $`M=M^*`$ on $AB$ with $`\lVert M\rVert_1\le1`$. Below norm one no strategy can have bias one. At norm one purify $`|M|`$ to $P$ and put $`Q=(S\otimes I_R)P`$, where $S$ is the sign of $M$ and is $+I$ on its kernel. Then $`\mathrm{Tr}_R |P\rangle\langle Q|=M`$ and the two densities on $AB$ are identical.

A finite XOR strategy with shared pure state $\theta$ and local Hermitian contractions $U,V$ scores

```math
 \langle Q\otimes\theta|(U\otimes V)\otimes I_R|P\otimes\theta\rangle .
```

One may purify a mixed prior locally, choose the overall sign and dilate the contractions to Hermitian unitaries by adding separate local qubits. At score one the vectors coincide with all added registers clean. All finite entanglement cancels by the returned-pair test. In fact even the discarded-remainder test (4) reduces to $`u_w=v_w`$ because $\rho=\sigma$. The resulting product unitaries on the original question spaces can be taken Hermitian for the score. In product eigenbases with phases $x,y$, any nonzero component of any occupied eigenvector of $M$ must satisfy $`e^{i(x+y)}=\mathrm{sign}(\lambda)`$ for that eigenvalue $\lambda$. This follows by using the spectral purification, or changing the purifying basis. Pick a common real $t$ avoiding finitely many ties. The two local signs of $`\cos(x+t)`$ and $`\cos(y-t)`$ have product exactly that sign on every required component.

A sequence of scores tending to one yields the limit test. Conversely, the construction from (2) gives local unitaries $U,V$ taking $P$ to $Q$ with the same auxiliary registers returned up to vanishing error. For arbitrary unitaries convert to observables with off-diagonal blocks $`(U,U^*)`$ and $`(V,V^*)`$, respectively, using one shared Bell flag. The score is the real part of the previous overlap, since $M$ is Hermitian. Thus the limit test suffices.

This proof also works directly from a perfect commuting strategy. Write each observable in question blocks acting on a shared Hilbert space with a fixed unit vector. Blocks on opposite sides commute including adjoints. After separate flag dilations the two unitaries on the questions and that space commute, so either can act first. Perfect overlap carries $P$ to $Q$ returning the shared vector. Acting first determines that party's output-reference marginal by a local channel independent of the other input. This gives both channels of (1). Conversely a sequence of finite strategies with scores approaching one gives a perfect commuting strategy. For example, take a subsequence on which the vector expectations of all words in the finitely many unitary blocks and their adjoints converge. The limit is positive and unital. Left multiplication on the resulting cyclic space acts by contractions, since the inequalities hold on every polynomial vector before taking limits. All unitary, adjoint and commutation relations persist on this dense set, giving the claimed score. This recovers the perfect case discussed in [Harris's thesis, Problem 4.2.4](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/184950bc-17b9-48aa-889b-09e4ad692b9d/content#page=120) independently of the quantitative rounding. In the no-signalling assertion above the players return **quantum systems in the rank-one test**. A no-signalling pair of classical answer bits in an XOR game has a different constraint.

## Rational input costs

Let $N$ be the explicit bit length. Each paired span has dimension at most the sum of squares of its two matrix sizes. For (4) the matrix size is the product of the two Alice dimensions. In both span computations store actual iterates or actual words for the next multiplications. Keep an echelon form separately. An independent basis requires at most the dimension many successful insertions. A rejected insertion needs no descendants because the same linear operation applies to every element of the span. Therefore all retained iterates and all retained word lengths are polynomially bounded. Multiplying a polynomial number of rational matrices of polynomial bit size gives polynomial bit length by clearing one common denominator per matrix. Ranks can be tested by exact elimination with polynomial bit cost, for instance by the minor bounds on fraction-free elimination. Every input block uses only products of pairs of amplitudes, so a rational list can be normalized by dividing the blocks by the squared norm.

For $M$ with entries in $`\mathbb Q(i)`$, first form its rational characteristic polynomial. Its coefficients are real. If the trace norm is exactly one, **no irreducible factor over the rationals has roots of both signs**. To see this, work in the splitting field inside the reals. Apply any Galois automorphism to $`\sum_\lambda \mathrm{sign}(\lambda)\lambda=1`$ with roots counted by multiplicity and signs treated as the original rational coefficients. The permuted sum still reaches the sum of absolute values, so signs agree term by term on nonzero roots. Transitivity on the roots of each irreducible factor proves the assertion.

Factor the characteristic polynomial over the rationals using [Lenstra, Lenstra and Lovász, 1982, Math. Ann. 261, pp. 515–534](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf), an established polynomial-time result. For each monic nonzero-root factor, all roots are real. All roots are negative exactly when all coefficients are positive. All are positive exactly when the signs alternate strictly. Necessity follows by expanding the linear factors, and sufficiency by evaluating on the forbidden half-line. Reject mixed signs. Obtain a rational polynomial giving the assigned signs on the distinct factors by the Chinese remainder theorem, taking $+1$ on the zero factor. Solve the polynomial-sized rational linear system for a representative of degree below the sum of the distinct factor degrees. Evaluating at $M$ gives $S$. Now check $`\mathrm{Tr}(SM)=1`$ exactly.

Finally write $`SM=\sum_i d_i z_i z_i^*`$ by positive-pivot elimination with $`d_i\gt0`$ rational and $`z_i`$ rational complex. At each step take a positive diagonal entry $`d_i`$ and its column divided by $`d_i`$, then subtract the associated rank-one term. The residual is positive and its entries are ratios of bordered minors. The input and target slices are $`\sqrt{d_i}z_i`$ and $`\sqrt{d_i}Sz_i`$ reshaped. Sum their diagonal blocks **with** their weights to get the marginals. In the word generators the common nonzero multiplier $`\sqrt{d_i d_j}`$ can be dropped independently on every letter. The test therefore remains rational without forming a field generated by many square roots. This also handles an input specified by a rational signed ensemble whose bias matrix is given by summation.

## Checks and scope

[Exact replay](../experiments/deciding_perfect_play_by_two_trace_tests.py) uses Python 3 and SymPy 1.14. It tests pure product isometries with clean remainder, finite play with arbitrary remainder, and the limit, in that order.

| Case | Clean product | Finite | Limit |
| --- | --- | --- | --- |
| One label, product to a rank-four maximally entangled pair | No | Yes | Yes |
| Two orthogonal shared labels, only the second makes that change | No | No | Yes |
| Orthogonal Alice labels to nonorthogonal ones with Bob's copies kept | No | No | No |
| Noncommuting reference blocks with the same change of auxiliary pair on all labels | No | Yes | Yes |
| Noncommuting reference blocks with a label-dependent auxiliary change in the test | No | No | Yes |

The first prior rank is necessary by Schmidt rank on a product input. In the second case the length-two diagonal words give conflicting moment ratios $1$ and $1/4$. The third input has two equally likely orthogonal labels copied to Bob and the referee. Alice's target vectors are $`(1,0)`$ and $`(3/5,4/5)`$. With $k=0$ alone the normalized diagonal letters are orthogonal projections in both cases and all off-diagonal letters vanish. Their individual weights are $1/2$. Even checking **all** such words misses the obstruction. For $`\mathrm{Tr}(\rho E_{00,1}E_{11,0})`$ the two values are $0$ and $-9/16$. The first separating word in the implemented basis uses the zeroth and second powers and gives $1$ versus $17/8$ before division by the squared norm two.

The signed checks recover exactly 16 perfect tables among all 64 fully supported $`2\times3`$ classical XOR patterns. The independent criterion there is a constant ratio of the two sign rows. The rational order-four exchange in [Regev and Vidick, July 20, 2012, Example 4.13 and Section 5](https://arxiv.org/pdf/1207.4939#page=19) gives limiting play without finite attainment. The code also tests null supports, simultaneous complex local rotations, same-sign irrational conjugates, a mixed-sign factor, rational norm below one and a nontrivial complex sign polynomial.

[Lean](../lean/PerfectTraceTests.lean) checks the two directed losses, the cancellation step, the normalized auxiliary sum, propagation from a stable span and termwise extremality at full trace norm. The matrix structure, channel arguments and polynomial bit bounds are mathematical proofs. The code tests examples. It uses the common referee basis throughout.

**Prior comparison.** The searches covered perfect rank-one games, no-signalling quantum channels, local unitary cancellation, exact local compression, sufficiency of quantum statistical experiments, and criteria for simultaneous unitary similarity. The [canonical state characterization of Guţă and Jenčová, v2, May 24, 2007, Theorem 3.5](https://arxiv.org/pdf/quant-ph/0606213v2#page=15) already compares minimal sufficient experiments. [Galke, van Luijk and Wilming, v6, December 19, 2023, Theorem 4](https://arxiv.org/pdf/2304.12989v6#page=8) already characterize interconversion by the common factors of the Koashi–Imoto decompositions. [Kato, v2, May 7, 2025, ``III–V](https://arxiv.org/pdf/2309.07434v2#page=3) uses modular invariance to compute exact local compression. These are granted comparisons. The steps tested here are the two directed conditions for a single game with a fixed reference, a rational implementation by paired integer conjugates, and cancellation with a potentially different final pair for the separate finite test. No priority claim. None of these tests gives a polynomial running time on a succinct input or a P versus NP implication.
