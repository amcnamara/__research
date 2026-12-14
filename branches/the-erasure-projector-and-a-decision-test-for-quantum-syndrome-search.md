# The erasure projector and a decision test for quantum syndrome search

There is an unconditional deterministic polynomial-time **decision** algorithm for the following promise on explicit matrices. YES means that the exact two-fold pair decoder of Ragavan and Shutty has positive probability of recovering its hidden word. NO means that the prescribed syndrome has no word avoiding the prescribed forbidden letters. This includes every YES covered by their informative numerical bound. Consequently a faithful SAT reduction with these two sides would already prove $`\mathrm P=\mathrm{NP}`$ without invoking $`\mathrm P=\mathrm{BQP}`$. No such reduction is known here. The decision algorithm tests two column matroids for disjoint bases and need not produce a syndrome word.

The same calculation improves the success guarantee for their specified coherent circuit. It uses the fact that this decoder either returns the correct hidden word or signals an erasure. The extra factor equal to the number of dual words in the generic worst-case reduction is unnecessary for this decoder.

## Which pair lists can recover a hidden word?

Reduce consistent equations to a full-row-rank matrix $B$ of rank $r$ over $`\mathbb F_q`$, $`q>2`$. Denote its row code by $W$, its Schur square by $U$, and its square dimension by $`s_2`$. Zero rank is immediate. Translate one forbidden letter per site to zero if desired. For a hidden $`d\in W`$, the single-site measurement gives $`\{d_i,d_i+t_i\}`$ with independent uniform $`t_i\in\mathbb F_q^\times`$. Its linear relaxation seeks $`v\in W,w\in U`$ satisfying
```math
 w_i-(2d_i+t_i)v_i=-d_i(d_i+t_i).
```
The true pair $`(d,d^{\odot2})`$ always satisfies it. In its homogeneous difference system $`2d\odot W\subseteq U`$. Therefore the solution is unique exactly when
```math
                 \mathop{\mathrm{diag}}\nolimits(t)W\ \cap\ U=\{0\}.
```
This condition is independent of $d$, target and forbidden letters. On a reachable pair list any reported unique solution has the true first component. Write $p$ for the success probability under the uniform difference vector. [Ragavan–Shutty, v3, Lemmas 7.2–7.3](https://arxiv.org/pdf/2610.00502v3)

**Theorem 1.** $`p>0`$ exactly when the column matroids of generator matrices $B$ and $G$ of $W$ and $U$ have disjoint bases. Find a common independent set $I$ of size $r$ in the column matroid of $B$ and the dual of the column matroid of $G$. The independence oracles are Gaussian elimination on $I$ and the test that $G$ retains full rank on its complement. Polynomial-time matroid intersection gives the decision and both bases. [Matroid intersection algorithms](https://doi.org/10.1137/0215066)

Indeed, full rank of the stacked matrix with rows $`B\mathop{\mathrm{diag}}\nolimits(t)`$ and $G$ implies a nonzero minor of order $`r+s_2`$. Expanding this determinant assigns a set $I$ of $r$ columns to the first block and its complement in the minor to the second. A nonzero summand requires both bases. Conversely, given disjoint bases $I,J$, consider their minor with $`t_i=1`$ on $I$ and $`t_i=0`$ on $J$. Its determinant is nonzero. For each zero in turn, try two distinct nonzero field elements. The determinant is affine in that variable and cannot vanish at both. Set all remaining differences to one. This also constructs an explicit successful pair list.

For uniform $t$ the probability of the determinant being nonzero is at least $(1-1/(q-1))^r$. The coefficient of $`\prod_{i\in I}t_i`$ is nonzero independently of assignments outside $I$, since the total degree is $r$. Induct through the $r$ variables using the leading coefficient in the last variable. Whenever this coefficient survives there is at most one bad choice. The bound is attained when each coordinate basis column has exactly two copies; each pair of differences must disagree. Thus positive rank success alone allows exponentially many restarts.

## Why the rank certificate rules out every infeasible target

For the constructed $t$, the box $`\prod_i\{0,t_i\}`$ meets $W$ only in zero. A point $u$ of the intersection would have $`u^{\odot2}=t\odot u\in U`$, which the rank test excludes unless $u=0$. Choose a nontrivial additive character $`\chi`$ on the field. For every target $b$,
```math
 \sum_{By=b}\prod_i(1-\chi(t_i y_i))=q^{m-r}.
```
Expand the product. Every nonconstant term is the character of a nonzero box corner. Its sum on the affine fiber vanishes because the corner lies outside the row space. The constant term counts the fiber. Anything with a zero letter contributes zero, so a complete allowed word exists. This proof also works over a proper prime power using the trace character. The sum can have complex terms and this identity does not provide a polynomial-time search procedure in general.

Consequently the deterministic rank decision covers every reduced YES on which the published pair decoder can return a word with positive probability and rejects every infeasible NO. The same holds for promise-respecting decision calls in a polynomial-time reduction. The earlier short dual certificate established $`\mathrm{NP}=\mathrm{coNP}`$ as a necessary consequence of such a SAT reduction. The rank test yields the stronger unconditional implication from the existence of the reduction to $`\mathrm P=\mathrm{NP}`$. A feasible instance can fail the rank test: the six-site ternary block in the companion note attains every syndrome while its square fills all six positions. Spurious feasible NO outputs judged by a separate verifier lie outside this promise. [Earlier dual certificate](a-dual-word-certificate-for-infeasible-full-support-syndromes.md) · [Six-site construction](full-support-words-on-tensor-codes-with-a-full-schur-cube.md)

## The actual coherent comparison

Put $`A=\prod_i(\mathbb F_q\setminus\{\beta_i\})`$, $`N_b=|\{y\in A:By=b\}|`$ and $`\lambda_b=q^rN_b/|A|`$. In the final computational basis let $`\phi_u`$ be the product state with amplitude $`\chi((u^\top B)\cdot y)/\sqrt{|A|}`$ on $A$. The unnormalized vector
```math
 \Gamma_b=q^{-r/2}\sum_{u\in\mathbb F_q^r}\overline{\chi(u\cdot b)}\,\phi_u
```
has squared norm $`\lambda_b`$ and its normalization is the uniform coherent solution $`F_b`$. The target phase is equivalently implemented by shifting the physically forbidden letters by any unrestricted solution and then translating the result back.

Let $V$ denote the actual decoder unitary with its clean work space, absorbing the appropriate Fourier change of coordinates. Project onto any reported label other than erasure with $`P_{\rm ok}`$. On the branch for hidden $u$, every reachable label in that projection is $u$ itself. Therefore projection onto equality with the retained hidden label acts as the *same* $`P_{\rm ok}`$ on all branch states. After the retained register is zeroed and the decoder uncomputed, the accepted joint state is
```math
 \Psi_b=\frac{\Pi\Gamma_b}{\sqrt p},\qquad \Pi=V^\dagger P_{\rm ok}V ,
```
including the clean-work tensor factors in $`\Gamma_b`$. The accepted components of different branches are orthogonal before uncomputation because they have different decoded labels. Their squared norms are all $p$. Thus $`\|\Pi\Gamma_b\|^2=p`$ for every $b$, and $`p\le\lambda_b`$. When $`p>0`$,
```math
 |\langle F_b,0\mid\Psi_b\rangle|^2=\frac{p}{\lambda_b}.
```
In particular the conditional probability of measuring a valid word is at least this ratio. This identity uses the actual accepted circuit of Theorem 5.30 with the error-detecting decoder in §7. Arbitrary decoders with undetected wrong labels can have different projectors on different hidden branches. [Circuit and equality test, Theorem 5.30](https://arxiv.org/pdf/2610.00502v3)

Write $`\omega=q-1`$, $`H=\sum_{v\in W\setminus0}\omega^{-|v|}`$, and let $`E=\sum_{v\ne0}q^{\dim U_{\mathrm{supp}(v)}}\omega^{-|v|}`$, where the subscript denotes shortening to the specified support. Fourier inversion gives $`|\lambda_b-1|\le H`$, and the published pair ambiguity count gives $`1-p\le E`$. More precisely an upper bound $`E_*`$ on $1-p$ sums over **projective** $v$ the number of words of $U$ with support exactly $`\mathrm{supp}(v)`$ divided by $`\omega^{|v|}`$. This counts the actual rank-loss events for the random diagonal, up to overlaps. It satisfies $`H\le E_*\le E/\omega`$ since every $`v^{\odot2}`$ and its nonzero multiples have that support. Hence the conditional failure probability is at most
```math
              1-\frac p{\lambda_b}\le \frac{1-p+H}{1+H}\le E_*+H .
```
The original fine quantum coefficient is $Q=2q^rE$. Even a constant $`Q<1`$ now gives exponentially small squared distance orthogonal to the normalized fiber, at most $2E=Q/q^r$. The stronger sufficient quantum distance condition $`\omega^d\ge q^{r+s_2+2}`$ follows by $`E\le(q^r-1)q^{s_2}\omega^{-d}`$. It ensures $`p\ge1-q^{-2}`$ and conditional success at least $`1-2q^{-2}`$. Cap the number of trials at $`O(\log(1/\epsilon))`$. Approximate each complete trial within $`\epsilon/O(\log(1/\epsilon))`$ trace distance before the final record of its outcome, and telescope the capped process. All field operations, isometries and precision costs have polynomial size in the parameters of the source theorem. The argument gives a bounded algorithm on arbitrary inputs and the stated success on its covered ones.

For $r$ independent directions with $L$ equal physical columns each,
```math
 p=(1-\omega^{1-L})^r,\quad H=(1+\omega^{1-L})^r-1,\quad
 E=(1+q\,\omega^{1-L})^r-1 .
```
The squared fidelity is obtained by dividing $p$ by the product of the $r$ scalar Fourier counts $`\lambda_{b_j}`$. Taking the least $L$ with $`\omega^{L-1}\ge16qr`$ gives conditional fidelity above $9/10$, while the original fine coefficient grows exponentially with $r$ at fixed $q$. This is an actual witness-preparation guarantee away from the published numerical domain. These repeated matrices also have a deterministic witness. On the fixed 56-column ternary seed the original fine bound is already $`1211477686569/35184372088832<1`$ at power one; the second power is the first meeting the coarser distance test. [Tensor parameters](full-support-words-on-tensor-codes-with-a-full-schur-cube.md)

The signed-archive checker compares 40,496 torus differences against the literal pair equations on 98 supplied matrices. It tests 102 excluded box corners and all 126 target syndromes on the accepted controls. In the ternary physical pair basis it checks 34,254 branch amplitudes, with actual isometries and inverses, the retained-label equality test, 72 conditioned outputs and 66 fidelities strictly between zero and one. It independently diagonalizes the Gram matrices and checks 24 finite repetition thresholds. [Decision algorithm](../experiments/pair_decoder_and_disjoint_column_bases.py) · [Circuit and arithmetic checks](../experiments/check_pair_decoder_and_disjoint_column_bases.py)
