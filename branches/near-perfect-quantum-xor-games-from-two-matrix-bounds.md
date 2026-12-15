# Near-perfect quantum XOR games from two matrix bounds

December 15, 2026. Family 885. Working proof for `rounding-near-perfect-quantum-xor-games-by-weighted-random-blocks`. The random blocks suggested by the initial comparison can be replaced throughout by real permutations.

## Result and comparison

Use [Regev and Vidick, equations (11)–(12) and (16)–(17)](https://arxiv.org/pdf/1207.4939#page=17) for a **two-player quantum XOR game**. The matrix $M$ is Hermitian with trace norm at most one. Each observable gives two outcomes. The bias is twice the winning probability minus one. The quantum questions can be entangled. Write $`\omega^*`$ for the supremum bias with arbitrary finite shared entanglement, $`\omega^{me}`$ for its maximally entangled restriction, allowing arbitrary finite dimension. The shared resource is independent of the questions. There is **no communication** in the strategies below.

The following inequalities hold for either choice of a relaxation $v$ and a physical supremum $u$,

```math
 (v,u)=(\omega^{nc},\omega^{me})
 \quad\text{or}\quad
 (v,u)=(\omega^{os},\omega^*).
```

For every integer $N\ge1$,

```math
 \boxed{\quad
 1-u\le 2(1-v)(1+\ln N)+4/N ,
 \qquad u\ge 0.63\,v .
 \quad} \qquad (1)
```

In particular a relaxation bias of $1-\delta$ gives bias at least $`1-O(\delta\ln(e/\delta))`$. Bias one passes to the corresponding **supremum**. Finite attainment is a different question. For both comparisons $u\le v$, so bias one is equivalent within each pair.

For the common-list upper bound, [Regev and Vidick, Lemma 4.16](https://arxiv.org/pdf/1207.4939#page=21), take shared state $`D^{-1/2}\sum_i|i,i\rangle`$ and contraction observables $A,B$ with question-space blocks $A_{ij},B_{ij}$ indexed by ancillary output and input. Compression gives $`\sum_{ij} (A_{ij}/\sqrt D)\otimes(B_{ij}/\sqrt D)`$. On Alice's side the row and column sums are the normalized ancillary partial traces of $`AA^*`$ and $`A^*A`$, respectively. Each is bounded by identity. Bob has the same bounds. Local pure workspace can first be compressed into the observables. Taking suprema proves $`\omega^{me}\le\omega^{nc}`$. The commuting argument below gives $`\omega^*\le\omega^{os}`$. This corrects the reversed comparison in the first version at `46aa6c944`, identified independently in the finite-dimensional review. Neither estimate in (1) uses that sentence.

[Regev and Vidick, pp. 7–8](https://arxiv.org/pdf/1207.4939#page=7) ask about these near-one comparisons. For the second pair their [Theorem 4.19](https://arxiv.org/pdf/1207.4939#page=22) gives $`u\ge v/2`$. We use their separate [line-matrix lemma](https://arxiv.org/pdf/1206.4025#page=4) in passing to the weighted case. [Naor, Regev and Vidick](https://arxiv.org/pdf/1210.7656) round to local matrices for the noncommutative Grothendieck inequality. Here the common-list rounding uses an additional maximally entangled state. No estimate near one is asserted here for **unentangled** answers, and the constant in (1) concerns the specified game relaxations. No historical priority assumption enters the proof.

## Precisely which matrix sets

Use ordinary matrices with complex entries. Put $`T=\sum_i X_i\otimes Y_i`$, with $X_i,Y_i$ square on the respective question spaces. Set

```math
 r(X)=\sum_i X_i X_i^*,\qquad c(X)=\sum_i X_i^* X_i.
```

A common-list tensor has $`r(X),c(X),r(Y),c(Y)\le I`$ on the appropriate spaces. A two-list tensor has one decomposition with $`c(X),r(Y)\le I`$, and another of the **same** $T$ with $`r(X'),c(Y')\le I`$. The respective values $`\omega^{nc},\omega^{os}`$ maximize $`|\mathrm{Tr}(MT)|`$ on these sets. The definitions just expand the vector coordinates, absorbing any coordinate conjugation into the second list.

Both sets consist of contractions by a row times a column of operators. They are invariant under adjunction and unit complex scalars. They are convex by concatenating lists with both sides scaled by square roots of mixing probabilities. They are closed under matrix multiplication. For example, $`r((X_i Z_j)_{i,j})=\sum_i X_i r(Z) X_i^*\le r(X)`$ and the analogous column calculation starts with $c(X)$. In the two-list case multiply lists of the same orientation. Thus a Hermitian $T$ with real nonnegative score suffices, by rotating and taking the Hermitian part. All powers of this $T$ belong to the same feasible set.

These are finite-dimensional compact sets. A unitary change of coordinates on the first list and its conjugate on the second preserves the tensor and the four sums. If either list is linearly dependent, make one entry zero and delete that pair. Iterate to independent lists. For two-list decompositions do this separately. Each remaining list has length the rank of $T$ viewed as a coefficient matrix in the two local matrix spaces. In particular it is bounded by the smaller local matrix-space dimension. Pad with zeroes. All entries are bounded by the assumed sums, so the claims follow by compactness. Zero tensors have empty representations as well.

## Common lists and their self-adjoint completion

Take a common-list decomposition. Complete its four sums to identities, without changing its tensor. For instance $P=I-r(X)$ and $Q=I-c(X)$ have equal trace $s$. When $`s>0`$ add the list of all

```math
 (p_a q_b/s)^{1/2}|a\rangle\langle b| ,
```

where the two eigenbases diagonalize $P,Q$ with eigenvalues $p_a,q_b$. Pair these with zeroes on Bob's side. For $s=0$ the two deficits vanish. Fill Bob's list independently in the same way.

Use a qubit flag at each player and define

```math
 A_i=\begin{pmatrix}0&X_i^*\\[0pt] X_i&0\end{pmatrix},
 \qquad B_i=\begin{pmatrix}0&Y_i^*\\[0pt] Y_i&0\end{pmatrix},
 \qquad R=\sum_i A_i\otimes B_i .
```

Both lists are self-adjoint with $`\sum_i A_i^2=\sum_i B_i^2=I`$. Again $R$ is a contraction. In the simultaneous flag subspace $00,11$ its matrix is $`\left(\begin{smallmatrix}0&T^*\\[0pt] T&0\end{smallmatrix}\right)`$. For Hermitian $T$, putting the flags in $`(|00\rangle+|11\rangle)/\sqrt2`$ therefore compresses each $R^j$ to $T^j$. Equivalently use the flag isometry $J$ with $RJ=JT$. This flag pair is maximally entangled.

## A limiting rounding by finite permutations

The following statement is independent of the game. Given finite self-adjoint lists with sums of squares equal to identity as above, there are Hermitian contractions $U_K,V_K$ on the respective enlarged spaces whose joint compression by a maximally entangled state converges in operator norm to

```math
 F(R)=\sum_{\substack{j\ge1\\[0pt] j\ {\rm odd}}} a_j^2 R^j,
 \qquad
 a_j=\frac2\pi (-1)^{(j-1)/2}
                 \left(\frac1j+\frac1{j+2}\right)
 \quad(j\ {\rm odd}).
 \qquad (2)
```

Set $a_j=0$ for even $j$. The coefficients satisfy $`\sum_j a_j^2=1`$. The same function of the original Hermitian $T$ is then in the closure of maximally entangled correlations, by using the two flag qubits as well. Any Hermitian contraction is a legal two-outcome observable by the effects $`(I\pm U)/2`$.

### A word test valid at any fixed moment order

For each integer $K\ge1$ make $K$ distinct letters for each list index $i$, labelled $(i,l)$. Use real orthogonal involutions $S_{il}$ of one finite dimension $D_K$ whose normalized traces on words of length at most $K$ are one if adjacent equal pairs reduce the word to empty, zero otherwise.

Here is one construction. On reduced words of length at most $K$, include the empty word and act by prefixing a letter, cancelling a doubled first letter, and fixing the words that would exit the ball. These are involutive permutations. A nonempty reduced word of length at most $K$ gives a nonidentity permutation by its action on the empty word. Use the left regular action of the finite group generated by the permutations. In this action each nonidentity element has no fixed point. It is the **regular action** that supplies the trace identity. With $s$ original indices one can use $`D_K\le (1+\sum_{t=1}^K(sK)^t)!`$. This estimate deliberately gives no practical dimension bound.

Set

```math
 H_A=K^{-1/2}\sum_{i,l} A_i\otimes S_{il},
 \qquad H_B=K^{-1/2}\sum_{i,l} B_i\otimes S_{il}.
```

The parties use the same letters. Denote compression with $`D_K^{-1/2}\sum_h|h,h\rangle`$ by $E_K$. Define $b_{pj}$ to count walks of length $p$ from zero to $j$ with steps $\pm1$ staying nonnegative. We claim that for fixed nonnegative integers $p,q$,

```math
 E_K(H_A^p\otimes H_B^q)
 \ \longrightarrow\space
 \sum_{j=0}^{\min(p,q)} b_{pj} b_{qj} R^j .
 \qquad (3)
```

Indeed the ancilla factor in the expanded compression is the normalized trace of Alice's letters followed by **the reverse of Bob's letters**. The transpose in the maximally entangled expectation reverses the product of the real symmetric permutations. The local $A$ and $B$ coefficients remain in their own original orders.

For $K\ge p+q$ only words reducing to empty contribute. Each full letter must appear an even number of times. If $p+q$ is odd there is no such term. Otherwise put $h=(p+q)/2$. Fewer than $h$ distinct full letters give a total of order $O_{p,q,s}(1/K)$ in norm. There are $O_{p,q,s}(K^{h-1})$ such choices for $h\ge1$, each of norm at most $K^{-h}$. With exactly $h$ letters every one occurs twice. A pairing of the positions reduces to empty exactly when it is noncrossing. Adjacent cancellations yield nested or disjoint pairs, and conversely an innermost pair can always be removed. For any fixed assignment of original indices to the pairs, the number of choices of copies making the full letters distinct is $`\prod_i (K)_{m_i}`$ with falling factorials, where $m_i$ counts pairs given index $i$. Dividing by $K^h$ gives limit one, even when different pairs have the same index.

A pairing with $j$ links between players decomposes into two noncrossing partial pairings, with $j$ exposed ends on each side. In the order on each side open a pair by a step up, close the last open pair by a step down. Unmatched steps up are exposed. No internal pair can enclose an exposed end. The exposed ends are joined in the **same original order** on the two sides, uniquely, because Bob's side was reversed in the trace. This gives exactly $b_{pj}b_{qj}$ choices. In the coefficient sum eliminate each internal pair from the inside out by $`\sum_i A_i^2=I`$ or $`\sum_i B_i^2=I`$. The exposed factors give

```math
 \sum_{i_1,\ldots,i_j}
  A_{i_1}\cdots A_{i_j}\otimes B_{i_1}\cdots B_{i_j}
  =R^j .
```

This proves (3), including the constant moment. No commutation of the original matrices is used.

### Passing from polynomials to signs

Write $`\mu(dx)=\sqrt{4-x^2}\,dx/(2\pi)`$ on $[-2,2]$, the semicircle probability measure. Set $P_0=1$, $P_1=x$, $`xP_j=P_{j+1}+P_{j-1}`$ for $j\ge1$. Substitution $x=2\cos\theta$ gives
$`P_j(x)=\sin((j+1)\theta)/\sin\theta`$
and $`d\mu=(2/\pi)\sin^2\theta\,d\theta`$ on $[0,\pi]$ with the integration limits reversed. Thus the $P_j$ are orthonormal and span the polynomials. They are complete by polynomial density on the compact interval. Multiplication by $x$ gives the walk recurrence, so

```math
  x^p=\sum_j b_{pj} P_j(x).
```

If a real polynomial $f$ has coefficients $f_j$ in this basis, (3) gives

```math
 E_K(f(H_A)\otimes f(H_B))\longrightarrow\sum_j f_j^2 R^j.
 \qquad (4)
```

The corresponding one-party compression of $f(H_A)$ converges to $`\int f\,d\mu`$ times identity, and similarly for Bob.

Take $s(x)=1$ for $x\ge0$, $s(x)=-1$ otherwise. Use the local observables $U_K=s(H_A)$ and $V_K=s(H_B)$. We justify (4) with $f=s$, including possible zero eigenvalues of the finite matrices.

For a fixed question vector, measuring $H_A$ with the ancillary marginal maximally mixed gives probability measures with every moment converging to that of $\mu$. This implies weak convergence. Indeed the second moment bounds the tails, each higher even moment supplies uniform integrability for lower powers, and any subsequential limit has the same moments. The bounds $`\int x^{2r}\,d\mu\le 2^{2r}`$ force its support into $[-2,2]$, where the moments determine it. For fixed polynomial $f$ the same argument with higher moments gives convergence of the integral of $(s-f)^2$. Its only possible discontinuity is at zero and $\mu$ has no atom there. By polarization on the fixed finite question space this one-party second-moment compression converges in norm to $`\|s-f\|_{L^2(\mu)}^2 I`$. The same is true for $f^2$ and on Bob's side.

For a unit input to the compression, Cauchy–Schwarz on its extension by the entangled state bounds the difference in expectations between the sign product and the polynomial product. Put $`(s-f)(H_A)`$ against $s(H_B)$, then $f(H_A)$ against $`(s-f)(H_B)`$. The limiting upper bound, uniform on the question input, is

```math
 (1+\|f\|_{L^2(\mu)})\,\|s-f\|_{L^2(\mu)} .
```

All compressed observables are Hermitian. Their expectation bound therefore controls operator norm. Let polynomials approach the sign in $L^2(\mu)$. Their coefficient vectors converge in $\ell_2$, so the vectors of squared coefficients converge in $\ell_1$. This proves (4) for $s$ without any assertion of uniform polynomial approximation of the sign or a uniform spectral bound on the finite $H_A,H_B$.

Finally the sign coefficients vanish for even $j$, and for odd $j$ they are

```math
 \frac2\pi\int_0^\pi
  s(\cos\theta)\sin((j+1)\theta)\sin\theta\,d\theta
 =\frac2\pi\left(
  \frac{\sin(j\pi/2)}j-\frac{\sin((j+2)\pi/2)}{j+2}\right).
```

This gives (2), and Parseval gives the normalization.

## From the transform to both estimates

First take the common-list case. For Hermitian feasible $T$ realize the score $`\mathrm{Tr}(MT)`$ as the mean of a scalar $x\in[-1,1]$. Use a spectral basis $v_l$ of $T$ with eigenvalues $t_l$. Write $`M=M_+-M_-`$ for the positive and negative parts. Give $`x=\pm t_l`$ weight $`\langle v_l,M_\pm v_l\rangle`$ and put the unused mass at zero. For odd $j$, $`\mathbb E x^j=\mathrm{Tr}(MT^j)`$, even when $M$ and $T$ fail to commute.

Choose the optimizing $T$ with $`\mathbb E x=v`$. By (2) we have $`u\ge\mathbb E F(x)`$. For $`|x|\le1`$ and $j\ge1$,

```math
 1-x^j\le\min\{2,j(1-x)\},
 \qquad a_j^2\le 2/j^2 .
```

The first inequality follows by summing a geometric progression. The second follows from (2) and $`\pi>3`$. Split at $N$. The first $N$ terms cost at most $`2(1-v)(1+\ln N)`$ by the harmonic sum. For the rest use $`\sum_{j>N}4/j^2\le4/N`$. This proves the first estimate. For $`v<1`$ take $`N=\lceil 1/(1-v)\rceil`$, and for $v=1$ let $N$ go to infinity.

### A uniform comparison by cancelling low powers

We use the same rounding with a different **input** to (2), following the principle of correcting the function of the correlation before rounding. The scalar precedent is [Braverman, Makarychev, Makarychev and Naor, Definition 2.1](https://doi.org/10.1017/fmp.2013.4) on Krivine rounding. In the present matrix setting we only need a cubic correction and a bound on its uncancelled coefficients. Use the odd polynomial

```math
  p(z)=(89z-11z^3)/100 .
```

The tensor $p(T)$ is Hermitian and feasible since $T$ and $-T^3$ are. For the Taylor coefficients $d_l$ of $F(p(z))$, the sum of absolute values is finite, since $p$ has coefficient absolute sum one. The norm of the functional against each $T^l$ is bounded by $v$ in the sense that $`|\mathrm{Tr}(MT^l)|\le v`$. Therefore

```math
 u\ \ge\ \mathrm{Tr}(M F(p(T)))\ \ge\space
 v\left(d_1-\sum_{l>1}|d_l|\right).
 \qquad (5)
```

Here is a finite rational certificate for the bracket. Form the polynomial and total mass

```math
 Q(z)=\sum_{\substack{j\le399\\[0pt]j\ {\rm odd}}}
 w_j p(z)^j,\qquad
 S=\sum_{\substack{j\le399\\[0pt]j\ {\rm odd}}}w_j,\qquad
 w_j=\left(\frac{4(j+1)}{j(j+2)}\right)^2 =\pi^2 a_j^2 .
```

Let $A$ be the linear coefficient of $Q$ and $B$ the sum of absolute values of all its other coefficients **after collecting powers**. The following bounds are deliberately rounded outwards,

```math
 A\ge6.328888,\qquad B\le0.070005,\qquad S\ge9.849654 .
```

To reproduce with integers, set $`D=100^{399}\mathrm{lcm}(1,\ldots,401)^2`$. For each odd $j$ from 1 to 399 and $0\le k\le j$ add

```math
 \frac{D w_j}{100^j}\binom jk 89^{j-k}(-11)^k
```

to the bin $j+2k$. Each prefactor is integral. Read off $DA$ and $DB$, and before combining bins the absolute sum is $DS$. The [integer check](../experiments/pricing_the_linear_term_in_an_odd_semicircle_transform.py) does precisely this. The missing series has coefficient absolute sum at most $1-S/\pi^2$. Thus the bracket in (5) is at least

```math
 \frac{A-B+S}{\pi^2}-1
 \ \ge\ \frac{49}{484}(6.328888-0.070005+9.849654)-1
 \ \gt\ 0.63 .
```

Only $`\pi<22/7`$ is needed here. This establishes the second assertion for common lists. The number $0.63$ is a lower bound without an optimality claim.

## Weighted lists and arbitrary shared entanglement

Take $T$ in the two-list relaxation. Use the linearly independent lists above. If $T\ne0$, the first-side lists are bases of the same space, namely the range of the coefficient matrix of $T$. Thus $X'=X L$ for an invertible matrix $L$ in list coordinates and $`Y'=Y L^{-\mathsf T}`$, using the ordinary transpose. Factor $`L=U D V^*`$ by singular value decomposition. Rotate the first representation by $U,\overline U$, the second by $V,\overline V$. Relabelling the first pair $X,Y$, the second lists now have entries $`\lambda_i X_i,\lambda_i^{-1}Y_i`$, with $`\lambda_i=D_{ii}>0`$. In particular

```math
 c(X),\quad r(Y),\quad \sum_i\lambda_i^2 X_iX_i^*,
 \quad \sum_i\lambda_i^{-2}Y_i^*Y_i\quad\le I .
 \qquad (6)
```

For $`t_i=1/\lambda_i`$ use [Regev and Vidick, Lemma 3, (4)–(5)](https://arxiv.org/pdf/1206.4025#page=4). It supplies a **common** shared state $\Phi_d$ and finite lists $L_{ir}$ of dimension $d$ with

```math
 \sum_r L_{ir}L_{ir}^*\le I,\qquad
 \sum_r L_{ir}^*L_{ir}\le t_i^2 I,\qquad
 \sum_r\langle\Phi_d,L_{ir}\otimes L_{ir}\,\Phi_d\rangle
 \ \longrightarrow\space t_i .
```

The parameter $d$ increases after fixing the lists of $T$. Use the new common lists

```math
  \widehat X_{ir}=X_i\otimes L_{ir}/t_i,\qquad
  \widehat Y_{ir}=Y_i\otimes L_{ir}.
```

Their four row and column bounds follow individually from (6). Their tensor compresses against $\Phi_d$ to a tensor converging to $T$. This stage needs only the linear objective. It does **not** interchange compression with powers or with taking a sign.

Regroup $`M\otimes|\Phi_d\rangle\langle\Phi_d|`$ by parties as an enlarged game. It has the original trace norm. Its common-list optimum is at least the original two-list optimum minus a term tending to zero. Any maximally entangled strategy for this enlarged game can be used with arbitrary entanglement in the original game, by supplying $\Phi_d$ independently in advance. Apply both common-list inequalities to the enlarged game for fixed $d$, then take the limit. This gives (1) for the second pair.

## Commuting strategies at bias one

Allow a common Hilbert space with a unit vector $\psi$. Let the question matrices $`U=[U_{ab}]`$ and $`V=[V_{cd}]`$ be contractions over this space with entries from commuting operator algebras. A commuting correlation has entries

```math
 T_{ac,bd}=\langle\psi,U_{ab}V_{cd}\psi\rangle .
```

An orthonormal basis of the finite span of $`U_{ab}^*\psi,V_{cd}\psi`$ gives a decomposition

```math
 X^s_{ab}=\langle\psi,U_{ab}s\rangle,\qquad
 Y^s_{cd}=\langle s,V_{cd}\psi\rangle .
```

Summing over the common index $s$ gives $T$. The row sum $r(X)$ is the compression of $`UU^*`$ by $\psi$, and $c(Y)$ is the compression of $`V^*V`$. Thus both are bounded by identity. Commute the two entries in the correlation and repeat with the span of $`V_{cd}^*\psi,U_{ab}\psi`$. This gives the other decomposition with $c(X'),r(Y')$ bounded by identity. Different ancillary bases are allowed. In particular

```math
  \omega^*\le\omega^{qc}\le\omega^{os}\le 1 .
```

The first inequality is by realizing tensor-product strategies in the commuting model. The same upper bound holds for limits. By (1), bias one in any of these three models implies bias one in the other two. In particular every game with perfect commuting strategy has a perfect strategy in the closure of finite-dimensional correlations. The correlation space is finite-dimensional and bounded, so pass to a convergent subsequence of the finite-dimensional correlations. This does not give a single finite-dimensional perfect strategy.

This distinction matters for [Harris, Corollary 7(3) in the preprint](https://arxiv.org/pdf/1706.02349#page=9). The later [thesis, Corollary 4.2.3 and Problem 4.2.4, printed pp. 110–111](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/184950bc-17b9-48aa-889b-09e4ad692b9d/content#page=120), retains the equivalence concerning **all** values and explicitly reopens the restriction to perfect commuting strategies. A functional separating the two correlation sets can be normalized to have trace norm one. A strict difference between the two biases then gives no reason for the larger bias to equal that norm. The proof above establishes the perfect-strategy implication directly. Taking the negative answer to Connes' embedding problem from [Ji, Natarajan, Vidick, Wright and Yuen](https://arxiv.org/pdf/2001.04383#page=14) as an external result, the equivalence asked about in Problem 4.2.4 therefore fails. We do not infer equality at values below one.

For algebraic game data, testing whether the entangled supremum is one reduces to real closed field feasibility. Use two padded decompositions of the bounded length given above, equate their tensors, impose the four semidefinite inequalities by principal minors and require real score one. No polynomial time bound for exact comparison follows from this observation.

## Checks and limitations

* [Finite permutations and matrix tests](../experiments/rounding_two_lists_by_real_involutions.py) at `8d647e254` check 25 pairs of moments through total length eight, including 11,251 contributions. A wrong ordering of the exposed factors gives a Frobenius discrepancy above 0.17. The regular action of a group of order 24 tests a finite compression. The repeated-letter correction at one copy is substantial. These finite checks are separate from the limiting argument.
* The same program tests the effect of weighting a shared state across levels. Eight levels of ratio two give overlap 0.875 versus about 0.704 for flat amplitudes. Six levels of ratio three give about 0.833 versus 0.576. The general weighted step uses the cited line matrices.
* [The integer coefficient test](../experiments/pricing_the_linear_term_in_an_odd_semicircle_transform.py) at `96ce202d4` verifies the outward roundings and a rational floor greater than 0.63.
* [Lean 4.19](../lean/SemicircleQuantumXor.lean) checks the scalar power, coefficient and two summation estimates in `SemicircleQuantumXor` at trust level zero with standard axioms, conditional on the stated numerical hypotheses. The operator argument and limits are mathematical proofs here. They have no end-to-end formal verification.

This is a comparison for quantum XOR games. The general permutation construction puts no useful cost bound on local computation or shared dimension. We make no inference about a general algorithm for satisfiability or a complexity class separation.
