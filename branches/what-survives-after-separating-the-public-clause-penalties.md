# What survives after separating the public clause penalties

December 16, 2026. QBIAS, family 947. Start from the [visible Walsh kernel](when-a-visible-walsh-kernel-cannot-supply-the-public-sign.md). The change is to keep the failures of the individual clauses in separate output sectors and balance the input across Hamming layers. This repairs the earlier directed examples. On a different connected singleton family two obstacles occur together.

1. No polynomial correction certificate for the desired projection works even with arbitrary visible diagonal weights and arbitrary Fourier degrees. This follows from one law on the false side of a selector. It is a statement about the certificate and about approximating the projection accurately.
2. For a specified layer weighting the actual power circuit has negligible probability of even a weak verified hit. This estimate uses the motion allowed by **all four** forbidden patterns of a parity. The method keeps the entire other register at the shared bit.

Both inputs have efficient direct readers. The obstruction does not survive arbitrary processing of the public constraints.

## A simpler cut in the preceding proof

After [the signed-star proof, equation (5)](when-a-visible-walsh-kernel-cannot-supply-the-public-sign.md#bypassing-the-path-with-an-orthogonal-projection), I found a shorter argument for that particular diagonal. Put the true word at zero in the analysis. For $`G=D^{-1}BD`$, the translation terms of $B$ have sum zero and shift at most three sites. If $`w=Gz`$, sum $`D_s w_s`$ over masks of weight at most $`n/4`$. In $`BDz`$ only inputs within three of the boundary contribute, by cancellation. The sum is bounded in modulus by the sum of absolute translation coefficients times $`\|z\|_2`$ times the square root of the squared $D$-mass there. That mass is exponentially small by (4), the binomial tail and the term $`n^{-2|s|}`$. The total sum over all masks is zero. Outside the cut the diagonal differs from a constant times $`2^{-n/2}`$ by exponentially small Euclidean norm, and inside the cut the flat vector itself has exponentially small norm. This proves (5). The proof works for polynomially many separate terms as well, each vanishing at the true word. The interpolation in that proof is unnecessary for this diagonal.

## The new operator and the cost of the call

Recover the [original checks](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#the-graph-can-be-read-in-both-directions) on $n$ primary bits. Use the same notation $`d=2^n`$, $U$ for the normalized Hadamard matrix, $`\widehat f`$ for Fourier coefficients using the uniform average, $`e=|0\rangle`$, $T$ for the singleton solution. Use the individual violation indicators $`h_c`$, including old active affine tests. Choose positive $D$ normalized by $`\sum_s D_s^2=1`$. Define
```math
 B_c=U\mathop{\rm diag}(h_c)U,\qquad
 G_c=D^{-1}B_cD,\qquad Gz=\sum_c G_c z_c,\qquad
 L=GG^*=\sum_c G_cG_c^* .
```
The unit left null vector is $`v_s=D_s\chi_s(T)`$. It is unique up to phase since the common zero set is the singleton. Write $`a=D_0`$ and $`b=\sum_s D_s/\sqrt d`$. The clean projection of $e$ is $`av`$ and its true Hadamard hit amplitude is $`ab`$.

Suppose $`a,b`$ are inverse polynomial or larger and all ratios across the supported shifts are efficiently computable and polynomially bounded. As in [the preceding call](when-a-visible-walsh-kernel-cannot-supply-the-public-sign.md#the-proposed-coherent-call), compute controlled shifts and their entry weights, now retaining a clause label on the output of $`G^*`$. Uniform superposition over labels with a common scale, or separate rectangular blocks with zeros in unused positions, gives a block encoding of $`G^*/\sqrt R`$ at a polynomial $`R\ge\|L\|`$. It is fine to overestimate. Stop with a fair answer on malformed records, unsupported ratios or any clock overrun. There are at most eight terms per check, so ratios and size limits can be checked or clipped on the actual addresses. For the examples below all supported shifts have weight at most three.

Apply the block, require the complement of success, invert the block and require clean input work. The clean contraction is $`I-L/R`$. For $P$ steps store the tests in fresh flags with one success history, and reserve fresh work as necessary. The unnormalized passing vector is
```math
 \psi=(I-L/R)^P e .
```
Test the Hadamard readout on this history only. Use a fresh fair sign elsewhere. If
```math
 Gz=e-av,\qquad \sum_c\|z_c\|_2^2\le M^2, \qquad (1)
```
then $`\|\psi-av\|_2\le M\sqrt{R/P}`$ for $`P\ge1`$. This follows from $`\sigma(1-\sigma^2/R)^P\le\sqrt{R/P}`$ for each singular value. Thus $`P\ge4RM^2/(ab)^2`$ suffices for verified probability at least $`(ab)^2/4`$. No coefficients of (1) are supplied to the algorithm.

Use the [actual two width draws and change of law](when-four-site-switches-carry-the-entire-forced-sign-problem.md#forcing-exceptional-words-and-a-change-of-width). The preparation acts before inspecting the new rows. Verify the full transversal, solve those active rows in its product, verify the lifted word and evaluate the requested mask on all power positions with its actual polarity. Keep failures fair. The width one above the product dimension gives a conditional mean of at least $`(ab)^2/576-o((ab)^2)`$ on the specified singleton images. All tables are computed from the new print. The complete [row bank and arithmetic](one-witness-from-the-average-over-forced-histories.md#construction-cost), including inactive positions, must be handled on both polarities, retaining the work for a controlled inverse. Precision with norm error $`2^{-n}`$ over the call is enough here and costs polynomially many bits. The branch tests may all be copied coherently. In particular the upper estimate below uses the full clock with the same fair failures. It is no bound on a new prediction rule using the rejected work.

## A positive control with mass on every layer

For a register of length $k$, define
```math
 d_k(s)=\left((k+1)\binom{k}{|s|}\right)^{-1/2}.
```
For $`D=d_n`$ the overlaps $`a,b`$ are at least $`1/\sqrt{n+1}`$ and ratios across bounded shifts are polynomial. Consider the case in which, for each bit $i$, its disagreement with the unique answer guarantees a violated input check among checks using a fixed set of at most $q$ bits including $i$. Here $q$ is an absolute constant. The sets need not be given. The [directed out-neighbor examples](when-a-visible-walsh-kernel-cannot-supply-the-public-sign.md#a-proper-singleton) have $`q\le7`$ by taking two steps out. Each wrong bit either has no successor, has a successor with none of its own or lies on a forbidden path of ones.

In true zero coordinates the inverse Fourier series of $`D(e-av)`$ is
```math
 a\sum_s D_s^2(1-\chi_s).
```
Choose $s$ with probabilities $`D_s^2`$ and expose its bits in uniform order. Telescope the difference along the prefixes. For a prefix $p$ adding $i$, use $`\chi_p(1-\chi_{\{i\}})`$. Partition this term among the local failed checks by a fixed priority on the $q$ bits, taking zero on correct bits. Each part equals itself times its indicated $`h_c`$. Before multiplication by $`\chi_p`$ all coefficients together have absolute sum bounded by a constant depending only on $q$, since only $`2^q`$ assignments matter.

At each length $j$, each particular prefix has probability at most $`1/\binom nj`$, by symmetry. For a fixed Fourier mask $r$ there are only $`n^{O(q)}`$ possible prefixes within $q$ changes, and all their binomial denominators are within polynomial factors of $`\binom n{|r|}`$. Thus the averaged multiplier of each $`h_c`$ has coefficient at $r$ bounded by $`n^{O(q)}D_r^2`$. Divide its coefficients by $`D_r`$ to obtain $`z_c`$ in (1). The norm bound is polynomial. This argument controls the correction vector even when the direct sums of clause penalties have an expensive evolution.

## A connected printed input

Use one copy of [the selector construction on a square torus](why-a-short-certificate-can-reject-every-corrected-cut.md#the-actual-proper-input) with the single clause $`(x_1,x_2,x_3)`$. Call $`x_3`$ the bridge. Use two old active rows pinning $`x_1,x_2`$ to zero. The gate for violation of the clause therefore turns on at bridge zero. In that case the selected letters would satisfy incompatible star parities. At bridge one the gate is off and all auxiliary bits have unique values. Use side $r$ for the torus. This part, denoted by $A$, includes the bridge and has $`265r^2+5`$ bits.

On $N$ positions, comprising the bridge and $`N-1`$ new bits $Y$, add homogeneous parity triples. Choose $N$ even of order $`r^2`$. Fix a set of $`N/2`$ colored positions including the bridge. Use triples meeting it evenly whose kernel over the binary field is spanned by its indicator. Each triple is printed as the four proper clauses forbidding odd assignments. The bridge value determines the whole color word. Hence $T$ consists of the inactive selector, bridge one and the specified dense word. Every check is present in the actual primary failure system. The two pins are legal at old width two. The old source before the pins is satisfiable. Use the [full graph and switch lift](when-four-site-switches-carry-the-entire-forced-sign-problem.md#the-old-rows-determine-a-public-graph) on this bucket. The primary incidence graph can be connected and the lifted conflict graph contains triangles.

These checks have a simple direct bypass. On the recovered equations try each bridge position and value. Use the direct pins, infer two-bit exclusions from the two copies with either padding sign, and propagate the pinned implications and gate clauses. On the right guess this fixes the entire selector. Include any four forbidden patterns on one triple forming a parity class as a binary equation. Complete the resulting linear system when it has full rank, testing every candidate on the original checks. On the right guess it does have full rank, because the added triples have only the dense direction before fixing the bridge. Relabelings and complements preserve these inferences. This verification and the full sign call above cost polynomial time without the hidden split.

## The certificate obstruction at arbitrary visible weights

Extend linearly from characters to define $`\Phi`$ on all functions. On the selector take the **active** label, averaging the existing [free-letter substitution and small-cut moments](why-a-short-certificate-can-reject-every-corrected-cut.md#one-shared-moment-table) without any adjustment to a designated sign. Set the bridge and every $Y$ bit to zero. The first two bits are zero too. This formal law has $`\Phi(1)=1`$, $`|\Phi(\chi_s)|\le1`$ for all masks and
```math
 |\Phi(h_c\chi_s)|\le\epsilon_r=(19/24)^{(\lfloor r/8\rfloor-3)/582}
 \quad\text{for every check and every mask}. \qquad (2)
```

For clarity, under each substitution a violation is zero or a single forbidden three-edge pattern. A free letter in the character kills the latter term. With no free letter and at most $`\lfloor r/8\rfloor-3`$ hard edges, flipping the vertex star pairs opposite terms by the small-cut charge rule. For larger masks the functional on a pattern times a character has absolute value at most one by the eight-term indicator expansion. Before making the substitution, fold copies of the gate output that equals the first arm into that arm. Each remaining data or arm position has probability at least $`5/24`$ of supplying its own uncancelled free bit. A selector can enter at most $`194`$ such events and each event uses at most three selectors. The [disjoint selection argument](why-a-short-certificate-can-reject-every-corrected-cut.md#sparsity-survives-the-adjustment) gives (2) after averaging, since producing more than the indicated number of hard edges requires at least that many data or arm positions. This estimate is pointwise in $s$. One averaged functional works for every $s$, with no union bound over a multiplier's support.

Let $`u_s=D_s\Phi(\chi_s)`$, so $`\|u\|_2\le1`$. Each input column of $`G_c`$ at mask $s$ pairs with $u$ to give $`D_s\Phi(h_c\chi_s)`$. Consequently $`\|G^*u\|_2\le\sqrt C\,\epsilon_r`$ for $C$ checks. At the same time
```math
 \langle u,e-av\rangle
 = a\sum_s D_s^2(1-\chi_s(T)\Phi(\chi_s))
 \ge a d\min_s D_s^2 .
```
Indeed flipping just the bridge coordinate leaves the moment unchanged and negates the true character. Every summand in parentheses is nonnegative and their unweighted sum is $d$. We conclude
```math
 \|e-av-Gz\|_2
 \ge a d\min_s D_s^2-\sqrt C\,\epsilon_r\|z\|_2 . \qquad (3)
```
Thus whenever $a$ and $`\sqrt d\min_s D_s`$ are inverse polynomial or larger, even approximation to within half the first term requires exponential norm in $r$. This holds without any restrictions on Fourier degree or the ability to find the coefficients. For an exact expansion the same argument on functions says that the sum of the absolute Fourier coefficients in the multipliers of the $`h_c`$ is at least $`a d\min_s D_s^2/\epsilon_r`$. It is enough to apply $`\Phi`$ before dividing those coefficients by $`D_s`$.

Grant [Sokolov, STOC 2020, Theorem 4.2](https://jakobnordstrom.se/docs/publications/Sokolov20_SemialgebraicProofs.pdf#page=6) on the size of lifted Fourier proofs for compliant gadgets. [Zhang, Theorem 1](https://mailman.cs.uchicago.edu/mailman/public/cs/attachments/20220512/4b60dbad/attachment-0001.pdf#page=2) gives a total coefficient lower bound for the pigeonhole principle. The selectors and the sparse comparison here are from the earlier repository argument. The step needed for this projection is the simultaneous bound (2) after **averaging** the restrictions, including masks of arbitrarily high degree. A sparsity lower bound by itself does not control Euclidean norm.

A smooth spectral response with value one at zero and polynomial divided differences in the singular value would need a polynomial correction to approximate $`av`$ by the [singular-value calculation](when-a-visible-walsh-kernel-cannot-supply-the-public-sign.md#which-physical-operation-is-ruled-out). Equation (3) precludes this accuracy. It does not exclude an inverse-polynomial hit on its own.

## Actual passage at equal layer masses

Use $`D=d_{|A|-1}\otimes(1/\sqrt2,1/\sqrt2)\otimes d_{N-1}`$ on the nonbridge part of $A$, the bridge and $Y$, respectively. The split can be inferred from the added parity classes and their shared bit with the remaining clauses. In the selector every padded pair contributes two forbidden patterns of opposite parity on its scope. The unpadded rows alone have distinct scopes. Thus no four-pattern parity class occurs there. It is important that we now bound a physical operation and not all weightings. As before conjugate by the character of the true word. This makes every parity on the added part homogeneous. Keep all the other coordinates quantum.

### A sparse ball in the actual triple moves

For arbitrarily large $N$, we can impose the following three conditions simultaneously on the added triples.

1. Their graph on positions is connected, and their kernel is as specified.
2. Each position lies in $`O(\log N)`$ triples.
3. Every set of $`j\le J=\lfloor N^{1/10}\rfloor`$ triples has at least $`15j/8`$ distinct positions.

For a proof draw $`\lceil C_0 N\log N\rceil`$ independent uniform triples meeting the colored set evenly. Each has either three uncolored positions or a uniform colored pair and one uncolored position, with both types having probability bounded below by constants. For a proposed kernel vector with $u$ uncolored ones and minimum colored-side weight $v$ after adding the planted vector if necessary, an odd intersection has probability at least $`c(u+v)/N`$ for an absolute $`c\gt0`$. For $`u\le N/4`$ use a singleton on the uncolored side in the first type, and one of the $v$ with an uncolored zero in the second type. For larger $u$ use three uncolored ones. A union bound over weights gives full rank modulo the planted vector at large $`C_0`$. The uncolored triples alone connect all uncolored vertices by the same union bound on subsets of size at most $`N/4`$ hit exactly once. Every colored vertex occurs, by rank, and meets an uncolored vertex. The degree bound follows from a binomial tail and a union bound.

For the third condition put $`l=\lfloor15j/8\rfloor`$. An upper bound for the chance of a violating set of this size is
```math
 \binom{\lceil C_0 N\log N\rceil}{j}\binom Nl
     \big(C_1(l/N)^3\big)^j
 \le \big(C_2\log N\,(j/N)^{1/8}\big)^j
```
for fixed constants. Sum over the indicated $j$. The same property excludes repetitions. This draw proves existence only.

Each allowed move on $Y$-masks adds one triple with the bridge position erased. Denote by $`\mathcal S`$ the set at distance $J$ from zero in these moves. Then
```math
 \sum_{y\in\mathcal S} \binom{N-1}{|y|}^{-1}
      \le \exp(-\Omega(J\log N)). \qquad (4)
```
Indeed, use a shortest expression by $J$ distinct triples. Before deleting the bridge the number of odd positions is at least $`2(15J/8)-3J=3J/4`$. If the triples have $k$ connected components in their intersection graph, there are also at least $`2k`$ odd positions. Each singleton gives three, each pair at least two, and each larger component has the same $`3/4`$ bound per triple. Thus $`|y|\ge J/4+5k/4-1`$. For each $k$ the number of such expressions as unordered supports is bounded by
```math
 (C_3 N\log N)^k(C_4\log N)^{2J}2^J.
```
Choose ordered roots, the component sizes by a composition of $J$, and traversals of spanning trees in a graph of degree $`O(\log N)`$. Repeated counts are harmless. For $`|y|\le3J`$ the binomial coefficient is at least $`N^{(4/5)|y|}`$ for large $N$. Multiplying cancels $`N^k`$ and leaves $`N^{-J/5+4/5}`$ times $`\exp(O(J\log\log N))`$. This proves (4). The whole ball has size $`\exp(O(J\log N))`$ by counting words in the moves.

### Block contraction

The $A$ terms of $L$ act by a common positive semidefinite matrix $`L_A`$ at each $Y$-mask $y$. For a color triple of mask $m$, each forbidden atom $`b'`$ has Walsh matrix entry
```math
 (B_{b'})_{s,u}=\frac18(-1)^{(s\oplus u)\cdot b'}
        \mathbf1_{\{s\oplus u\subseteq m\}} .
```
Sum $`D^{-1}B_{b'}D^2 B_{b'}D^{-1}`$ over the four bad atoms. The only possible nonzero entries in row $s$ are the diagonal and the shift by $m$. Put
```math
 r_s=\frac1{16}\sum_{p\subseteq m}D_{s\oplus p}^2 .
```
Their entries are $`r_s/D_s^2`$ and $`-r_s/(D_sD_{s\oplus m})`$ respectively, by orthogonality on the odd assignments. At fixed $y$ both scalars are independent of the other masks, **including the bridge**, because its two weights are equal.

Use $`m'`$ for the projected move on $Y$. In the contraction $`I-L/R`$, the contribution from the second entry above moves by $`m'`$ and acts on the other system by the identity or a unitary bridge shift. Let the corresponding positive scalar be $`c_m(y)`$ and let $`b(y)`$ be the sum of the diagonal triple entries divided by $R$. Choose $R$ at least the sum of the bounds on the individual Gram norms. Thus the diagonal action $`(1-b(y))I-L_A/R`$ has norm at most $`1-b(y)`$. For $`u_j(y)`$ the norm of the **entire** vector at $y$ after $j$ successful steps, this proves
```math
 u_{j+1}(y)\le (1-b(y))u_j(y)+\sum_m c_m(y)u_j(y\oplus m').
```
The right hand scalar matrix fixes $`d_{N-1}`$ term by term in the generator. It is nonnegative. At time zero $`u_0(y)\le d_{N-1}(y)/d_{N-1}(0)`$, hence the same is true at every step. There is no division by the success probability.

The norm on $`\mathcal S`$ is consequently at most the square root of (4). Outside the ball of radius $J$ the initial vector vanishes. Every step there contracts the vector already outside and can import at most the norm on $`\mathcal S`$. After $P$ steps its norm is at most $P$ times the same bound. Inside the ball any prescribed Hadamard outcome on $Y$ has amplitude in vector norm at most the square root of the ball size divided by $`2^{(N-1)/2}`$, by Cauchy–Schwarz and total norm at most one. In particular the probability of the true $Y$ word, even disregarding $A$, is
```math
 \le \exp(-\Omega(J\log N))
```
for every polynomial $P$. This gives the same negligible bound for the forced signed mean with the specified verification and fair failures. It includes polynomially many fresh attempts or ordinary amplitude amplification on the verified outcomes, up to changing constants. This proof does not charge an arbitrary unitary mixing the histories, a polynomial in $L$ with large alternating coefficients or a new diagonal adapted to the sparse row basis.

## Verification and scope

The [executable test](../experiments/checking_separate_penalties_on_one_hidden_parity_component.py) at `a9678494f` and [finite contraction lemmas](../lean/ShiftedPenaltyBoundary.lean) at `877e7e1eb` replayed from a clean archive. Lean 4.19 at `--trust=0 -DwarningAsError=true` checked `ShiftedPenaltyBoundary.blocks`, `leakage` and `shell`, using `propext`, `Quot.sound` and, for the norm lemmas, `Classical.choice`. These cover block induction given the scalar bounds, accumulation from a small boundary and the combination of the two support inequalities. The random construction, substitutions and operator identities are handwritten.

* On the preceding eight-bit directed example the separate correction norm was $`2.975671`$. With $`19592`$ clean powers the hit was $`0.083348850`$, matching the exact projection to the displayed precision. The preceding test used a different diagonal and a different power rule, so only the combined change is tested here.
* The full guard check starts at the recovered old checks. It used $`2437`$ primary bits, $`10011`$ proper clauses and two pins, including $`300`$ color triples on $`48`$ positions. The direct bypass passed six sign and order changes. All $`32`$ active substitutions left exactly the intended forbidden patterns. The small grid tests the clauses and does not claim a useful numerical value in (2).
* The compressed graph replay replaces the selector by a single clause at the same pinned inputs. It uses $`37`$ clauses and two pins. The four-atom matrix identity held to $`2\cdot10^{-13}`$. Deleting just one term put Frobenius norm $`5.95884`$ outside the allowed off-diagonal moves. The scalar domination passed up to $`4096`$ steps, also with an extra noncommuting positive diagonal term on the left in a separate stress test. On this small input the genuine hit reached $`0.023013982`$.
* Finite shell counts on projected bases used up to $`255`$ bits. At distance three the largest count was $`2731135`$, with relative mass $`0.0001256876`$. These are finite illustrations. Basis selection can change the geometry. The proof of (4) uses the full printed family.

The site-level lift and public law are inherited from the earlier proofs, without a large new print of the entire guard. The obstruction concerns the two specified steps. No lower bound on general coherent reading, and no class implication, follows.
