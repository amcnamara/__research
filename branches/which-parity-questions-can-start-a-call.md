# Which parity questions can start a call?

[One qubit on three questions](the-dimension-of-a-late-parity-memory.md#the-exact-one-qubit-exception) can profit from four fresh calls even when one sign must have zero active weight. On the seven questions of a three-bit word this stops. Any fixed one-qubit encoder and reader pair that pays at all does worse than a suitable free encoding. This persists at every larger word length.

For growing memory a second comparison is useful. An encoder has already been run, and the reader can either use the memory directly or look up further data. How much can fresh calls add **on that same encoding**? There is a transition when the dimension reaches the square root of the number of possible words. A weighted support bound explains why.

## Statement and model

Use a uniform word of $`k\ge2`$ bits, denoted by $x$, $`s=2^k`$, $`r=s-1`$ and every nonzero linear mask $j$, with answer sign $`y_j(x)=(-1)^{j\cdot x}`$. In the [signed experiment](a-late-parity-of-one-hidden-activation-word.md#physical-entry-and-checks) the encoder sees the entire file of parity payloads before a fresh uniform request $j$. The reader gets a single state of dimension at most $D$ including all file-dependent records. It can use ordinary coherent bit calls at any absolute position in the file and return a sign. Fix either sign to have zero average sum of squared active amplitudes. The other sign has no limit on this weight or on the finite number of slots. Independent shared randomness can be conditioned on and supplied to both readers. Hard dimension here bounds the actual memory available after encoding. A small message to a holder of unrestricted entanglement does not give this bound.

Define gain as the difference in mean signed correlations between the late reader and the optimal free decoder on its initial memory. Write $G$ for the supremum of this gain over permitted encoders and readers. For $`2\le D\le s`$ put

```math
B=\min\left\{\frac{D^{3/2}}s,\sqrt{\frac D s}\right\}.
```

Then

```math
B/400\ \le\ G\ \le\ 4\,\frac{s}{s-1} B.
\qquad (1)
```

The lower bound uses only four slots on an explicit family of public files. The upper bound charges even arbitrarily tiny **nonzero** amplitudes when locating possible calls. It holds for any promise supporting the prescribed signs. The lower bound can use a longer reversible scan on a different promise with perfectly decodable signs. At $`D=1`$ no call is possible. For $`D\ge s`$ the order is constant, by using dimension $s$ and the trivial upper bound one.

For $`D=o(\sqrt s)`$, the additional correlation is negligible compared with the [best free scale](the-dimension-of-a-late-parity-memory.md#an-encoder-that-needs-no-later-calls) $`\sqrt{D/s}`$. For $`D\gtrsim\sqrt{s}`$ the additional correlation on some encodings has that entire order. This last assertion allows the optimal free decoder to change its measurement. It must keep the encoding. The comparison of the globally best encoders is separate.

## A sparse support bound for sign matrices

Let $H$ be any matrix of signs. Give its rows and columns independent laws $p,q$, discarding zero weights. Write

```math
\lambda=\left\|\mathrm{diag}(\sqrt p)\,H\,\mathrm{diag}(\sqrt q)\right\|^2
```

for squared operator norm. Suppose a complex matrix $L$ has rank at most $D$, with every nonzero entry in the plus positions of $H$. Then

```math
\Pr_{x,j}[L_{xj}\ne0]\le\lambda D^2.
\qquad (2)
```

Flipping any columns of $H$ leaves $\lambda$ unchanged. This is a bound on the mass of a subset allowed to have holes. [De Wolf, version three, Theorem 3.3](https://arxiv.org/pdf/cs/0001014v3#page=13) relates quantum nondeterministic communication to minimum rank for a given exact nonzero pattern. Here we control the size of the pattern when only one forbidden side is specified. [Diakonikolas, Kane and Tzamos, version one, Theorem 2.1](https://arxiv.org/pdf/2107.05582v1#page=7) gives the generalized Forster transform under strict inequalities for subspace mass. We use that idea with complex coordinates, charging all columns touching the chosen subspace before quotienting. We include the short scaling argument to specify the strictness and the field. A first comparison by the [sampling lemma, Lemma 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol051-socg2016/LIPIcs.SoCG.2016.40/LIPIcs.SoCG.2016.40.pdf#page=5) on independent parity masks would sample a basis of only $k$ questions. The spectral argument uses the whole table.

Represent each row by a vector $v_x$ in a space of dimension $d$ at most $D$, and columns by linear forms. Delete zero rows. At each step use original weights on the remaining rows, of total mass $m$. Choose a subspace $W$ maximizing the ratio of captured mass to positive dimension. Break ties by least dimension. Such a space can be chosen among spans of subsets. Write $a$ for its captured mass and $l$ for its dimension. Then $`a/l\ge m/d`$, and every nonzero proper subspace of $W$ has strictly smaller mass per dimension.

Apply a common change of coordinates on $W$ and normalize the captured vectors to unit vectors $u_x$ so that

```math
\sum_{x\ \mathrm{captured}} p_x u_x u_x^*=(a/l)I.
\qquad (3)
```

Here is a derivation. On captured labels put $`b_x=l p_x/a`$. These weights sum to $l$, and every nonempty proper subset has weight strictly below its span rank, including full-rank proper subsets. Minimize

```math
\log\det\left(\sum_x e^{t_x}v_xv_x^*\right)-\sum_x b_x t_x
```

on the zero-sum hyperplane. In decreasing order of the coordinates $t_x$, take a greedy basis. Its count on each prefix equals the rank of that prefix. The determinant expansion includes its term, a fixed positive squared absolute minor times the exponential of the sum of its chosen coordinates. After subtracting the weighted sum, summation by parts leaves each consecutive gap multiplied by the strictly positive prefix surplus. Over the finitely many orders the minimum such surplus is positive. Thus the objective grows to infinity with the range, and has a minimum. The single-label case is immediate. Translation invariance makes the full derivative zero there. If $S$ is the matrix inside the determinant, this gives $`e^{t_x}v_x^* S^{-1}v_x=b_x`$. Normalize $`S^{-1/2}v_x`$ to obtain (3).

Call a remaining column incident if its form does not vanish on all captured vectors. Put

```math
A_j=\sum_{x\ \mathrm{captured}}p_x H_{xj}u_xu_x^*.
```

An incident form in the new coordinates vanishes at every minus row of this sum. Its representing vector is an eigenvector of $A_j$ with eigenvalue $`a/l`$ by (3). Applied entry by entry, the norm defining $\lambda$ gives

```math
\sum_j q_j\|A_j\|_F^2\le
\lambda\sum_{x\ \mathrm{captured}}p_x\|u_xu_x^*\|_F^2
=\lambda a .
```

Thus the total column mass incident here is at most $`\lambda l^2/a`$. Charge **all** its nonzeros on the remaining rows, paying at most $`\lambda ml^2/a\le\lambda dl`$. Delete those columns and the captured rows. Every surviving form annihilates $W$ and descends to the quotient. Its entries on the remaining rows are unchanged. This reduces dimension by at least $l$. Summing over the stages proves (2).

For instance, include the zero column as well and take the full binary inner product sign table. Equation (2) implies rank at least $`\sqrt{(s-1)/2}`$ for either exact sign support, since $`\lambda=1/s`$ and each side has mass at least $`(s-1)/(2s)`$. This is of the right order. Split a word as $`(a,b)`$ and a mask as $`(c,d)`$ in two nearly equal parts. The matrix

```math
(-1)^{a\cdot c} \ \pm\ (-1)^{b\cdot d}
```

has precisely the chosen support at rank at most $`2^{\lfloor k/2\rfloor}+2^{\lceil k/2\rceil}`$. The proof of (2) also handles subsets of either support where the nonzero values have no size or phase guarantee. This partial-support case is what a paid call needs.

## From possible calls to added correlation

Give a word $x$ its average state $`\rho_x`$ over files conditioned on that word. Fix a request $j$. Suppose the negative sign is free. Let $`R_j`$ project off the span of every cheap state support, and put $`w_{xj}=\mathrm{Tr}(\rho_x R_j)`$. Every file, even a positive one, skips all calls on that span. Indeed every cheap input has exactly zero active amplitude at each slot. Replacing the oracle at the first slot does nothing to such a vector. Induct through the slots and extend by linearity. This proof allows interference of call and skip in later steps.

The pattern $`w_{xj}\gt0`$ has a complex representation of rank at most $D$. For each $x$ take a generic vector in the support of $`\rho_x`$, and for each $j$ a generic vector in the range of $`R_j`$. Their inner products are nonzero simultaneously on all required pairs, since each required nonvanishing excludes a proper algebraic set among finitely many. Thus (2) bounds the probability of possible activation.

Let $`\omega=\sum_xp_x\rho_x`$. On its support write $`Z_x=\omega^{-1/4}\rho_x\omega^{-1/4}`$ and $`c_j=\|\sum_xp_xH_{xj}Z_x\|_F^2`$. Here is the weighted analogue of the [initial collision budget](the-dimension-of-a-late-parity-memory.md#from-a-parity-to-a-full-word-measurement).

```math
\sum_jq_j c_j
\le\lambda\sum_x p_x\|Z_x\|_F^2
\le\lambda\sum_x p_x\mathrm{Tr}(\omega^{-1}\rho_x)
\le\lambda D.
```

The second step uses the arithmetic mean inequality in the eigenbasis of $\omega$, followed by $`\rho_x^2\preceq\rho_x`$. Since $`R_j`$ annihilates every negative state, (3) of that same comparison gives $`\sum_xp_x w_{xj}\le c_j`$. Indeed the left side equals both the ordinary and the signed expectation of the projection.

A free reader can replace each call by identity. On a pure component the output vectors then differ in norm by at most twice the norm projected by $`R_j`$, since the isometries agree on its kernel. A sign expectation differs by at most twice this distance. Average over components and use Cauchy twice. The gain is at most

```math
4\mathbb E\sqrt{w_{xj}}\le
4\sqrt{\Pr[w_{xj}\gt0]\mathbb E w_{xj}}
\le4\lambda D^{3/2}.
\qquad (4)
```

If the positive sign is free, reverse all signs in the support argument. This comparison even permits a known free orientation for each request. With balanced columns, the [initial fidelity estimate](the-dimension-of-a-late-parity-memory.md#what-the-fresh-calls-preserve) also bounds the entire correlation by $`\sqrt{2\lambda D}`$. It applies since the two sign ensembles have equal prior probability.

For uniform parity masks $`\lambda=1/r`$ by orthogonality. This proves the upper side of (1). For the [population with half of each sign](a-late-answer-from-a-fixed-population-of-forced-signs.md) at $r$ positions, $`\lambda=1/(r-1)`$. Indeed the column correlations are one on the diagonal and $`-1/(r-1)`$ off it. Equation (4) applies there too, with no claim that the next construction attains that bound.

## A matching construction with two labels

Choose powers of two $`N\ge2`$ and $`T\ge1`$ with $`TN^2\le s`$ and $`T(2N+1)\le D`$. Use two binary subvectors $a,b$ of alphabet size $N$ and a prefix $w$ with $T$ possibilities, ignoring any other bits. Store the prefix classically and, on mutually orthogonal labels, prepare

```math
|\psi_{ab}\rangle=\frac{\sqrt3}2|\bot\rangle+
\frac1{2\sqrt2}\big(|A,a\rangle+|B,b\rangle\big).
```

Consider the $`T(N-1)^2`$ requests supported on those selected bits with nonzero restrictions $c,d$ to the two subvectors and arbitrary prefix mask $e$. Write $`\chi_c(a)=(-1)^{c\cdot a}`$. Let $h$ be the paying sign. Rotate the following unit direction to a single call wire, keeping the blank intact.

```math
|q\rangle=\frac1{\sqrt{2N}}\left(
\sum_i\chi_c(i)|A,i\rangle+
h\chi_e(w)\sum_i\chi_d(i)|B,i\rangle\right).
```

The amplitude is $`(\chi_c(a)+h\chi_e(w)\chi_d(b))/(4\sqrt N)`$. It vanishes exactly on the required cheap half, and elsewhere it equals $`\chi_c(a)/(2\sqrt N)`$. On this wire alone apply the phase $`\chi_c(a)`$ by querying the history with mask $c$ and all other coordinates zero. This is a different mask because $`d\ne0`$. A signed measurement of $h$ times the exchange of the blank and the wire, with fair output on the orthogonal complement, gives correlation $`\sqrt{3/N}/4`$. Each of the four slots described below has conditional active weight $`1/(4N)`$ on the paying half of this request.

The optimal free correlation is the trace norm of the signed mean of the initial states. At fixed $w$, both masks being nonzero kills all but the two opposite cross terms between the labels. Each is a rank-one matrix between the two normalized character vectors with coefficient $`\chi_e(w)/(8N)`$. Thus the free optimum is $`1/(4N)`$. Attain the free optimum without any calls on every other request. The gain is

```math
\frac{T(N-1)^2}{s-1}
\left(\frac{\sqrt{3/N}}4-\frac1{4N}\right).
\qquad (5)
```

For $`D\ge5`$ take $N$ to be the largest power of two no larger than

```math
\max\{2,\min((D-1)/2,s/D)\},
```

and take $T$ to be the largest power of two at most $`D/(2N+1)`$. Then $`DN\le 2s`$, so both allocations fit. Also $`N\ge\min(D,s/D)/5`$ and $`T\ge D/(5N)`$. The difference in parentheses in (5) exceeds $`1/(8\sqrt N)`$. Hence (5) is at least $`D\sqrt N/(160s)`$, enough for (1).

At $`2\le D\le4`$ use the [two-bit encoder](the-dimension-of-a-late-parity-memory.md#the-exact-one-qubit-exception) with cosine $`3/5`$ and ignore all other bits. On its three supported questions the mean gap increases by at least $`44/75-1/\sqrt3`$. The contribution after averaging all requests is at least $`3(44/75-1/\sqrt3)/r\gt 8/(400s)`$. No activation is needed away from those three requests.

## Why one qubit stops improving the best encoder

This section permits the free reader to change **both** its encoding and its measurement. Fix all shared randomness. Suppose some request has positive mean weight. Each such request forces the supports of its cheap words to share one ray, by the zero-activation argument above. Any two distinct binary masks are independent, so their cheap halves intersect. All these rays coincide. Choose their common state to be $`|0\rangle`$. Only words with the paying sign simultaneously on every paid request can differ from this ray. The exceptional set is nonempty or no call could activate. It is an affine space of size $`n=s/2^t`$, where $t$ is the binary rank of paid masks.

On that set let $p$ be the average weight on $`|1\rangle`$. Each of the $`s/n-1`$ nonzero masks in the paid span is constant on the set. Its correlation is at most $`2n\sqrt p/s`$. Indeed all outside inputs produce the same pure state after dilation with the fixed no-call isometry. This is also how an initial $`|0\rangle`$ would evolve on any exceptional file for that request. For a paid request this follows from the cheap support. For an unpaid request the occupied vectors all evolve by the no-call isometry. Thus the trace distance from the outside state is at most $`\sqrt p`$ on average, using the pure-state formula and Cauchy. Subtract the common outside score, whose signed mean is zero.

The remaining requests are unpaid. Restricted to the exceptional set they give all nonconstant characters of its translation space, each repeated $`s/n`$ times up to sign. Write $v_x$ for the Bloch vectors on this set. The constant background cancels. Each correlation is at most $`n/s`$ times the length of the corresponding normalized Fourier coefficient. Parseval bounds the sum of squared lengths over nonconstant characters by $`1-(1-2p)^2=4p(1-p)`$, since the mean has axial coordinate $`1-2p`$. Thus the mean correlation over all requests is at most

```math
\frac{2\sqrt p}{s-1}\left(1-\frac ns+\sqrt{(n-1)(1-p)}\right).
\qquad (6)
```

A free encoder has correlation $`1/\sqrt s`$ at every request. Use the equatorial Bloch vector identified with $`i^{|x|}`$, with $i$ the imaginary unit and $`|x|`$ Hamming weight. Its Fourier coefficient is a product of factors $`(1\pm i)/2`$, all of modulus $`1/\sqrt2`$. Measure on the axis given by that coefficient.

For $`s\ge16`$ the numerator of (6) is at most $`2(1-n/s)+\sqrt{n-1}`$, using $`2\sqrt{p(1-p)}\le1`$. This increases until at least $`n=s/2`$ and there is $`1+\sqrt{s/2-1}\lt\sqrt{s}-1/\sqrt{s}`$. At $`s=8`$ use (6) directly. For $`n=4`$, put $`u=\sqrt{3(1-p)}`$. The strict inequality reduces to $`8(1+2u)^2(3-u^2)\lt147`$, checked by completing squares. For $`n=2`$ the numerator is at most $`97/40`$, splitting at $`\sqrt p=19/20`$. For $`n=1`$ it is at most $`7/4`$. Numerically the largest bound at three bits is about $0.353128$ versus $0.353553$ attained freely. This proves that paying cannot improve the optimum at any $`k\ge3`$. A seed on which no call is used already has a free decoder. At one bit a free qubit can be exact. Two bits are therefore the only word length with strict improvement at one stored qubit.

## Physical test and checks

Use [the four signed positions](the-dimension-of-a-late-parity-memory.md#public-check-and-limits) at the different history selected by the first half of the mask. The tripartite tables have two entries per list and twelve binary digits. On the first arm, entry zero, the two lists numbered zero and one have values $`16u`$ and $`48-16v`$ for two-bit $u,v$. Either $`u=v`$ or their binary representations differ at exactly one position. Digits four and five of these two numbers have even joint parity in the first case and odd in the second. The product of their four individual signed activation readings is the required sign. Both marker trials use the same four absolute clause locations. Each direction phase uses the ternary reading with default one, converted to a sign as in the linked test. Each address is a function of the public layout and the mask alone. The integer address length is logarithmic in the explicit number of rows. The zero history is fixed. This four-call conclusion is specific to these payload laws. Sampling a longer source and computing a sign by full scan would charge that entire scan, including uncomputation.

The [dimension calculator and reader](../experiments/counting_nonzero_calls_in_a_parity_word.py) and [signed replay](../experiments/check_parity_calls_on_small_subspaces.py) check both orientations. Between three and six hidden bits the host sizes are $368,393,442,491$ names. There were $112,480,1984,8064$ verified logical lifts respectively, including both marker tests and every nonzero history at every hidden word on a seeded payload sample. The derived phase identity holds for the whole promised support.

* At six bits, $`N=8`$, $`T=1`$, allocated dimension $17$, all $49$ eligible requests pay exactly on the required sign. The mean gain is about $0.094767$. At $`N=4`$, $`T=4`$, the classical prefix changes the paying orientation for individual directions and the mean gain is about $0.088004$. For every eligible request the replay computed the unrestricted free trace norm directly.
* In a separate complex example with $16$ labels in four dimensions, successive flats have sizes $8,4,4$ and dimensions $1,1,2$. Each orientation allows $16$ potentially activating pairs. Counting all remaining rows for the first incident column groups charges $28$ or $20$ pairs. This tests the need to project after removing columns. The full set of vectors is far from isotropic.
* The constants in the allocation were tested at every integer dimension from two through the word count for word lengths two through twelve. The flat free response was checked directly through ten bits.

[Lean 4.19](../lean/SparseParityAccess.lean) checks the strict polynomial inequality at $n=4$ for three bits, the two-mask bound there, monotonicity and the large-size scalar comparison, at trust zero using `propext`, `Classical.choice` and `Quot.sound`. The spectral, geometry and query arguments remain mathematical. No claim of priority, unrestricted SAT lower bound or class implication is intended.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_parity_calls_on_small_subspaces.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SparseParityAccess.lean
```
