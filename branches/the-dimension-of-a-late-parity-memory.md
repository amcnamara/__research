# The dimension of a late parity memory

[Erasing a rare word](when-the-erased-activation-sector-has-vanishing-weight.md) can save a growing factor of mutual information when one answer costs zero active query weight. With a hard qubit budget the saving is bounded by a constant number of qubits, even for exponentially small bias. There is a genuine exception at one qubit and three questions. Four ordinary calls improve the best free decoder.

## Input and price

Use the [signed experiment](a-late-parity-of-one-hidden-activation-word.md#input-and-statements). Write $`s=2^k`$ and $`r=s-1`$ for $`k\ge1`$. The word $x$ is uniform on $`\mathbb F_2^k`$. Each nonzero mask $j$ has a signed payload of public activations of sign $`y_j(x)=(-1)^{j\cdot x}`$, independently sampled given $x$. The two possible signs have disjoint supports. The encoder sees the full file. Afterwards the reader gets an independent uniform nonzero $j$, one use of the retained memory and coherent bit access to the entire file. The sign answer has correlation $`\beta=\mathbb E[y_j\,\mathrm{answer}]\gt0`$. On one fixed sign of the requested parity the conditional mean sum of squared active query amplitudes must vanish. Allow either orientation, any finite slot count, arbitrary interference after skips and unrestricted weight on the other sign.

Use one of the following budgets.

* Retain at most $b$ qubits, counting every readable record. Put $`D=2^b`$.
* Send at most $b$ qubits before the question to a reader with unlimited prior entanglement. Put $`D=4^b`$. This is a communication budget. The local space of the reader can be larger.

The physical message is a fixed register, with no extra side channel for its length or arrival time. Independent public coins can be fixed and the bounds averaged. File-independent local ancillas are free.

In both models a necessary condition is

```math
D\ \ge\ 1+r(1-\sqrt{1-\beta^2})\ \ge\ 1+r\beta^2/2.
\qquad (1)
```

With no fresh calls the first lower bound strengthens to $`1+r\beta^2`$. A classical record of

```math
m=\min\{k,\lceil\log_2(1+9r\beta^2)\rceil\}
\qquad (2)
```

bits suffices with no fresh calls. It uses $m$ stored qubits, or $`\lceil m/2\rceil`$ transmitted qubits with shared Bell pairs. Thus even discarding every fresh call costs at most six additional stored qubits. The conclusions include vanishing bias without a lower cutoff.

## From a parity to a full-word measurement

The comparison across models matters here. [Nayak and Salzman, version one, Theorem 1.1](https://arxiv.org/pdf/quant-ph/0206122v1#page=2) bound the chance of decoding a full uniform word after entanglement-assisted communication. A reader that can look up other parities after the question does not directly supply such a decoder. Use the pretty-good measurement of the **initial** ensemble. Its [conditional collision interpretation](https://arxiv.org/pdf/1807.01047v1#page=3) is standard. For the binary comparison we use [Audenaert and Mosonyi, version three, Theorem 3.1, equation (36)](https://arxiv.org/pdf/1401.7658v3#page=14). Their extra factor of one half over the older Barnum–Knill bound is important at small bias. We grant these results. The transfer below uses preservation of an entire matrix of cross inner products under the late calls.

Average the initial reader state given $x$ to obtain $`\rho_x`$. Write

```math
\omega=\mathbb E_x\rho_x,\qquad
\Delta_j=\mathbb E_x y_j(x)\rho_x,\qquad
c_j=\mathrm{Tr}\left[(\omega^{-1/4}\Delta_j\omega^{-1/4})^2\right].
```

Use support inverses and include $`y_0=1`$, so $`c_0=1`$. The pretty-good effects are $`\omega^{-1/2}\rho_x\omega^{-1/2}/s`$, completed arbitrarily off the support. Let $p$ be their full-word success. Orthogonality gives

```math
1+\sum_{j\ne0}c_j
=\frac1s\sum_x \mathrm{Tr}(\rho_x\omega^{-1/2}\rho_x\omega^{-1/2})
=sp\le D.
```

Indeed in dimension $D$ each summand in the success average is bounded by the trace of its effect. In the communication experiment the sender can sample the entire file given the word locally, so the entanglement-assisted decoding theorem applies before any fresh reads. In either case

```math
\mathbb E_{j\ne0} c_j\le z=\min\{1,(D-1)/r\}.
```

For each nonzero $j$ put $`\rho_\pm=\omega\pm\Delta_j`$. For Hermitian $Z$ we have

```math
(\mathrm{Tr}\Delta_j Z)^2
\le c_j\mathrm{Tr}\left[(\omega^{1/4} Z\omega^{1/4})^2\right]
\le c_j\mathrm{Tr}(\omega Z^2).
\qquad (3)
```

Use Hilbert–Schmidt Cauchy and the arithmetic mean bound on the geometric means of eigenvalues in a basis of $\omega$. Taking $Z$ to be the signed free response gives correlation at most $`\sqrt{c_j}`$. If $R$ is a projection killing the negative support, then $`\mathrm{Tr}(\rho_+R)/2=\mathrm{Tr}(\omega R)=\mathrm{Tr}(\Delta_jR)\le c_j`$ by (3). This also bounds the mass from which a reader could initiate a call on the positive sign.

## What the fresh calls preserve

Assume the negative sign is free. Use a unitary dilation of the circuit for each fixed request with its file-dependent call gates, keeping all obsolete records. Write each initial signed state as a matrix of weighted ensemble columns times its adjoint. Each column includes a particular input file in its specification, with no readable file label added. Every negative column has exactly zero active amplitude at every slot by nonnegativity. By induction the circuit with **any** file substituted gives that column the same output as the no-call isometry. Thus every cross inner product of a positive column and a negative column is preserved. Use the circuit of the positive column on both. Reversing signs gives the same result.

If the matrices of columns are $A,B$, the root fidelity of their two mixed states is $`\|A^*B\|_1`$ by polar decomposition. Hence the output ensembles before measurement have exactly the same root fidelity $F$ as the initial ones, even though same-sign overlaps can change. The response correlation on $j$ is bounded in absolute value by $`\sqrt{1-F^2}`$. Indeed choose purifications with overlap $F$ by aligning the column spaces via a singular value decomposition. Their trace distance is this square root and cannot increase on discarding registers or measuring.

The pretty-good effects for the initial **binary** ensemble are $`\omega^{-1/2}\rho_\pm\omega^{-1/2}/2`$. Expansion gives error $`(1-c_j)/2`$, so in particular $`0\le c_j\le1`$. By equation (36) above this error is at most $`F/2`$. Squaring the response bound therefore gives at most $`2c_j-c_j^2`$. Jensen on the squared correlation and then on this concave increasing function yields

```math
\beta^2\le2z-z^2.
```

This proves (1). The whole-word measurement used for the dimension bound never sees the query oracle.

## An encoder that needs no later calls

For any $`1\le m\lt k`$ keep the first $`m-1`$ bits and a quadratic bit on the suffix of length $`L=k-m+1`$. Use the sum modulo two of the products of consecutive disjoint pairs in this suffix, ignoring the last position if necessary. Answer the prefix exactly. On the suffix guess the stored sign times the sign of the same quadratic applied to the suffix request. Each pair contributes correlation $`1/2`$ by summing over the four inputs. An unpaired position contributes one for a zero request there and zero otherwise. Thus a fraction at least one third of nonzero requests gets $`2^{-\lfloor L/2\rfloor}`$ or better. The reader can answer every zero suffix exactly. Since $`2^{-\lfloor L/2\rfloor}\ge2^{(m-k)/2}/\sqrt2`$, it is useful to retain the actual fraction. For even $L$ the fraction is one. For odd $L$ the individual nonzero correlation equals $`2^{(m-k)/2}`$. In both cases the average is at least

```math
\frac13\sqrt{\frac{2^m-1}{s-1}}.
```

At $`m=k`$ retain the exact word. This proves (2). Each shared Bell pair permits two classical bits by sending one qubit after applying the corresponding Pauli, since the four received states are orthogonal. Dimension and communication are charged in separate experiments.

For purely classical advice there is no advantage at fixed alphabet from a free sign. Given the request, a classical record compatible with a negative file forces a no-call evolution for every file carrying that record. Any remaining record identifies the positive sign. The coherent case can behave differently.

## The exact one-qubit exception

Set $`k=2`$ with one stored qubit and no shared side information. Then $`y_3=y_1y_2`$. With no fresh calls the optimum is $`1/\sqrt3`$ by (3), attained by encoding the Bloch vector $`(y_1,y_2,y_3)/\sqrt3`$ and measuring its requested axis. With one free sign the optimum is

```math
\frac{(1+2c)\sqrt{1-c^2}}3,\qquad
c=\frac{\sqrt{33}-1}{8}.
\qquad (4)
```

Fix independent coins. Call a request paid if its average active weight is positive. A paid request requires a one-dimensional cheap support. Otherwise the cheap support would span the whole qubit and every call would be skipped. Two distinct cheap classes have a word in common, so two paid requests force the same ray on three words. That ray cannot activate on any request, since each cheap class contains at least one of the three. Even granting perfect identification of the fourth word, the other three give the same record and no calls. Each parity has absolute correlation at most $`1/2`$.

With just one paid request, relabel it as the first and put its two cheap words on $`|0\rangle`$. Let the two other words have averaged qubit states $A,B$ and let $p$ be the weight of $`(A+B)/2`$ on $`|1\rangle`$. The preserved fidelity on the first request equals $`\sqrt{1-p}`$. Hence that correlation is at most $`\sqrt p`$. On each free request the cheap pair cancels and the correlation is at most $`\|A-B\|_1/4`$. The Bloch vectors $u,v$ of $A,B$ have lengths at most one and axial sum $`2-4p`$. Therefore

```math
\|A-B\|_1^2=\|u-v\|^2\le4-(2-4p)^2=16p(1-p).
```

The mean is at most $`(1+2t)\sqrt{1-t^2}/3`$ at $`t=\sqrt{1-p}`$. It is maximized by $`4t^2+t=2`$ on the unit interval. Already $`t=3/5`$ gives $`44/75\gt1/\sqrt3`$.

To attain this bound choose either paying sign $`h\in\{-1,1\}`$. Put $`a=\sqrt{1-t^2}`$. Use the memory

```math
|\psi_x\rangle=
\begin{cases}
t|0\rangle+y_2 a|1\rangle & y_1=h,\\[0pt]
|0\rangle & y_1=-h.
\end{cases}
```

On the first request apply phase $`y_2`$ only on $`|1\rangle`$, then measure $`h(tX-aZ)`$ for Pauli matrices $X,Z$. For the other requests measure $X$ and $`hX`$ without calls. The respective correlations are $`a,ta,ta`$. The phase can be implemented by a finite reversible scan of the second history, with work uncomputed. The zero-weight branch skips the entire scan. The finite control below uses only four ordinary slots.

## Public check and limits

The [implementation](../experiments/hard_dimension_from_the_active_projections.py) and [replay](../experiments/check_hard_memory_on_signed_parities.py) use the tripartite shifts at two history bits, two entries per list and twelve digits. History zero is fixed. The others carry the three parities. At the first question we read the second history in arm zero, lists zero and one, entry zero, digits four and five. These are absolute clause positions, with the inactive offset restored as one. Each offset $a$ contributes the phase $`2a-1`$ by a controlled bit call and a fixed phase. Their product is $`y_2`$ on this promised family. On either trial the same four positions work.

* Across all four hidden words and $32$ rotations of the files, both physical trials yielded the required signs with $768$ verified logical lifts on $343$ names. The rotations check addressing, with no independence assumption in the pointwise phase identity. Sampling a fresh rotation independently at each history preserves it.
* Both paying signs gave correlation $`0.58672419768\ldots`$ at (4), versus $`0.57735026919\ldots`$ free. On the first question there are four calls with active weight $`4(1-c^2)`$ conditional on paying and zero otherwise. Averaging over questions gives $`4(1-c^2)/3`$ on the paying sign. This uses a different history, so denying such reads changes the test.
* The grouping bounds passed for $55$ pairs of word and memory lengths. At five bits the one-bit record given by the bit at position $x$ of `0x4327a86f` attains $`160/992`$ with a free majority decoder. This already beats the [previous twenty-call pilots](a-late-parity-of-one-hidden-activation-word.md#physical-entry-and-checks) at correlations about $0.132$ and $0.064$. They measured a smaller average information budget.
* The collision and fidelity checks also passed on $672$ parity tests with complex states including singular means. Sending a qubit with a shared Bell pair gives exact free recovery at two bits. For Schmidt weights $`0.9,0.1`$ the same Pauli encodings give pretty-good full-word success $0.8$. On five bits repeating the four states uniformly gives $0.1$. A nonuniform grouping changes this number, so the success cannot be computed just from the number of labels.

[Lean](../lean/HardParityMemory.lean) checks the scalar maximum, rational strict improvement, passive distance bound and final averaging step using Lean 4.19 at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The operator, communication and addressing arguments remain mathematical. These are resource comparisons on a prescribed source. They give no general SAT algorithm or class implication.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_hard_memory_on_signed_parities.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/HardParityMemory.lean
```
