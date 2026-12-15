# Why a return qubit cannot cover thirteen equality labels

**Independent reconstruction for NAMES, 15 December 2026.** I fixed the proposition from the [opening register](https://github.com/amcnamara/__research/blob/df536a6d2da14dc9ac2c28aa903eecd51ea779b5/OBLIGATIONS.md#claims) and the [specified control problems](../metrics/proof-reviews.md#does-the-two-way-converse-improve-published-mathematics) before reading the parent proof or its priority discussion. The target is [the claim at b7bf3bd11](https://github.com/amcnamara/__research/blob/b7bf3bd11dc01856ef799a4900055daf215f80b0/branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md). This note records the independent argument. A correct argument alone would leave priority undecided.

## Quantifiers

Fix a publicly known list of $N$ distinct labels. The protocol can depend arbitrarily on the list. Alice privately learns $j$, Bob privately learns $i$. For every ordered pair Bob must output the bit $`[i=j]`$ with certainty. The schedule is fixed and the only communication is the stated registers. In particular there are no free classical messages, abort flags or timings. Allow arbitrary local operations and any finite-dimensional prior joint state independent of both indices. There is no common bound on that dimension.

* In the order Bob to Alice and then Alice to Bob, with each message a qubit, the maximum is 12.
* In the reverse order it is four. If both qubits travel to Bob it is 16.

A shared random choice of protocol cannot improve these exact maxima. If every pair has error zero after averaging, the intersection of the finitely many probability-one sets of choices still has probability one. Use one such choice.

## Start with amplitudes

Take the Bob-first order. To display the dimension count let the message dimensions be $a$ and $b$ respectively, both positive. We later set both equal to two. Purify the starting state by giving a purifying register to one party. Dilate the channels to local isometries retaining their environments. Local preprocessing on Alice's side can wait until Bob sends since their initial operations commute. Bob can defer any operation on his retained registers until the reply. His last instrument can be represented by an isometry into the direct sum of its two answer spaces. Zero probability of a wrong output means that the whole component of the final vector there vanishes.

These reductions use established finite-dimensional facts. See Watrous, *The Theory of Quantum Information* (Cambridge, 2018), [Theorem 2.10](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=79), [Corollary 2.27](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=97) and [Theorem 2.42](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=117). Any unused space may be padded. For a fixed finite input list, only finitely many input support vectors and their finitely many transmitted coordinates are needed in each retained memory. The argument does not charge memory dimension as communication.

Use dual spaces on Bob's side. In chosen bases a joint pure state is the matrix of a linear map from the dual of Bob's space to Alice's space. Acting on Bob's ket index therefore acts by a **transpose** on the right of the coefficient matrix. Restrict the initial Alice space $H$ to the range of the initial amplitude $`M:Y\to H`$, where $Y$ is Bob's initial dual. Hence $M$ is onto, $`d=\dim H\ge1`$. Put $`U=H^a`$ and $`D=ad`$.

For Bob input $i$, the transpose of his first isometry is a surjection $`R_i:Z^a\to Y`$, with $Z$ his retained dual. Write $`e_t z`$ for the vector having $z$ in coordinate $t$ and zeros elsewhere. Define

```math
(V_i z)_t=M R_i(e_t z),\qquad
S_i=\mathop{\mathrm{im}}\nolimits V_i\subseteq U,\qquad s_i=\dim S_i .
```

The map from $`S_i^a`$ taking $`(v_t)_t`$ to $`\sum_t(v_t)_t`$ is onto $H$. For any $h$ pick $`(z_t)_t`$ with $`M R_i((z_t)_t)=h`$ and take $`v_t=V_i z_t`$. In particular

```math
a s_i\ge d,\qquad a^2 s_i\ge D. \qquad (1)
```

Alice's operation on input $j$ is an injection $`A_j:U\to W^b`$, where $W$ is her retained space. Write $`A_{j,k}`$ for the component sending basis index $k$ and take a linear left inverse $`L_j`$ of $`A_j`$. The amplitude after Alice's reply is

```math
F_{j,i}:Z^b\to W,\qquad F_{j,i}((z_k)_k)=\sum_k A_{j,k}V_i z_k .
```

Let $`P_i,Q_i:E\to Z^b`$ be the two blocks of the transpose of Bob's final isometry for yes and no, padding their domains to a common space $E$. Their images together span $`Z^b`$. Perfect correctness yields

```math
F_{j,i}P_i=0\quad(j\ne i),\qquad F_{i,i}Q_i=0. \qquad (2)
```

The maps $`P_i,Q_i`$ depend on Bob's input only. This matters when using the very same block against every Alice input. Equations (1) and (2) retain Bob's unbounded choice of memory. No assumption of a list of unitary encodings, a rank-one accept test or a separate referee enters.

## Four blocks and a common diagonal

For $`X\in U^{b\times b}`$ define a linear map

```math
T_j X = L_j\left(\left(\sum_k A_{j,k} X_{kc}\right)_{c=1}^b\right).
```

All tests have the same action on the diagonal embedding $`\Delta v`$ with $v$ on the diagonal and zero elsewhere. Namely $`T_j\Delta v=v`$. For any $`v=V_i z\in S_i`$ there is a single $X$ whose entries all lie in $`S_i`$ and for which

```math
T_j X=[j=i]v\quad\text{for every } j. \qquad (3)
```

Indeed choose $`p_c,n_c`$ with $`P_i p_c+Q_i n_c=e_c z`$ for each reply coordinate $c$. Set $`X_{kc}=V_i((P_i p_c)_k)`$. The inner sums defining $`T_j`$ are $`F_{j,i}P_i p_c`$. For $`j\ne i`$ these vanish. For $`j=i`$ the other term vanishes, so the sums are $`A_{i,c}v`$. The left inverse now returns $v$. These linear tests are used to count dimensions. The protocol does not need to implement them.

Choose any reference label $i$ and stack all maps $`T_j-T_i`$ for $`j\ne i`$. The kernel contains the diagonal, of dimension $D$. By (3), the image contains a separate copy of $`S_j`$ in each coordinate $`j\ne i`$. Hence

```math
(N-1)D/a^2\ \le\ \sum_{j\ne i}s_j\ \le\ (b^2-1)D . \qquad (4)
```

For $`a=b=2`$ this allows at most thirteen so far. At thirteen the image must equal the entire displayed direct sum, for **every** choice of reference. Using (3) at the reference label itself shows that the image contains $`(-v)_{j\ne i}`$ for each $`v\in S_i`$. Thus $`S_i\subseteq S_j`$ for every other label. Varying the reference proves all the supports equal to a common nonzero $S$.

Now stack all $`T_j`$ without subtraction, restricting their inputs to $`S^{b\times b}`$. By (3) the image contains $`S^N`$, impossible for $`N\gt b^2`$. The contradiction uses the fact that every entry of the witness in (3) belongs to the support. Surjectivity onto the individual coordinates alone would not yield it.

Consequently for $`a,b\ge2`$ the sharp integer cutoff in this argument is

```math
N\le a^2(b^2-1).
```

At equality in (4) the proposed number $`1+a^2(b^2-1)`$ would exceed $`b^2`$. For the qubit split, restricting a purported larger protocol to thirteen labels therefore also rules it out. When $`a=1`$ each support is all of $U$ by (1), giving $`N\le b^2`$ directly. When $`b=1`$ equation (4) permits only a singleton.

## Checking attainability and the direction of messages

A noiseless register of dimension $r$ can carry $`r^2`$ classical choices using a maximally entangled pair of local dimension $r$. Apply a cyclic shift and a phase from the discrete Fourier basis, then send one share. The $`r^2`$ joint states are orthogonal since the inner products are the normalized traces of relative unitaries. This is established dense coding, see [Bennett and Wiesner, 1992](https://doi.org/10.1103/PhysRevLett.69.2881) and [Werner, version 1, Theorem 1](https://arxiv.org/pdf/quant-ph/0003070v1#page=5).

In the Bob-first order partition the list into $`a^2`$ groups of at most $`b^2-1`$ labels each. Bob transmits his group. Alice returns the within-group index if she belongs to that group and the spare symbol otherwise. Use independent entangled pairs for the two messages. This attains twelve in the stated split. The construction is elementary once the classical alphabet sizes are available.

With both qubits travelling to Bob the one-message result at $`a=1,b=4`$ gives sixteen and dense coding attains it. Equivalently [Horn et al., version 2, Theorem 5 and equation (35)](https://arxiv.org/pdf/quant-ph/0501021v2#page=7) supply the zero-error code at local dimension four. Bob performs his own encoding and the referee's test locally. This is the positive control specified before the review.

If Alice sends a qubit first and Bob then sends one back, Alice has no remaining message. Her local operations after receipt cannot affect Bob's marginal. Bob can prepare and discard that last message locally. The same one-message argument at $`a=1,b=2`$ gives four and dense coding attains it. With an externally chosen fixed order, allowing the better of the two orders therefore gives twelve.

The group and index of a supplied input are freely available for a known finite list. When only public gates are given, the corresponding list may be unknown. This proof constructs no efficient rule for finding its ordering, preparing the input-dependent states from those gates or gaining the [required average correlation](../OBLIGATIONS.md#claims).

## Verification boundary

[InteractiveEquality.noThirteen](../lean/InteractiveEquality.lean) at `c2696b7b3` takes the operator version with thirteen labels and two coordinates per message. It assumes a field, nontrivial finite-dimensional $H$, surjectivity of $M$ and each $`R_i`$, injectivity of each $`A_j`$, joint surjectivity of each pair of final blocks, and the zero wrong amplitudes. It derives the dimension bound from those maps, including the equality case. It does not assume the supports have a particular rank. The main steps are checked separately.

* `four_times_range` proves (1).
* `apply_diag` and `lift_isolates` establish the diagonal and (3).
* `tight` and `shared` identify the exact image and common support at thirteen.
* `impossible` and `noThirteen` give the contradiction and compose the lemmas for the maps above.

The conversion of physical protocols to these linear hypotheses, attainability and the variable-dimension calculation are handwritten. No input indexing or computational construction is supplied by the formal theorem.

The [typed question](../metrics/lean-search-benchmark/captures/four-block-operator-rank-for-exact-equality.json) was recorded before local declaration search. The closest first local hits on block images and selector arms did not establish (3) or its dimension consequence. Reproduce with Lean 4.19.0 and a built Mathlib checkout at [`c44e0c8ee`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). From the repository root with `MATHLIB_PROJECT` pointing to a Lake project using that checkout, run

```sh
proof="$PWD/lean/InteractiveEquality.lean"
(cd "$MATHLIB_PROJECT" && lake env lean -t 0 "$proof")
```

The six printed declarations each report `[propext, Classical.choice, Quot.sound]`. No preprint bound is needed for this argument.

## Record before comparing with the parent

The initial forecast on the linked review ticket was that an entanglement-assisted rank or identification theorem, combined with a reduction of the first round, might already rule out thirteen. The first pass searched exact and zero-error interactive equality, one-way and simultaneous fingerprinting with shared entanglement, quantum identification with feedback, round elimination and the entangled log-rank bound. The identified general [Buhrman–de Wolf v2, Theorems 2 and 3](https://arxiv.org/pdf/cs/9910010v2#page=4) use total message cost. On the identity of order thirteen their numerical bounds permit two qubits or four classical bits. The simultaneous [Li et al. v1, Definition 2](https://arxiv.org/pdf/quant-ph/0606116v1#page=3) imposes local unitaries and a rank-one referee effect. Neither observation decides what can be derived from other results or from the proofs of these papers.

The first independent count used teleportation to two four-letter messages. The direct reconstruction above instead uses the two transmitted indices and their duals. The board records both derivations before the comparison with the parent proof. The [review record](../metrics/proof-reviews.md#does-the-two-way-converse-improve-published-mathematics) separates publication priority, correctness and usefulness for the main problem.
