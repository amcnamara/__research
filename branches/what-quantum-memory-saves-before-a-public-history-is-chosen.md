# What quantum memory saves before a public history is chosen

A reader may preprocess the entire signed input. Then a uniformly random history asks for **one** forced choice. Late coherent queries may range over the entire input, including the answers' two trials and every other history's data. On a family of the [fixed activation pairs](one-uniform-pair-for-all-clause-activations.md), sublinear late cost relative to the one-question degree bound leaves the full random access cost.

Take $r$ histories, a growing one-question input size $B$ and a degree parameter $D$ which can exceed $`B^{1-\epsilon}`$ for any fixed $`\epsilon\gt0`$. If the mean success is at least $p$, with $`1/2\lt p\le1`$, and the expected number of late queries is $`o(D)`$, the retained information on the forced distribution obeys

```math
\frac{I(X:M)}r \ge 1-H_2(p)-o(1).
```

Here $X$ denotes the whole activation input and $M$ all the reader's retained systems. Information and binary entropy are in bits. In particular this many bits per history are necessary as qubits of working memory across the reveal, or half as many qubits transmitted if the reader already holds independent entanglement with the preparer. A classical code with no late queries attains the first rate as $`r\to\infty`$, even with a worst-case requirement for every forced question. No relation between the growth of $r$ and the approximation error is needed.

The lower bound below is finite and applies as well to any pair of the four possible sets of answers. One consequence for a different distribution with **all four types present in the sampling law** is that $`o(r)`$ initial information still forces $`\Omega(D)`$ expected late reads on each type separately. This includes the two types with unrestricted answers. The law need not be efficiently sampled. The input has an efficient classical solver with time to scan it. There is no bound here against unrestricted polynomial time.

## What the prior bounds supply

* [Nayak, Theorem 2.3](https://arxiv.org/pdf/quant-ph/9904093v3#page=2) gives the entropy rate when answering from an encoding. The [cold parity](memory-before-the-address-of-a-cold-sat-parity.md) and [folded pivot](quantum-clause-information-before-a-folded-pivot-query.md) comparisons charge information before the question. Here the reader can go back to the original data after it sees the question. A message containing the answer XOR a separately readable fair pad has zero information about the answer and permits perfect recovery with one read. The measured quantity must include the information retained about the file.
* [Garg, He, Li, Papakonstantinou and Yang, Theorem 1.1](https://arxiv.org/pdf/2609.18024v1#page=2) obtain an amortized classical systematic data structure bound from min-entropy after partial assignments. Their guarantee is for answering the entire sequence with probability at least $`99/100`$. See also their discussion of exact classical help bits for direct sums of parities. We need a single response from a possibly consumable state, with error allowed on that response. Low-degree moment matching gives a different hypothesis from min-entropy after every restriction.
* [Hhan, Jo and Liu, Theorem 4.2(ii)](https://arxiv.org/pdf/2609.37467v1#page=20) bound decision advantage after salting in the quantum random oracle or permutation setting. With $S$ advice qubits and $r$ salts the additional term is of order $`\sqrt{2S(T_{\rm sample}+T+T_{\rm verify})/r}`$. Our conditional distributions need not be uniform oracles, and sampling and checking the marked predicate are not given at unit query cost. Even granting the entrance and dropping both overheads, that term alone would only require order $`r/T`$ advice for constant advantage when $T$ grows. Their operator moments motivate pricing ordered products. We use the degree **of the desired decision** and charge a fresh query on any salt, including the current salt.

These comparisons use the linked versions. No priority claim is assumed.

## One public body for all histories

Keep the [integer parameters and certificate](nearly-cubic-read-cost-from-one-indexed-monotone-term.md#uniform-parameters-and-the-size-bound) and the [high-error degree and signed laws](nearly-cubic-quantum-reads-to-preserve-one-public-choice.md#one-common-set-of-laws). Specifically, for fixed depth $K$, scale $t$ and $`\rho=(2/3)^{K-1}`$, use the Boolean function $f$ on $B$ outer bits and

```math
\tau=(K+2)t^{-2},\qquad
D=\left\lfloor B^{(1-2\rho/3)/(1+\rho)}\right\rfloor .
```

Choose $K$ large for the desired exponent. The individual-address case needs just a single column per outer bit with two owners. Fix the second owner's value to one and use the outer bit as the first owner's value. All larger inner groups and communication estimates can be omitted.

Let $`r=2^h`$. A history is the first $h$ original bits in little-endian order. The next bit is the requested branch. Each history $i$ has two independent lists $`x_{i,0},x_{i,1}`$ of length $B$ as input positions. In the list lookup at each leaf, append the $h$ history wires as the high address bits, before splitting the address three ways. Use stride $`L=2^{\lceil\log_2 B\rceil}`$. The old multiplication circuit allows for every bit pattern of the group register, so its output can have an extra high bit. Require that bit to be zero and drop it **before** appending the history. Only the valid groups and positions are attainable. Set unused positions to fixed constants unless testing a harmless pad. The checked choice is precisely

```math
b\text{ extends after }i\quad\Longleftrightarrow\quad f(x_{i,b})=1 .
```

All histories use **one** set of activated clauses. Only the numbered pin offsets change. A permission is the varying ternary right side. The quinary clause right side is unchanged. A fixed signed query position is constant or unary in one outer bit, including across every duplicate and both printed trials. No index into the packed list of active clauses is supplied. The sparse notation in the checker is for testing the exact default-filled arrays.

For fixed depth there are constantly many leaf requests per certificate. A three-way lookup on the combined address uses $`O((rB)^{1/3})`$ names. All public modular tables and comparisons still fit the old bound, so the original size is $`n=h+O((rB)^{1/3})`$. There are order $rB$ distinct variable slots and the corresponding lower size bound follows as well. The two public matrices are fixed by size. The full proper ternary alphabet has $`8\binom n3`$ entries. Each late call is an ordinary coherent bit read on these arrays with an address of logarithmic length. All other input-dependent data present before the history must be included in $M$. Computation and input-independent ancillas are free in this access model.

## A bound with no dependence on the number of corrections

Take the two probability laws $`\nu_0,\nu_1`$ obtained from the positive and negative parts of the degree dual, indexed by intended value. They agree in every real moment of degree below $D$. Write $`a_c=\Pr_{\nu_c}[f\ne c]`$, so $`a_0+a_1\lt2\tau`$. Write $`\mu_c`$ for each law conditioned on its intended value.

Pick two distinct types $u,v$ from $`00,01,10,11`$. A type records the truth values of the two lists. For one history choose a fair sign $Y$, selecting type $u$ for positive and $v$ for negative. Within the selected type $w$, draw the two lists independently from $`P_w=\mu_{w_0}\otimes\mu_{w_1}`$. Let $`P^0_w`$ use the original unconditioned laws instead. In particular $`u=10,v=01`$ forces opposite answers at the two signs. The two signed measures

```math
\sigma=(P_u-P_v)/2,\qquad
\sigma_0=(P^0_u-P^0_v)/2
```

have absolute mass at most one. The second kills every polynomial of total degree below $D$ on one pair by factoring monomials across its lists. Conditioning costs twice the discarded probability in the full absolute sum norm on measures. Telescoping the product measures gives

```math
\|\sigma-\sigma_0\|_1
\le a_{u_0}+a_{u_1}+a_{v_0}+a_{v_1}
\le 8\tau =:\delta .
```

There is no global conditioning step. Sample these corrected blocks independently $r$ times. Let the input be $X$ and the signs be $`Y_i`$. A preprocessor produces any finite-dimensional state $`\omega_X`$ on $M$ without knowing the requested index. A copy of any public seed used by the reader is in $M$, so independent coins are allowed. Arbitrary gates may depend on the index when it arrives. The preparer cannot send more data then.

For each index $i$, let $`A_i(X)`$ be the observable of a response in $`\{-1,1\}`$ from this state, with at most $T$ queries. One can also score an unfinished computation as zero. This is the difference of the corresponding positive effects, so its operator norm is at most one. These operators are defined **on arbitrary initial states** for every Boolean file, with no required correctness on files outside the promise. Enforce the budget in the procedure. By the [ordinary query polynomial argument](https://arxiv.org/pdf/quant-ph/9802049#page=5), every entry has degree at most $`2T`$. For instance apply the scalar statement to fixed pure initial states and recover entries by polarization. Deferred measurements or sums of unnormalized instrument branches preserve the bound. A further finite computation-time cutoff can be taken to infinity on the finite input and state basis, retaining unfinished outcomes.

Define the Hermitian response sum and its normalized signed mean by

```math
H=\sum_{i=1}^r Y_i A_i(X),\qquad
g=\frac1r\,\mathbb E\,\mathrm{Tr}(\omega_X H).
```

For any reference state $`\omega`$ independent of the file, and any $`\lambda\ge0,\ b\ge1`$, we claim

```math
\mathbb E\,\mathrm{Tr}(\omega e^{\lambda H})
 \le \left(\cosh z+(\delta+b^{-1})\sinh z\right)^r,
\qquad z=\lambda b^{2T/D}. \qquad (1)
```

**One ordered term.** For each word $`i_1,\ldots,i_j`$ keep the order in $`A_{i_1}\cdots A_{i_j}`$. Its trace against the reference has modulus at most one by the contraction bound. It has total degree at most $`2Tj`$ on the entire input. For each index used an even number of times integrate against the ordinary block law. At each index in the odd set $O$ integrate against $`\sigma`$. This accounts exactly for every factor $`Y_i`$. Expand only these odd measures as $`\sigma_0+(\sigma-\sigma_0)`$.

For a subset $`C\subseteq O`$ using the first summand, the integral vanishes if $`D|C|\gt2Tj`$. Indeed every monomial then has degree below $D$ on some index in $C$. Otherwise the absolute integral is at most $`\delta^{|O|-|C|}`$, using the pointwise contraction bound on the whole ordered trace, even on the unconditioned support. In either case an upper bound is

```math
b^{2Tj/D-|C|}\delta^{|O|-|C|}.
```

Sum over $C$ to get $`b^{2Tj/D}(\delta+b^{-1})^{|O|}`$. This is the step that permits an arbitrarily large number of corrected blocks. In particular a term with a few odd indices may survive by reading across histories, even if no single response alone has enough degree.

**Summing orders.** The exponential series converges absolutely since $`\|H\|\le r`$. For a vector of multiplicities $`j_1,\ldots,j_r`$ summing to $j$, the number of orders is $`j!/\prod_i j_i!`$. Counting these separate upper bounds cancels the exponential factorial. On each index the sum of even powers is $`\cosh z`$, and the odd powers contribute $`(\delta+b^{-1})\sinh z`$. This proves (1) without any commutation of responses or choice of a common measurement.

## From one spectral test to the amount of memory

Use $`\omega=\mathbb E\omega_X`$. For each fixed file, measure the two states $`\omega_X,\omega`$ in the same spectral resolution of $H$. This is a test in a proof and need not be acquired by the reader. Both the question types and $H$ are determined by the file on this support. Quantum relative entropy cannot increase by measurement, by [Petz, Theorem 1](https://arxiv.org/pdf/quant-ph/0209053v1#page=2). For the resulting classical distributions, tilt the reference probabilities by $`\exp(\lambda h)`$ at eigenvalue $h$ and use nonnegativity of relative entropy to that normalized law. Thus in natural units

```math
D_{\rm rel}(\omega_X\|\omega)
\ge \lambda\,\mathrm{Tr}(\omega_X H)
-\ln\mathrm{Tr}(\omega e^{\lambda H}).
```

All states of positive probability have support inside the support of their mean. The measurement can vary with the fixed file in this pointwise bound. Average the inequality, use concavity of the logarithm, and invoke (1) to obtain the finite estimate

```math
\frac{I(X:M)}r\ge
\frac{\lambda g-\ln(\cosh z+(\delta+b^{-1})\sinh z)}{\ln 2}.
\qquad (2)
```

For the forced pair take the signed response predicting its label, with an unbiased guess on any timeout. A capped success probability $p$ gives $`g=2p-1`$. With uncapped mean query cost $`\bar T=o(D)`$, stop before exceeding $`T=\lceil\sqrt{D(1+\bar T)}\rceil`$. The probability of altering a return is at most $`\bar T/T=o(1)`$. Hence $`g\ge2p-1-o(1)`$. Take $`b=\sqrt{D/\max(1,T)}`$ for large sizes. Then $`z\to\lambda`$ and $`\delta+b^{-1}\to0`$. Optimizing at $`\lambda=\frac12\ln(p/(1-p))`$ gives the claimed entropy rate. For $p=1$ first take any fixed finite tilt, then let it grow.

If memory is $S$ qubits, its information cannot exceed $S$. With independent shared coins condition on those coins, counting all file-dependent memory. If instead a preparer can send $S$ qubits to a receiver with arbitrarily large prior shared entanglement independent of the input, the receiver's old marginal carries no file information by no signalling. Adjoining the transmitted systems increases mutual information by at most $`2S`$, by the two bounds $`-S\le H(\text{message}\mid\text{other systems})\le S`$. This covers one-way transmission before the question with no later side channel. A free coherent encoding of an input-dependent address would violate the memory condition.

## Four measured costs on a common mixture

Independently give each history a uniform type among the four and use its corrected laws. Draw the requested history uniformly after preprocessing. For a measured event $E$ decided by the first $T$ reads let $e_w$ be its probability conditioned on the requested type being $w$. If $`T=o(D)`$, then for any two types $u,v$,

```math
\frac{I(X:M)}r \ge
\frac12\left[1-H_2\!\left(\frac{1+|e_u-e_v|}{2}\right)\right]-o(1).
\qquad (3)
```

To prove this, reveal in the analysis the set $J$ of histories of either selected type and the entire file outside $J$. These are functions of $X$. Conditional information averaged over these data is at most the original information by the chain rule. Inside $J$ the selected types are still independent and equiprobable. Keep the actual reader and condition all other queries to their fixed values. Use its event sign $`2\mathbf1_E-1`$ and apply the unnormalized form of (2) to each nonempty $J$, at the same parameters. For empty $J$ take zero. The mean number of terms is $`r/2`$. The summed correlation averaged over the revelations is $`(r/2)(e_u-e_v)`$, directly by summing the indicators at all positions with the two signs. Reverse signs when necessary. Optimizing in the limit proves (3), also for varying differences by passing to convergent subsequences.

In particular with $`I(X:M)=o(r)`$, every such event has asymptotically equal probability on all four types. Apply this to **returning each particular bit by the cap**. On the type forcing the other answer that probability is at most $`1-p`$ if each forced sign has success at least $p$. Hence on every type the probability of finishing by an $`o(D)`$ cap is at most $`2(1-p)+o(1)`$. A mean of $`o(D)`$ on any type even on a subsequence would contradict this via the same truncation. Each mean is therefore $`\Omega(D)`$. This statement assumes measured termination, with no correctness condition on a dead or flexible request. It does not assert an indistinguishability bound if the preprocessing can flag a single specially chosen exceptional history in advance.

## A matching uniform upper bound

In preprocessing, scan the printed positions, recover each slice and evaluate the bottom-up [term routine](../experiments/naming_a_multiparty_dnf_term_in_public_clause_activations.py) on both arms. Keep the forced answer wherever unique and assign an arbitrary bit elsewhere. This is polynomial in the file length. It does not require the hard distributions. Exact storage of the resulting $r$ bits handles $p=1$.

For fixed rational $`1/2\lt p\lt1`$, divide the bits into blocks of power-of-two length $m$ tending to infinity with $`m\le\log_2 r`$. For example use the greatest such power. For large $r$ this divides $r$. Use a common public covering of the $m$-cube by balls of radius $`a=\lfloor(1-p)m\rfloor`$. The ball volume $V$ is at least $`\binom ma`$. Greedily choosing the center covering most remaining points removes at least a fraction $`V/2^m`$ each time by averaging over centers. It takes at most $`\lceil(m+1)2^m/V\rceil`$ centers. Construction by exhaustive scans in $`2^{O(m)}`$ time is polynomial in $r$. Standard binomial estimates give at most $`m(1-H_2(p))+O(\log m)`$ bits per index of a center.

Independently choose a uniform cyclic displacement and a uniform $m$-bit mask. Apply the displacement to each block, then XOR the mask. Use the **same** two random choices in every block and store both just once. Encode each transformed block by a covering center. For a fixed input block the transformed word is uniform independently of the displacement. Given the transformed word, a fixed original coordinate is therefore uniform among its positions. The decoder undoes the transform and errs with probability at most $`a/m`$ at each individual coordinate, for every file. The seed uses $`m+\log_2 m=o(r)`$ bits. This is a single-question guarantee. Simultaneous success on every coordinate is not required. The lower rate is attained with zero late probes, and two classical bits can be sent per qubit using shared Bell pairs and the four Pauli encodings, since the resulting Bell states are orthogonal.

## Checks and limits

The [late layout](../experiments/selecting_a_late_history_on_one_public_activation_body.py) and [independent finite checks](../experiments/check_late_history_against_preprocessed_quantum_memory.py) use small parity arms purely as controls. Four conjunctions per arm compare a three-bit input against the four words of the chosen parity using literal copies or complements. Each raw entry remains unary. This test does not supply the growing degree statement.

* On $398$ names there are $`1570`$ common gate clauses and $768$ variable copies. The same clause body represents all four prefix requests without editing a clause. Across $128$ requests there are $56$ forced in either direction and eight of each remaining type. All $128$ resulting words pass both prime checks and fail after a changed prefix. The separate five-group, three-position control catches the extra address bit and accepts the correct sign when only the last group is active.
* The unreachable slot at public ternary position $`73695805`$ supplies the pad. Among $16$ cases the joint counts of message and answer are four in each cell. Reading the permission after the message recovers every bit.
* For two histories, let the first label be $`Y_0=(-1)^{x_1+x_2+x_3}`$ and the second an independent uniform sign. Use one reader qubit with Pauli matrices $`P_X,P_Z`$. Response zero uses $`(-1)^{x_1+x_2}P_X`$, implementable by one phase query on the two known addresses in superposition, reading their relative phase and measuring the qubit. Response one uses $`P_X`$ or $`P_Z`$ according to $`x_3`$ of the **first** history. Multiplying responses with their label signs in order $101$ has mean $`P_X`$. The same multiplicities in order $011$ give mean zero. The checker examines all $510$ orders through length eight and all $528$ attainable length and odd-set combinations on six labels through length $18$. At $`p=2/3`$ the limit lower rate is about $`0.0817042`$ bits per history. An eight-bit covering has $16$ centers and mean error $`365/2048`$ after the randomization.
* [Lean 4.19](../lean/LateHistoryOddTerms.lean) checks the degree pigeonhole step and the sum over all clean subsets at a fixed order, assuming the vanishing and individual mass bounds. In `price` use base $`b^{1/D}`$ and exponent $`2Tj`$. Both declarations pass trust zero with `propext`, `Classical.choice` and `Quot.sound`. The operator, law construction and entropy steps are mathematical arguments here.

```sh
python3 -B experiments/check_late_history_against_preprocessed_quantum_memory.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/LateHistoryOddTerms.lean
```

The proof prices retained information and later single-address reads. Neither a free full-mask phase nor arbitrary input-dependent gates after the preprocessing step have this degree cost. The lower bound is compatible with polynomial preprocessing and even linear classical storage in the number of questions. It supplies no separation of complexity classes.
