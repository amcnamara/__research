# Comparing two satisfying inputs over a bounded quantum channel

December 15, 2026. Working proof for `comparing-two-satisfying-inputs-over-a-bounded-quantum-channel`, families 947 and 885.

**Question.** A public Boolean circuit has exactly two satisfying strings. Give Alice and Bob one satisfying string each, drawn uniformly and independently from the pair. Bob must say whether they are equal. Can the public gates help them beat a random hash?

For $q\ge1$ qubits of total communication, shared entanglement and a fixed message schedule, the baseline success is $`1-1/(2\cdot4^q)`$. A uniform polynomial-time improvement by any inverse polynomial on **every** such circuit implies uniform quantum sampling of preimages for every supplied circuit under its own output law, and hence $`\mathrm{SZK}\subseteq\mathrm{BQP}`$. Even a polynomial circuit family giving the advantage implies $`\mathrm{NP}\subseteq\mathrm{BQP/poly}`$. Both implications require a polynomial gate preparation for each use of the prior. I have no such improvement.

The finite comparison below allows arbitrary local operations. It also prices communication in each direction. With two qubits going to Bob one can compare $16$ names perfectly. With one qubit each way one can compare exactly $12$. The [shared-state estimate](the-shared-state-behind-an-accurate-equality-test.md) prices the entanglement in an accurate one-way test. These are statements on a **fixed** public background. The two-witness transfer will need a comparison across many different backgrounds.

## Protocol and finite score

Fix a public background and $N\ge2$ distinct labelled strings. The players know the assignment of labels for the finite optimization. Their shared finite-dimensional state can depend on the whole background and list. It precedes both private inputs. Use a noiseless interactive protocol with publicly fixed message dimensions and order. Bob alone answers. Classical communication, early stopping signals and timing carry no additional free information. Local coins, coherent control and discarded systems are allowed. Write $a,u$ for the products of the message dimensions sent by Alice and Bob respectively. Set

```math
 A=a^2,\qquad U=u^2,\qquad D=AU.
```

Here $`D=4^q`$ for qubit communication. Let $`P_{ij}`$ be the probability of answering equal. Write $s$ for its mean on a uniform equal label and $b$ for its mean on **independent** uniform labels, including the diagonal. Choose an unordered distinct pair uniformly, then supply each party an independent uniform member of that pair. Success on this test is

```math
 p=\frac12+\frac{N}{2(N-1)}(s-b).
 \qquad (1)
```

With total dimension product $m=au\ge2$, allowing any split, the exact maximum is

```math
 p_*=\min\left\{1,1-\frac{N-D}{2D(N-1)}\right\}.
 \qquad (2)
```

It is also attainable on every hidden pair in the finite model, by a shared uniform random permutation of the names. With $a=1$ Bob's view is independent of Alice's label and the answer has success $1/2$. This includes no communication, agreeing with (2) at $D=1$. With $a\ge2$ we obtain the additional inequality

```math
 b\ \ge\ \frac{s^2}{D-U+s}.
 \qquad (3)
```

If $U\gt1$ and $s=1$, the inequality is strict. Thus the largest number of **perfect** names for these fixed products, optimizing order, is $`(A-1)U`$ for $U\gt1$ and $A$ for $U=1$. For a prescribed order the converse still applies. I do not have the exact optimal two-sided average at every fixed split.

### What the fingerprinting comparison supplies

[Horn, Scott, Walgate, Cleve, Lvovsky and Sanders, Theorems 5 and 6, (38)–(39)](https://arxiv.org/pdf/quant-ph/0501021v2#page=8) give the achieving code. Move their second sender and the referee to Bob's laboratory. For $`N\le m^2`$, use distinct Weyl encodings of half a maximally entangled pair of local dimension $m$. Otherwise take the Fourier matrix of size $m$ and on label $i$ multiply its entry at row $j$ and column $k$ by $`\exp(2\pi\mathrm{i}(j+mk)i/N)`$, starting indices at zero. This is a row phase and a column phase. Alice sends her encoded half and Bob projects onto the state for his label. The $`m^2`$ frequencies are distinct modulo $N$, so the average encoded density is $`I/m^2`$. Thus $s=1$ and $b=1/D$. This is a finite construction with no gate bound assumed.

[Li, Liu, Peng, Sun and Zhu, Definition 2 and Theorem 2](https://arxiv.org/pdf/quant-ph/0606116#page=3) give a one-sided lower bound in a model with local unitaries, transmitted shares and a rank-one acceptance test. In particular I grant the matching numerical bound in that setting. [Lalonde, Mande and de Wolf, Section 4.4](https://arxiv.org/pdf/2107.11806#page=11) give an assisted protocol for small error. These comparisons prompted testing the two-sided score directly with arbitrary effects, prior size and interaction. The searches also covered shared fingerprints, two-way equality, dense coding and identification with feedback. No priority claim.

One consequence of (2) covers simultaneous messages with arbitrary entanglement between the senders and an independent referee. Either sender can simulate the referee after receiving the other message. Use $m$ equal to the smaller dimension. With no false negatives, the minimum worst-case false positive probability is $`\max(0,(N-m^2)/(m^2(N-1)))`$, including $m=1$. The lower bound follows from the average and the upper bound is the original shared code with the permutation. This corollary requires the referee to have no additional shared resource with the senders beyond allowed public coins. Equation (2) itself uses the balanced score in (1).

## One teleportation transcript

Replace each message of dimension $k$ with teleportation using **fresh** maximally entangled shares and $`k^2`$ classical outcomes. For example the Bell basis is obtained by applying cyclic shifts and character phases to one side of the uniform entangled vector. Contracting an input against a fixed basis vector with the fresh pair transmits the input times a known unitary and the scalar $1/k$. Correct that unitary. This calculation is linear on a purification. Every fixed transcript has probability $1/D$ for every input and leaves the original protocol on its live registers.

Purify the original shared state into a local extension if necessary and restrict to its Schmidt supports. With the extra Bell pairs included write $\psi$ for the initial unit vector. Absorb fixed local ancillas into the operations. Fix one transcript. On each side feed in the prescribed incoming letters and require exactly the prescribed outgoing outcomes. The local trace-nonincreasing operations give effects $`A_i`$ and $`B_j`$ between zero and the identity, including Bob's final equal answer in $`B_j`$. The accept probability for the transcript on labels $i,j$ is

```math
 \langle\psi,A_i\otimes B_j\,\psi\rangle=P_{ij}/D .
```

Indeed after the classical letters are fixed the local branch maps act on different registers. No commutativity of different steps on one side is assumed.

One extra relation will matter. Let $T$ denote all of Alice's **sending** Bell halves, of dimension $a$. Then
```math
 \mathrm{Tr}_T A_i=I/a .
 \qquad (4)
```
To see this, feed Alice any state on the original support and all her receiving halves jointly. Supply the sending halves independently maximally mixed. Each required local Bell outcome has probability $`1/k^2`$ by freshness, even after earlier outcomes. The other local operations, with prescribed incoming letters, preserve trace. So the probability is $1/A$ on every such state, proving (4). This uses Bob alone answering.

Use bars for averages over labels. Set
```math
 F=D\bar A\otimes I,\qquad G=D I\otimes\bar B,\qquad
 H=D\,\mathbb E_i A_i\otimes B_i .
```
The last average pairs the same label on both sides. We have $0\le H\le F,G\le D I$, the two means commute, and in the state $\psi$
```math
 \langle F\rangle=U,\qquad \langle H\rangle=s,\qquad
 \langle FG\rangle=Db .
 \qquad (5)
```
The product of the means represents independent names. No averages over the other transcripts are needed.

### An order bound and a sharper scalar test

For $0\lt\lambda\lt1$ write $f,g$ for joint eigenvalues of $F,G$. Use zero at a zero denominator. As a quadratic-form inequality,
```math
 H\ \le\ K_\lambda(F,G),\qquad
 K_\lambda(f,g)=\frac{fg}{\lambda f+(1-\lambda)g}.
 \qquad (6)
```
For any test vector decompose it into $v+w$, in proportions $`(1-\lambda)g:\lambda f`$ on each joint eigenspace. The joint kernel can be put in either summand. Cauchy in the seminorm of $H$ bounds the quadratic form there by $`\langle v,Fv\rangle/(1-\lambda)+\langle w,Gw\rangle/\lambda`$. This gives (6), even for noncommuting $H$ and $F$.

At $\lambda=1/2$, $`H\le\sqrt{FG}`$. Thus $`s^2\le Db`$. For $D\ge2$ the function $`s-s^2/D`$ is increasing on the unit interval, giving (2) together with the achieving protocol. The stronger assertion $`H^2\le FG`$ can fail. Take the two rank-one qubit projections on $`|0\rangle,|+\rangle`$ as both local lists before scaling. The least eigenvalue of $`\bar A\otimes\bar B-(\mathbb E_i A_i\otimes B_i)^2`$ is approximately $-0.035097$.

For (3) assume $s\gt0$ since the other case is immediate. Put
```math
 r=\frac{Ds}{D-U+s},\qquad t=\frac rD,\qquad \lambda=\frac1{2-t}.
```
Since $A\ge4$ we have $0\lt t\le1/4$. On the joint spectrum,
```math
 fg+r^2(1-f/D)\ \ge\ r(2-t)K_\lambda(f,g).
 \qquad (7)
```
Equality occurs only at $f=g=r$ or at $f=D,g=0$. At $f=g=0$ the inequality is strict. Otherwise set $x=f/r$, $y=g/r$ and clear the positive denominator. The required polynomial is
```math
 \begin{aligned}
 p&=(xy+1-tx)(x+(1-t)y)-(2-t)^2xy\\[0pt]
 &=x(1-t)y^2+B y+x(1-tx),\quad
 B=x^2-(4-3t)x+1-t .
 \end{aligned}
```
Here $tx\le1$. If $x=0$ then $y\gt0$ and $p\gt0$. For $x\gt0$ and $B\ge0$ every term of the second line is nonnegative and zero requires $tx=1,y=0$. For $B\lt0$ complete the square,
```math
 4x(1-t)p=(2x(1-t)y+B)^2+
 (x-1)^2\big((2-7t+4t^2)x+t(1-t)-B\big).
```
The coefficient of the last square is positive. Equality now needs $x=y=1$. Averaging (7) and using (5)–(6) gives $`Db\ge r(2-t)s-r^2(1-U/D)=rs`$, proving (3). This is a quantitative feedback penalty for arbitrary errors. For example $`s-s^2/(D-U+s)`$ increases on the unit interval since $D-U\gt0$.

## The last perfect name

Suppose $U\gt1$, $s=1$ and equality holds in (3). Write $J=D-U+1$. Equality in (7) forces $\psi$ to live in the matched joint sectors $`(D/J,D/J)`$ and $(D,0)$. Since the local marginals have full rank on the chosen supports, on Alice's side
```math
 \bar A=Q+P/J,\qquad P+Q=I,
```
where $P,Q$ are the orthogonal spectral projections. On Bob's side $`\bar B=P'/J`$, where $P'$ pairs with $P$ in $\psi$. By (5) the $P$ probability is $J/D$. In particular it is positive.

Every $`A_i`$ is the identity on $Q$ since its average is, and $`B_i`$ vanishes off $P'$. Write $`A_i=Q+R_i`$ with $`0\le R_i\le P`$. All three quantities
```math
 \mathbb E_i\langle R_i\otimes I\rangle,\qquad
 \mathbb E_i\langle I\otimes B_i\rangle,\qquad
 \mathbb E_i\langle R_i\otimes B_i\rangle
```
equal $1/D$, the last by the matched support and $s=1$. Consequently the mean squared norm of $`(R_i\otimes I-I\otimes B_i)\psi`$ is at most zero by $`R_i^2\le R_i`$ and $`B_i^2\le B_i`$. Equality in both inequalities on the full marginal supports forces every $`R_i,B_i`$ to be a projection.

By (4) the reductions $`C=\mathrm{Tr}_T R_i`$ are identical. They are nonzero by the $P$ probability. Write $v=\mathrm{Tr} C$ for the common rank of $`R_i`$ and $w=\mathrm{rank} C$. Partial trace over dimension $a$ gives $w\le av$ by resolving a basis on $T$. Each range lies inside the support of $C$ tensored with $T$. Taking the mean and using $`\bar R=P/J`$ gives

```math
 Jv=\mathrm{rank} P\le aw\le a^2v.
```

This contradicts $J=(A-1)U+1\gt A$. In particular the endpoint cannot be attained even with a much larger prior. This proof of strictness alone gives no additional quantitative gap at the endpoint.

Perfect comparison on $N$ names has $b=1/N$. The strict bound therefore forces $N\le(A-1)U$. To attain it label each name by a row among $U$ rows and a column among $A-1$ columns. Bob densely sends the row first. Alice densely sends the column for a matching row, reserving her last symbol for different rows. Use independent entangled pairs. This proves the exact count. When $a=1$ only one name can be compared perfectly. No classical side channel is used.


## What an improvement on public circuits would give

Now give the players the same explicit Boolean circuit of length $L$. It has exactly two satisfying inputs. The hidden-pair experiment uses these two, without giving their list. The parties see the circuit, their own inputs and the public parameters. Allow a length-dependent budget of $q=q(L)\ge1$ qubits, padding unused communication. The order and dimensions are fixed before the inputs, possibly from the public background and shared coins. Any shared state must be prepared by the procedure before seeing the private inputs. Charge polynomial time **also** on circuits outside the promise, including fresh state preparation on every run. Each invocation has its own randomness and quantum registers.

Choose $2q$ independent uniform binary parity rows, including possible zeros, shared between the players. Alice transmits the resulting bits by dense coding on $q$ shared Bell pairs. Bob compares with his own parities. On any two distinct strings the collision probability is $1/D$, giving
```math
 p_0=1-\frac1{2D},\qquad D=4^q.
```
For one classical bit, shared randomness and no entanglement, a fixed seed partitions the words by the sent bit. Success is at most half plus half the chance the two bits differ, attained by comparing bits. Thus improving on $3/4$ in that model is equivalent to [separating two witnesses more often than half the time](how-well-can-an-arbitrary-filter-separate-two-witnesses.md). The quantum calculation below never assumes that a single run produces such a partition.

Suppose a uniform quantum polynomial-time protocol attains $`p_0+L^{-c}`$ for some fixed $c\gt0$ on **each** promised input of all sufficiently large lengths. Necessarily $`4^q\le L^c/2`$ at those lengths. Then for any supplied classical circuit $F$ on $n$ bits and uniform seed $X$ we can sample in quantum polynomial time with classical output, verifying any returned word and allowing failure, so that
```math
 d_{\rm TV}\big((F(X),\mathcal D(F,F(X),\epsilon)),(F(X),X)\big)\le\epsilon
 \qquad (8)
```
for any requested inverse accuracy given in unary. The following argument uses the [uniform training proof](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md). We specify what is held fixed, how to use a single stochastic comparison and why the training bound survives fresh quantum measurements.

### One prediction from a comparison

Consider any available sample law on a padded source circuit $C$ and one designated satisfying string $x$ of length $n$. The probability that $C$ has other witnesses is at most $\tau$. The predictor will see a fresh $C$ and a uniform mask $u$, with $x$ withheld.

* Use a size parameter $W$ dominating the sampling circuit size, $n$, $1/\epsilon$ and a large constant. Reserve enough space for the cell circuits below with up to $n+W$ rows. Use $`h=\lceil\log_2 W\rceil^2`$ tag bits and $`N=2^h`$. Use every coordinate and every binary pair sum. Each form selects one of two source slots according to its bit, using one shared $n$-bit register per form. The graph accepts if all selected slots accept. Its input consists of the tag and these registers. There are polynomially many gates in $W$, with unused gates retained. Pad to one common description length at least $W$, including all masks. Let $S$ be the number of slots rounded up to a power of two. Take a dyadic inverse polynomial $\gamma$ at most the guaranteed improvement, so that $1/(2(N-1))\le\gamma/8$ by the minimum padding. Put $\rho=\gamma/(2S)$ and require $\tau\le\rho/64$.
* Fill every slot independently with a sample and mask. The slot circuit on $z$ is $C(z)\land[u\cdot z=\beta]$. Initially set $\beta=u\cdot x$. Each tag has a designated full word, using the selected designated strings. Fix the whole background **before** picking a uniform distinct pair of tags. By (2) the initial expected comparison score on this pair of designated words is at most $`p_0+1/(2(N-1))`$. Extra witnesses cause no difficulty here.
* Require each tag coordinate on which the pair agrees to have that value. Among coordinates where it differs choose one pivot and require the pair sum of each other differing coordinate with that pivot to take its common value. These requirements leave exactly the two tags. Implement each by flipping $\beta$ at the forbidden slot. Do this in fixed slot order, with skips, over $S$ steps. Neither designated word reads any changed slot. On clean draws there are precisely two solutions at the end, so the final expected score is at least $`p_0+\gamma-S\tau`$, allowing zero whenever any source is ambiguous.

Draw a uniform step. Save as classical data the pair, step and samples with their masks for all other slots. The two designated words can be computed from these data at a changed step. Given the challenged $C,u$, choose a uniform $\beta$, insert that slot, construct the full public circuit, and run the comparison once. Supply the players independent uniform choices from the known pair. The experimenter knows if they coincide, so observes the correctness bit $`T_\beta`$. Return
```math
 B(C,u)=(2\beta-1)(2T_\beta-1).
```
This has mean equal to the success probability with bit one minus that with bit zero. Use a fair sign at skips. All public computations, including any auxiliary gate evaluations, use the actual challenged circuit. The unchanged part needed for the private inputs is just the source string at each **selected** slot. No simulator must prepare a common quantum state in two different worlds.

Multiplying by $`(-1)^{u\cdot x}`$ gives in expectation exactly the change from the positive to the flipped slot. By telescoping,
```math
 \mathbb E B(C,u)(-1)^{u\cdot x}\ge
 (1-1/N)(\gamma-\gamma/8-S\tau)/S\ge\rho . \qquad (9)
```
Here we generated the two tags independently and used a fair sign when they coincided. This avoids an unbounded rejection loop. The stated contamination and minimum padding give the last inequality.

With probability at least $\rho/2$ over a saved rule and fresh example the correlation over masks and fresh measurement outcomes is at least $\rho/2$. Decode by the [Goldreich–Levin procedure](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) as in the training proof. Save a fresh random binary matrix with $n$ rows and the least $k$ columns such that $`2^k-1\ge16n/\rho^2`$. Try every guess for the parities of $x$ on these columns. For each bit of $x$ use the nonzero column combinations, shift each by that unit vector, and take the sign of the mean of the answers multiplied by the guessed combination characters. At the true guess, after multiplying by the actual bit sign, the mean has expectation at least $\rho/2$. Distinct combinations give pairwise independent uniform masks before shifting, and the comparison outcomes are freshly and independently generated conditional on the masks. One may use the same table of answers for every guess. Variance and a union bound give failure probability at most $1/4$ for the true guess. Verify candidates in $C$ and take the first passing one. Subtracting $\tau$ for ambiguous examples, the probability of returning the designated word **on a unique example** is at least $\rho/8$ under the original law. This averages over creation and invocation of the rule. It does not require estimating any success probability.

### Sampling without a count

Here are the training bounds for this stochastic version. Assume $n\ge1$, $0\lt\epsilon\le1$, and choose dyadic $\eta$ in $[\epsilon/32,\epsilon/16]$. Set
```math
 d=\left\lceil\log_2\frac{256}{\eta\rho}\right\rceil,\qquad
 H=n+d,\qquad B_0=2^{2d+2}.
```
The reserved layout suffices since $d=O(\log W)$. A decoder is a priority list of the saved classical rules. Each invocation tries them with fresh quantum computations until one verifies. The cell $C$ at width $j$ is $[F(z)=y]\land[Mz=v]$ with $j$ uniform independent binary rows of $M$. For a fixed list and a supported $y$, let $m$ be the unknown number of preimages. Denote by $`s_j`$ the probability of a verified hit at uniform $v$, and by $`r_j`$ the probability of returning the actual uniform preimage $x$ when $v=Mx$. For each particular $x$, its masses in these two events are the same retrieval probability averaged over $M$, multiplied by $`2^{-j}`$ and $1/m$ respectively. Thus $`r_j=2^j s_j/m`$ even with randomized evaluation.

Generate an attempt by sampling $x$ uniformly and setting $y=F(x)$. Let $b$ be the highest positive width through $H$ with a hit in $`B_0`$ independent ordinary trials per width, default zero. From $H$ down to $b$ inclusive, use fresh planted cells and return the first cell and $x$ where the old list misses $x$. Write $\pi$ for the emission probability. At or above $`j_*=\lceil\log_2 m\rceil+d`$ the sum of ambiguity probabilities is at most $`2^{1-d}`$. A miss selected below it requires both no ordinary hit there and a planted success there. The probability of this is at most $`2^{d+1}/(B_0+1)`$ by the retrieval identity and independence conditional on $y$. Hence when $\pi\ge\eta$ the conditional ambiguity rate is at most $`3\cdot2^{-d}/\eta\le\rho/64`$.

Generate $S$ independent samples from attempts, with cap $\lceil4S/\eta\rceil$ per sample. Append a rule if all succeed, otherwise leave the list alone. Conditional on the old list, when $\pi\ge\eta$ the probability of availability is at least half and the saved examples then have the desired law. For a **fresh** attempt, couple the two lists by identical old outcomes in each corresponding trial, including the old quantum measurements. This is a coupling of classical output probabilities. The extended list runs each old rule only once. No quantum register is reused. At a selected unique miss, the old list failed and the new rule has the chance in (9) and its decoding bound, averaged over that selected law. The selected improvement is included in the sum of improvements of the pre-drawn planted trials. Earlier answers always have priority. Thus $`V=\mathbb E_y\sum_{j=0}^H r_j`$ increases in conditional expectation by at least $(\rho/16)(\pi-\eta)$. Stop uniformly before $R$ iterations for the next power of two $R\ge16(H+1)/(\rho\eta)$. Summing and using $V\le H+1$ gives $\mathbb E\pi\le2\eta$. Costs stay polynomial since saved samples do not require regenerating earlier lists.

At deployment recompute $b$ from ordinary probes and put $`Q=\lceil2B_0/\eta\rceil`$. A planted miss at $b$ would imply emission somewhere, giving $`\mathbb E(1-r_b)\le2\eta`$. By the [deployment estimate](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md#sampling-at-deployment), $`2^b/m\gt Q`$ has probability at most $\eta$ and $`r_b\lt1/2`$ has probability at most $4\eta$. Otherwise $`s_b\ge1/(2Q)`$. Use $\lceil2Q/\eta\rceil$ fresh ordinary trials there, returning the first hit or failure. Timeout on this good event costs at most $\eta$. The per-seed identity gives the planted seed law conditioned on successful retrieval for any hit. Dropping that conditioning costs at most $`1-r_b`$. Total error is at most $8\eta\le\epsilon$. This proves (8). A zero-input circuit can be handled directly.

Apply (8) to a fair mixture of two given sampling circuits. The expected absolute conditional bias of its selection bit equals their total variation distance. Fresh runs estimating that bit and then averaging the absolute biases give the [same additive estimate](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md#statistical-distance) in quantum polynomial time. [Sahai and Vadhan, Theorem 3.1](https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf#page=13) give the stated promise-class consequence. The sampler here is quantum. The [private verifier argument](forecasting-the-private-tape-from-a-simulated-view.md) uses a classical sampler on classical circuits. In particular (8) alone does not provide that hypothesis or uniform search on an arbitrarily rare output.

### Classical advice and a quantum tester

With polynomial-size quantum circuits and classical advice the weaker uniformity still allows the [finite minimax argument](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#charging-the-full-output-circuit). Take arbitrary distributions on uniquely satisfiable sources and on empty sources, with common arity and padding. Fill all slots with independent draws of the former and replace the marked ones by independent draws of the latter. No parity masks are needed. The same initial and final bounds give a positive inverse-polynomial gain at a step. Fix the pair, other sources and unmarked witnesses by averaging. Success on the pair tests the challenged circuit, accepting more often in expectation on the empty law.

Take as payoff the difference of those two acceptance probabilities on an empty and a unique source. Any distribution on such pairs has the two marginals just handled. Finite minimax therefore gives a mixture of classical descriptions of quantum tests with a uniform inverse-polynomial gap. Sample and fix polynomially many rows preserving this gap on every description by concentration and a union bound over exponentially many strings. A polynomial-bit threshold separates the largest unique-side mean from the smallest empty-side mean. Repetition with fresh quantum executions estimates the fixed mean to a small fraction of this gap. All descriptions, including preparation circuits, are classical advice. [Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) and amplification now suffice. Unsatisfiable sources stay empty in every trial. A satisfiable one gives a unique source in some trial with high probability and any other accepting trials are harmless. Make promise errors smaller than the reciprocal trial count by a sufficient constant factor. This proves the stated nonuniform inclusion. No unpriced quantum advice is used.

## Checks

[The protocol and slot test](../experiments/teleporting_the_two_witness_comparison.py) uses one-way dimensions $2,3,4$ and explicitly contracts all $16$ teleportation paths on ordered inputs from two interactive lists of sizes $19,17$. It also checks no communication and the failed squared inequality. The three-bit tag circuit uses six forms and $13$ raw bits. All $28$ tag pairs and $112$ signed expectations gave mean scores $13/14,13/14,1$ under a finite enumerator which detects the final population. On three signed layouts of $17983$ names, $70083$ to $70085$ active clauses, all $36$ tests passed and four completions stayed fixed. [The threshold checks](../experiments/checking_the_last_name_and_the_shared_state.py) include $2317$ rational tests with $12$ equalities, perfect lists of sizes $12,32,27$ and their single-duplicate controls. The enumerator is only a finite test.

[ComparingTwoNames](../lean/ComparingTwoNames.lean) checks the geometric estimate with the spectral reduction supplied, several intermediate loss inequalities and the local extraction identity. [PairedNameThreshold](../lean/PairedNameThreshold.lean) checks the sharp scalar comparison, calibration, rank contradiction and stability estimates. The protocol, operator reductions, algorithm and class implications remain written proofs. A clean archive reproduced both outputs byte for byte. Lean 4.19 checked thirteen declarations at trust zero with `propext`, `Classical.choice` and `Quot.sound` as the only reported axioms. Run from the repository with NumPy and the adjacent Mathlib checkout.

```sh
python3 -B experiments/teleporting_the_two_witness_comparison.py
python3 -B experiments/checking_the_last_name_and_the_shared_state.py
(cd ../math && lake env lean -t0 -DwarningAsError=true ../pnp/lean/ComparingTwoNames.lean)
(cd ../math && lake env lean -t0 -DwarningAsError=true ../pnp/lean/PairedNameThreshold.lean)
```
