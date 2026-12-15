# A weak late answer after skipped queries recombine

The [measured stopping estimate](the-information-price-of-a-weak-late-answer-at-expected-cost.md) charged every physical oracle invocation. Its example with $`1/128`$ total squared query amplitude and two invocations separates that count from a different clock. Here we allow the component that queried to interfere with the component that skipped, and charge just the **squared norm of the active component** at each call.

Let $X$ contain $r$ independent instances of the [same balanced decision law](the-information-price-of-a-weak-late-answer-at-expected-cost.md#inputs-and-comparisons). Prepare a quantum state $M$ from the whole file. Reveal a fresh uniform index, allow an arbitrary finite quantum algorithm on that state and the whole bit oracle, and require average success $`(1+\beta)/2`$ or better on that one answer. There are no later messages. Use the same definitions for private randomness, accessible records and prior entanglement as in the measured argument. Let $L$ be the expected total active weight, averaged over the file, question and reader. The number of invocation slots is separate and can be arbitrarily large.

**Information bound.** Write $A$ for the certified query adversary value on the given law. For arbitrary $`0\lt\beta\le1`$,

```math
L=o(\beta^2 A)
\quad\Longrightarrow\quad
I(X:M)\ge(1-o(1))r F(\beta),\qquad
F(z)=1-H_2((1+z)/2). \qquad (1)
```

The leading information price is sharp. Storing each independent sign through an independent binary symmetric channel gives exactly this information with zero active weight. With no prior information, the geometric mean of the two conditional weights must be at least $`\beta^2 A/4`$. On an optimal adversary law a coherently controlled computation reaches average weight $`O(\beta^2 A)`$ at small bias. There is **no corresponding positive lower bound on each sign separately** independent of the slot count, even at perfect accuracy on the signed finite tests below.

## Which prior arguments apply

The charge is [Belovs and Yolcu, version one, Definition 4.1](https://arxiv.org/pdf/2301.02003v1#page=12). We grant their [Theorem 7.5 and equations (7.7)–(7.9)](https://arxiv.org/pdf/2301.02003v1#page=26) on converting a query history into a circuit with a controlled number of calls. The auxiliary input in that transformation depends on the file. We need to start it at zero, keep the original quantum memory intact at entry and control both the resulting score error and the new total weight. This is why just using the cap version of the [ordered product estimate](the-quantum-adversary-cost-of-a-late-public-choice.md#one-late-question) loses a factor when $`\beta`$ shrinks. A cap $`o(\beta A)`$ and error $`o(\beta)`$ from a square-root conversion error would together impose $`L=o(\beta^3 A)`$ by that route.

For prescribed input laws on each side we grant [Ben-David and Ebtehaj, version three, Lemma 6.12](https://arxiv.org/pdf/2610.06835v3#page=53) as before. The average here is for one independent late question after retaining a single state about the data. In particular a repeated-sample test on inputs with one common answer has different quantifiers.

## Shortening a reader without its auxiliary input

Fix a question, a file $X$ and a unit initial memory vector $`\xi`$. Purify any reader, including its ancillas, using a common workspace. Each oracle application acts on a designated active summand and as identity on the rest. Let $`V_X\xi`$ be the terminal state, and let $`q_X\xi`$ be the direct sum over all original slots of the vectors entering the active summands immediately before the corresponding queries. Its squared norm $`l=\|q_X\xi\|^2`$ is the actual weight on this state.

One call on the auxiliary direct sum applies every original query to its respective summand by a superposition of addresses. Then run the reader's fixed gates, replacing the original queries by swaps of the active components with the corresponding components in the auxiliary space. On an exact starting auxiliary vector $`q_X\xi`$ each swap puts the correct postquery vector into the workspace and returns the prequery vector to its place. Thus the combined operation maps

```math
(\xi,q_X\xi)\longmapsto(V_X\xi,q_X\xi).
```

This is the circuit instance of the cited conversion. The swap circuit is input independent apart from the one query. All auxiliary positions, ancillary dimensions and swaps are charged to the simulation if actual gate time is considered. No claim that the gate count is bounded by the weight is needed.

Choose any integer $`K\ge1`$. Spread a single input coherently across $K$ orthogonal external positions, each with vector $`\xi/\sqrt K`$. Use one shared auxiliary space. Apply the operation to each external position in turn. Starting the auxiliary component at $`q_X\xi/\sqrt K`$ would convert every position exactly and preserve the auxiliary vector. The ideal vector for this comparison need not be normalized.

Start it instead at zero. The full vector difference stays of norm $`\sqrt{l/K}`$ by unitarity. Just before each call, the active norm is therefore at most $`2\sqrt{l/K}`$, including contributions from both the exact auxiliary component and the error. The first call acts on zero and can be omitted for every input and memory state. Project the external outputs onto the uniform position vector and give score zero on its orthogonal complement, including any remaining auxiliary component. This projection incurs no postselection. The projected vector differs from $`V_X\xi`$ by at most $`\sqrt{l/K}`$. A Hermitian contraction on the output therefore has score error at most $`2\sqrt{l/K}`$, by subtracting the two quadratic forms.

The shortened reader starts with the original memory and clean workspace. Its number of calls $T$, mean weight $`L'`$ and correlation $g$ obey

```math
T=K-1,\qquad L'\le4L,\qquad g\ge\beta-2\sqrt{L/K}. \qquad (2)
```

Here $T$ counts available slots after omitting the first. The inequalities extend by spectral decomposition and Cauchy–Schwarz to the actual ensemble of mixed states. The construction does not receive a purification of an unknown input. It works linearly on the one given register.

## A one-sided charge on a coherent query

This step uses the [similarity calculation](the-information-price-of-a-weak-late-answer-at-expected-cost.md#control-of-both-live-vectors) with a different bound on the signed anticommutator. In particular it does not invoke the measured conclusion. For the shortened reader set

```math
x=(e^{S/2}-1)T/A\le1/10,\quad S\gt0,\quad
c=xe^x,\quad C=2e^{2x}-1,\quad \tau=\tanh(S/2).
```

Include the formal file register. As in the earlier calculation let $`D_i=(I-\Gamma_i)/2`$ and $`D=\sum_i D_i`$, where $`\Gamma_i`$ acts on the requested coordinate. Use $`Y_s=e^{sD/2}Ye^{-sD/2}`$ for $`|s|\le S`$. For question $i$ write $`B_i=V^*(P_i\otimes Z)V`$ for the shortened reader's sign times score on the initial register. Here $V$ is its isometry, $`P_i`$ the sign on input $i$ and $Z$ the score contraction. Stack the prefixes projected onto the active summands in a map $W$ and set $`N_i=W^*W`$. The expectation of $`N_i`$ on an actual file and state is the active weight for this question. Write $`R_i=(B_{i,s}+B_{i,-s})/2`$.

The prefix telescope only needs the transformed oracle error to vanish on its inactive summand. It gives $`\|(W_s-W)\psi\|\le c\|W\psi\|`$ as before. Each call is a direct sum of one-coordinate blocks and the active projection commutes with $D$. Recombination after that call does not affect this estimate. For a unit vector $`\psi`$ and its expectations,

```math
\mathrm{Re}\langle N_{i,s}\rangle\ge \langle N_i\rangle/2,\qquad
\|R_i\|\le C\cosh(s/2).
```

Consider now the two defect terms of the backward anticommutator for a query $Q$ and future signed observable $Y$,

```math
[\Gamma_i,Q^*]YQ,\qquad Q^*Y[Q,\Gamma_i].
```

The first term has a live projection on the left, the second on the right. The other side may include the skipped component because $Y$ can connect the two summands. The bound on each transformed term before inserting prefixes remains $`2 e^S e^{2x}/A`$, by the [local query commutator and the remaining suffix](the-information-price-of-a-weak-late-answer-at-expected-cost.md#the-signed-response). Stacked over the $T$ slots the unrestricted prefix norms on either sign of $s$ are bounded by $`\sqrt T e^x`$. The active prefixes have stacked norm at most $`(1+c)\sqrt{\langle N_i\rangle}`$. Cauchy–Schwarz thus gives

```math
|\langle\{\Gamma_i,R_i\}\rangle|
\le \frac{4e^S e^{3x}(1+c)}{A}\sqrt{T\langle N_i\rangle}
\le \frac{8e^S}{A}\sqrt{T\langle N_i\rangle}.
```

For arbitrary $`b\gt0`$ set $`H=\sum_i(B_i-b N_i)`$. In the [decreasing similarity](the-information-price-of-a-weak-late-answer-at-expected-cost.md#a-decreasing-similarity), with $`d=\langle D\rangle/r`$, the anticommutator contributes at most half the bound above at each position. The scalar inequality

```math
4uv-bv^2/2\le 8u^2/b,\qquad
u=e^S\sqrt T/A,\quad v=\sqrt{\langle N_i\rangle}
```

therefore gives

```math
\mathrm{Re}\langle H_s\rangle/r
\le2C\cosh(s/2)\sqrt{d(1-d)}+\frac{8e^{2S}T}{bA^2}.
```

The extra summand is independent of $s$. Integrating it over the same interval of length $`\lambda`$ and applying the same spectral test on each file yields

```math
\frac{\ln2}r I(X:M)\ge
\lambda\left(g-bL'-\frac{8e^{2S}T}{bA^2}\right)
-\frac{\ln\cosh(C\lambda)}{\tau}.
```

Minimize the two losses involving $b$, using limits at zero cost or zero slots. Their sum at the infimum is $`4e^S\sqrt{2T L'}/A`$. Optimize over $`\lambda\ge0`$ and insert (2). In bits the result is

```math
\frac{I(X:M)}r\ge \frac1\tau F\left(
 \frac{\tau}{C}\left(
 \beta-2\sqrt{L/K}-8e^S\sqrt{2T L}/A
 \right)_+\right). \qquad (3)
```

Let $`p=L/(\beta^2 A)\to0`$. Take $`S=-\ln(p)/2`$ and $`K=1+\lfloor A e^{-S}\rfloor`$ for small positive $p$. Then $`x\le p^{1/4}`$. The two losses in (3) total at most $`(2+8\sqrt2)\beta p^{1/4}`$. This also works for $`K=1`$. At zero cost take $`K=1`$ and let $S$ grow. Continuity and strict positivity of the extension of $`F(z)/z^2`$ yield (1) even at vanishing bias. The weights need only be small in the actual ensemble. No assumption on the weight under the independent reference state was used.

## What two different costs can hide

With input-independent memory let $`L_+,L_-`$ be the mean weights conditional on the requested sign. Write $`p_\pm`$ for the probabilities of returning positive under those respective conditions. A useful comparison, independent of any slot cap, is

```math
\sqrt{L_+L_-}\ge\frac{A}{2}
 \left(1-\sqrt{1-(p_+-p_-)^2}\right)\ge\frac{A\beta^2}{4}
 \quad\text{if }p_+-p_-\ge\beta. \qquad (4)
```

To see this, purify the independent initial state and put a uniform question label in orthogonal summands. In question $i$ start two calculations on square roots of the two conditional input laws, tensoring the common square-root law on other histories. Track their cross matrix element with $`\Gamma_i`$ on position $i$, in direct sum over $i$. It starts at one. Nonquery operations preserve it. For each query $`Q^*\Gamma_i Q-\Gamma_i`$ has norm at most $`2/A`$ and is supported on the active subspace on both sides. The difference of the actual cross matrix element over all slots is at most $`2\sqrt{L_+L_-}/A`$ by Cauchy–Schwarz. This comparison only evolves **states** forward. It has no terminal sign between a forward and a backward computation.

At the end resolve the output into its two orthogonal parts. Their projections commute with the adversary. The absolute value of the final matrix element is at most

```math
\sqrt{p_+p_-}+\sqrt{(1-p_+)(1-p_-)}
\le\sqrt{1-(p_+-p_-)^2}.
```

The last inequality follows by squaring, with slack in the squared inequality equal to $`(\sqrt{p_+(1-p_+)}-\sqrt{p_-(1-p_-)})^2`$. This proves (4). File-dependent initial advice need not start the matrix element at one. Formula (1) gives an average-weight conclusion in that more general case.

**An upper bound at weak correlation.** Choose the ordinary optimal adversary law. Purify an $`O(A)`$-query solver with correctness at least $`3/4`$ on every promised input. Let $U$ be this computation and let $Z$ be its sign observable with eigenvalues $`\pm1`$. Prepare a control with amplitudes $`\sqrt{1-p},\sqrt p`$. Apply $`U^* Z U`$ only on the second component, then measure the control in the plus-minus basis. The output correlation is at least $`\sqrt{p(1-p)}`$. Taking $`p=2\beta^2`$ for $`0\lt\beta\le1/2`$ gives the desired bias. Each query in that branch has weight at most $p$, for total $`O(\beta^2 A)`$, and the number of actual slots remains $`O(A)`$. This uses a self-inverse bit oracle and does not rely on an inverse for an unknown advice preparation.

## The public signs

Use the [signed tripartite shifts](the-quantum-adversary-cost-of-a-late-public-choice.md#both-forced-signs). The physical histories and two trials are as in the [public application](the-information-price-of-a-weak-late-answer-at-expected-cost.md#the-public-representation). A coherent address selects an absolute row of either trial, with the known pins of the requested history. It need not concern that history's data. Each unknown entry is a bit or complement of one history, with the other entries known. An active invocation reads a single such address in superposition, with a genuine identity summand available for skipping. One pays the active weight on all queries including uncomputation. A call returning a function of a batch of permissions or a list of active addresses is outside the model.

For any prescribed opposite one-arm laws, the two-arm product witness for the forced signs retains their scale $A$. For optimal one-arm laws on these growing shifts $`A=\Omega(m^{1/3})`$. Thus (1) applies already at $`L=o(\beta^2 m^{1/3})`$. On the four-type mixture, reveal the subset of histories with a forced sign and the file outside that subset as in the [four-duration comparison](the-information-price-of-a-weak-late-answer-at-expected-cost.md#both-forced-signs-and-all-four-durations). Average the linear inequality preceding (3) with common $`b,\lambda,K,S`$. The mean number of indices is $`r/2`$. If the conditional average on those forced questions is $`o(\beta^2 A)`$, the resulting information lower bound is $`(1-o(1))(r/2)F(\beta)`$. Use the same shortening on all files and Cauchy–Schwarz for the average score loss over forced questions. No correctness on the dead and flexible types is needed.

### Why the four separate conclusions fail

There is a simple reversible control on the actual finite public input. This comparison is motivated by the repeated rotations of [Lin and Lin, version on arXiv, pages 7–8](https://arxiv.org/pdf/1410.0932#page=7). Their bomb query uses projections. Here the call applies a sign and no branch is discarded.

In the [original finite example](the-quantum-adversary-cost-of-a-late-public-choice.md#checks), the first arm's two first entries are $`16u,48-16v`$. Either $`u=v`$ or they differ in one bit, for $`0\le u,v\lt4`$. Bits four and five of the second entry complement bits zero and one of $v$ respectively. Parity of the four received digits thus gives the sign $Y$ of the first arm. This exact four-query parity is a property of the small restriction.

Start at $`|0\rangle`$. Fix an even integer $h$ and take $`\theta=\arcsin\beta`$. Repeat $h$ times a real rotation by $`\theta/h`$ followed by the four phases controlled by component one. On $`Y=-1`$ each pair of steps cancels because reflection reverses the rotation, giving final state $`(1,0)`$. On $`Y=1`$ the rotations accumulate, giving $`(\cos\theta,\sin\theta)`$. Measure with observable

```math
\begin{pmatrix}
-\sin\theta&\cos\theta\\[0pt]
\cos\theta&\sin\theta
\end{pmatrix}.
```

The observations have mean $`Y\beta`$ on each input. Using $`4h`$ physical slots, the two weights are

```math
L_-=2h\sin^2(\theta/h),\qquad
L_+=4\sum_{j=1}^h\sin^2(j\theta/h).
```

The first is $`\Theta(\beta^2/h)`$ and the second $`\Theta(h\beta^2)`$. Changing the controlled phase by a fixed minus and reversing the output interchanges them. This includes all four types since only the first arm matters, and we may choose the sign associated with either unrestricted type to be cheap. In particular a separate positive lower bound on the active cost of each sign would fail with arbitrarily many slots. The same obstruction applies on growing printed instances by computing the first arm **exactly** by a full scan in the controlled branch, applying its sign and uncomputing. If this costs $J$ slots replace the factor four throughout the phase cost by $J$, and increase $h$ accordingly. That comparison makes no claim of optimal total weight. The public input still admits an unrestricted polynomial-time scan. No unconditional or conditional class separation follows.

## Verification

The [numerical circuit](../experiments/prefix_energy_of_a_recombined_late_query.py) and its [signed replay](../experiments/check_active_query_weights_on_late_signed_histories.py) rebuild the $`64`$ pairs and $`128`$ logical words on the $`343`$-name restriction. They read the four digit positions through the ternary offsets. In these tests $`A=\sqrt{392}/9`$ is certified. With $`h=1024`$ the active weights in the simulation agree with the trigonometric formulas, and both orders of the signs were checked.

| Correlation | Smaller weight | Larger weight | Slots |
|---|---|---|---|
| 1 | 0.00481914 | 2050 | 4096 |
| 0.5 | 0.00053546 | 354.81778 | 4096 |
| 0.001 | 0.00000000195313 | 0.00136733 | 4096 |

A second test uses two independent histories with signs $`Y_0,Y_1`$, hence $`4096`$ files. Prepare the one real qubit at angle $`0.08(Y_0+Y_1)+0.02Y_0Y_1-\pi/32`$. For question zero leave its basis alone. For question one rotate by $`\pi/16`$ first. Then run four rounds of the signed reader with $`\sin\theta=0.6`$. The initial state retains about $`0.10059`$ bits of information. Actual correlations were $`0.69725,0.69552`$, and mean active weights were $`1.51416,2.69248`$.

For $`K=1,2,3,8,32,128`$ the ideal auxiliary input exactly reproduced the original amplitudes up to floating point tolerance. At one port, supplying that input for free would even reproduce perfect signs in the corresponding perfect-rotation test. The zero start there gives the same state on all inputs with no memory. At $`128`$ ports on the qubit test, zero initialization raised the worst ratio of new weight to old to about $`1.02114,1.04272`$ on the two questions. Keeping exact equality of weights after removing the auxiliary vector would be wrong. All individual errors and weights satisfied the conversion bounds. The code also checks (3) numerically at three scales including large $A$ and bias $`10^{-9}`$.

[Lean 4.19](../lean/RecombinedQueryEnergy.lean) verifies the two scalar conversion bounds, the linear price inequality and the last geometric-mean step using the standard axioms `propext`, `Classical.choice` and `Quot.sound` at trust zero. The circuit and information arguments beyond these statements are mathematical. The finite checks do not prove the asymptotic bounds.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_active_query_weights_on_late_signed_histories.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/RecombinedQueryEnergy.lean
```
