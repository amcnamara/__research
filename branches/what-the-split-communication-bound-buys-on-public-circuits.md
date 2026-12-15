# What the split communication bound buys on public circuits

December 15, 2026. [NAMES review](../metrics/proof-reviews.md). The finite capacity proof neither computes a hidden label nor promises an efficient state preparation. The **quantitative** calculation does lower the success hypothesis in [the original sampling transfer](https://github.com/amcnamara/__research/blob/b7bf3bd11dc01856ef799a4900055daf215f80b0/branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#what-an-improvement-on-public-circuits-would-give) when the split is prescribed. The general two-qubit threshold stays unchanged.

## The changed hypothesis

The public input is a Boolean circuit of length $L$ with exactly two satisfying strings. Each party privately receives an independent uniform member. Bob answers equality. Allow arbitrary polynomial-time local quantum computation, a fresh input-independent prior relative to the **private** inputs, and exactly one qubit each way in a fixed order. Preparation may inspect the public circuit and must fit the clock. No side information or free timing is allowed. Work and communication bounds apply also outside the promise.

Suppose one uniform such procedure succeeds on **every** promised circuit of every sufficiently large length with probability at least

```math
p_{\rm split}+L^{-c},\qquad
p_{\rm split}=\frac{25+\sqrt{33}}{32},\qquad c\gt0 .
```

Then for any given sampling circuit $F$ and uniform input $X$ one gets the parent's uniform quantum polynomial-time preimage sampler with classical output. The input is $`(F,y,1/\epsilon)`$ with inverse accuracy in unary. It either returns a verified preimage or fails, and its joint law with $`y=F(X)`$ is within total variation $`\epsilon`$ of $`(F(X),X)`$. In particular the [statistical-distance implication](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md#statistical-distance) gives $`\mathrm{SZK}\subseteq\mathrm{BQP}`$. With polynomial-size quantum procedures described by classical advice instead, including the preparation circuits, the parent's [nonuniform conclusion](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#classical-advice-and-a-quantum-tester) gives $`\mathrm{NP}\subseteq\mathrm{BQP/poly}`$. Neither premise is established.

Here are the numerical comparisons at the same split.

| Comparison | Success |
|---|---|
| Blind twelve-label hashing | $`23/24`$ up to negligible rounding |
| Sufficient threshold above, before the inverse-polynomial gain | $`(25+\sqrt{33})/32`$ |
| Threshold obtained directly from the parent's equation (3) | $`25/26`$ |
| Threshold in the parent's two-qubit transfer allowing both qubits forward | $`31/32`$ |

The first gap is $`(3\sqrt{33}-17)/96`$, about $`0.002434`$. For a pointwise check, $`123/128`$ lies strictly between the two split thresholds, by $`23^2\gt16\cdot33`$ and $`123\cdot26\lt128\cdot25`$. On an easy promise subclass with both strings printed explicitly in the circuit, one can transmit the index with zero error and then flip the answer with probability $`5/128`$. This distinguishes numerical tests on a given protocol. It does not separate existential computational hypotheses.

## The finite inequality that changes the threshold

On an arbitrary fixed public circuit and a **publicly indexed** list of $N$ distinct candidate inputs, let $s$ be the probability of saying yes on uniform equal inputs and $b$ the probability on independent uniform inputs. The average success $p$ on a uniform distinct pair followed by two independent choices from that pair is

```math
p=\frac12+\frac{N}{2(N-1)}(s-b).
```

In [the cubic comparison, (6)](a-cubic-bound-for-the-four-replies-to-an-equality-test.md#return-to-the-split), put $`t=(7-\sqrt{33})/16`$, so $`4t(3-4t)=1-2t`$. That inequality gives

```math
b\ge t-\frac{t(1+a)}a(1-s),\qquad
s-b\le1-t,\qquad
p\le 1-\frac{t}{2}+\frac{1-t}{2(N-1)}
```

since $`a\ge1`$ and $`t\lt1/5`$. The constant is $`1-t/2=p_{\rm split}`$. This bound applies to every such list and to shared mixtures, including on unpromised circuits. It is valid even when the parties are given the whole list. The old equation (3) would give $`s-b\le12s/(12+s)\le12/13`$ and the same argument with $`t=1/13`$. Strict exclusion of thirteen perfect labels by itself supplies no such uniform gap.

This use of the split is essential to the smaller constant. If both qubits travel to Bob, [the one-way construction of Horn et al., Theorems 5 and 6](https://arxiv.org/pdf/quant-ph/0501021v2#page=7) permits $`s=1,b=1/16`$ on lists of arbitrary size at least sixteen. Even a random linear four-bit hash and dense coding attains $`31/32`$ on each fixed hidden pair with no inspection of the circuit. In the opposite fixed order with Bob sending last, his final message cannot influence his answer through Alice. Only one forward qubit can affect his decision, with the resulting smaller total bound.

## Check the consumer before drawing the pair

The only use of the finite bound in the original [mask prediction argument](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#one-prediction-from-a-comparison) is an initial score estimate. Here is that interface with the changed constant.

1. Fix one polynomial padding length $L$ for the entire comparison and a positive dyadic $`\gamma\le L^{-c}`$ of inverse-polynomial size. On the original layout of $`h=\lceil\log_2 W\rceil^2`$ tag bits there are $`N=2^h`$ tags and polynomially many slot positions $S$, padded to a power of two. For large enough size parameter $W$ the list correction $`1/(2(N-1))`$ is at most $`\gamma/8`$. The reduction never writes out the list. Each tag chooses one of two slots per bit or binary pair sum. Each slot is an independent circuit with designated satisfying string $x$, mask $u$ and parity bit initially $`u\cdot x`$. Use the same source law as in the training argument, with probability of additional satisfying strings at most $`\tau\le\gamma/(128S)`$.
2. On fixing all those data there is a designated full input for each tag, irrespective of ambiguity in any slot. The private inputs in the finite experiment are those **full** inputs. Only now draw the pair. Thus the initial mean is at most $`p_{\rm split}+\gamma/8`$ for distinct tags. If the background could depend on that pair, the premise would fail. A circuit naming two strings publicly could then attain one by sending their index, even though it came from a much larger collection.
3. For distinct tags, fix agreeing coordinates and all differing coordinates relative to a differing pivot by their pair sums. Flip the forbidden slot in each resulting restriction. No flipped slot contributes to the two designated full inputs. With all sources unique the forbidden slots become empty, the two tags survive with precisely their designated inputs, and no third tag survives. The terminal mean is at least $`p_{\rm split}+\gamma-S\tau`$.
4. Pick a uniform step with skips. When a slot changes, the other slots determine the two private inputs. Fill the challenged slot using a fresh unbiased bit $`\beta`$, run the two parties once and return $`(2\beta-1)(2T_\beta-1)`$ where $`T_\beta`$ records correct comparison. Its expectation is the success with bit one minus that with bit zero. Multiplying by $`(-1)^{u\cdot x}`$ orients the subtraction from initial to flipped. The algorithm never observes the latter sign. Use a fair prediction for skips and equal independently generated tags. Telescoping now gives exactly the needed inequality

```math
\mathbb E[B(C,u)(-1)^{u\cdot x}]
\ge (1-1/N)(7\gamma/8-S\tau)/S
\ge \gamma/(2S).
```

Here $C$ is the challenged source, $B$ is the predictor sign, and the last bound uses $`N\ge4`$. Every quantum execution starts fresh. The initial and later scores are probabilities and do not require copying a prior or coupling quantum states through a changed public input.

Everything after this inequality uses only the prediction and contamination guarantees, the polynomial clock and the same sampling interface. In particular the [retrieval identity](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md#how-to-supply-those-examples-uniformly) holds for stochastic comparisons. At width $j$, for a supported output with $m$ preimages, each seed contributes the same expected verified retrieval weight multiplied by $`1/m`$ under planting and by $`2^{-j}`$ with an ordinary uniform right side. Therefore $`r_j=2^j s_j/m`$ in the notation of [the original deployment proof](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#sampling-without-a-count). Priority of old answers lets the two lists use the same **classical** old outputs in the analysis of each training trial. No previous state is an input to a new execution. For classical advice the same finite-list inequality holds on each fixed description, with a fresh preparation for each test, so the empty-versus-unique minimax step is unchanged. The original conclusions do not transfer to unpriced quantum advice.

In particular, conditioning on an output of negligible mass is not justified. A procedure failing only when the first $`n-1`$ output bits of a uniform $n$-bit identity circuit vanish has error only $`2^{1-n}`$ in the joint law while failing with certainty on those outputs. An inference of a worst-case witness search or of an unconditional class separation would require a further step.

## Control using two classical four-symbol messages

On a blind test, choose a shared pairwise independent hash into twelve labels and use the exact split code. This gives success $`23/24`$ on every fixed pair. With a worst-case fair-bit clock, use a random binary affine map into $r$ bits and reduce the result modulo twelve. Its two outputs on distinct strings are independent before reduction, and each residue differs from uniform by at most $`2^{-r}`$. Their collision probability exceeds $`1/12`$ by at most $`12\cdot4^{-r}`$ since the signed deviations sum to zero. Taking $`r=L`$ makes this loss negligible. Each four-symbol message can use one dense-coded qubit.

For the restricted case of two classical messages with no shared entanglement this baseline is optimal asymptotically. In fact a sharper finite statement holds. Permit shared and private coins. Condition on every coin, obtaining a deterministic protocol. Grant both players the public list of $N$ labels, with $`N\ge2`$. Let

```math
C_m(n)=\min\left\{\sum_{i=1}^m a_i^2:\ a_i\in\mathbb Z_{\ge0},\ \sum_i a_i=n\right\}.
```

Balancing the occupancies gives the minimum by exchanging one between any two differing by at least two. **The maximum balanced success is**

```math
1-\frac{C_{12}(N)-N}{2N(N-1)} .
```

Bob first partitions the labels into four rows by his first letter. Fix a row of size $n$. For a given Bob label in this row, Alice's message on that same label is fixed. Bob optimally accepts just that message. Indeed conditional on his label, the equal case has total mass one half, at least the mass of all unequal cases sending any specified message. This leaves $`s=1`$.

Let $`r_i`$ count the row labels giving reply $i$, and $`M_i`$ count **all** labels giving that reply on the row's first letter. The row contributes $`\sum_i r_i M_i`$ to $`N^2 b`$. With $`x=\min_i r_i`$ this is at least

```math
C_3(n-x)+x^2+(N-n)x .
```

If $`n\le3N/5`$, this is at least $`C_3(n)`$. Indeed $`C_3(j+1)-C_3(j)=2\lfloor j/3\rfloor+1`$. Moving $x$ labels to the other three bins costs at most $`x(2n/3+1)`$, covered by the last two terms for positive integer $x$. If all rows satisfy the size bound, sum over twelve bins.

If one row exceeds that size, Cauchy on all four letters there and twelve in the other rows gives

```math
N^2 b\ge n^2/4+(N-n)^2/12\ge 31N^2/300 .
```

For $`N\ge13`$ this exceeds $`N^2/12+3\ge C_{12}(N)`$, using the balanced remainder formula. For $`N\le12`$ the desired bound is the trivial perfect score. The other order has only one useful four-letter message, which Bob could also have requested by a constant first message. The bound is attained by balancing the twelve bins and using the thirteenth name as a duplicate when $`N=13`$. In particular the optimal thirteen-name error in this classical model is $`1/156`$. The same conclusion for the quantum split is unresolved.

For this classical model the same mask step thus needs only any inverse-polynomial improvement over $`23/24`$, since $`C_{12}(N)\ge N^2/12`$. The prediction and training are then classical. This is a consequence for a different protocol class. Replacing an entangled protocol by a deterministic partition by fixing its coins is invalid in the original model.

The threshold reductions and the elementary finite count in this note are handwritten. The [checked cubic calculation](a-cubic-bound-for-the-four-replies-to-an-equality-test.md#verification) and [parent's signed layout tests](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#checks) cover parts only. No procedure that beats the indicated thresholds on all promised circuits is supplied.
