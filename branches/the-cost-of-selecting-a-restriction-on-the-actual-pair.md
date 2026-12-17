# The cost of selecting a restriction on the actual pair

December 17, 2026. BIAS, family 947, r1878.

An attempted use of isolation was to restrict the old bits, then score a proposed address by compatibility with the restriction. **On a fresh measured bit the exact signed gain is the probability of finding the old word by one uniform draw from the affine restriction.** This holds for each old word and every public distribution of restrictions, even one using the whole old formula. There is a way to use rare good restrictions without recognizing them. I have no unconditional source of enough such draws on all original YES inputs.

## What is being sampled

Use the [signed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$ and the same [actual and substituted readings](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Write $n$ for the old payload length at a test, $`X=(1,x)`$ for a lifted word, and $t$ for the number of independently randomized aggregate measurements under consideration. In the full comparison $t=26k$. A test can use just one of these rows and ignore the other answers. The matrix $Q$ is fresh and uniform over the binary field. The rest of the print data $D$ can depend on $Q$. For an implementable score in $`[-1,1]`$, write

```math
 \Delta(x)=\mathbb E_{Q,D,Z}
       [g(Q,D,QX)-g(Q,D,Z)],
 \qquad Z\sim\mathrm{Unif}(\mathbb F_2^t)
```

with $Z$ independent. Include the score coins in the expectation. The score can use generator data, including the signed placement, while the parity chooser in the original problem only receives actual numbered clauses. Keep the same public procedure for both readings, including failures and off-promise behavior. The arguments below about scores grant [the implementable-score reduction](recovering-the-old-word-from-shifted-address-pairs.md) at f5f3d4da6. In particular, they do not grant access to an old bit for free. The loss $2^t$ of the fixed-length Walsh test is polynomial. For a cut needing unknown early bits use the cited reservation and index costs where proved.

[Ben Daniel, Theorem 1.4, October revision](https://eccc.weizmann.ac.il/report/2026/246/download/#page=3) uses pruning on both singleton and doubleton inputs and permits advice. The [fixed-list averaging argument](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-direct-pair-argument) charges words in the unchallenged slots, and the [samplable training variant](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md#a-weak-rule-needing-only-examples) starts with labeled examples. Here the old input may have a single rare word. I test whether one can get by with guesses about its restrictions instead of labeled examples.

## How much planted success suffices

Choose a public random seed $h$ independently of the fresh measurements. For example, compile a restriction of the old input by affine equations through gates of unique extension. Write $S_h$ for a set of distinct surviving words each decoding in polynomial time to an original witness. For this argument one can set $`S_h=\varnothing`$ on every trial that does not give a singleton or otherwise lacks the required genuine pair. No procedure needs to know this set. Assume a single uniform polynomial clock for generation and score evaluation on every trial, including the discarded ones. Pad to a common size, or use the largest $t$ in the bounds. The verified list extractor will always test the original instance.

Put $`\lambda=\mathbb E_h|S_h|`$. When $`\lambda\gt0`$, give each pair $`(h,x)`$ with $`x\in S_h`$ weight $`\Pr(h)/\lambda`$. Under this planted distribution put

```math
 G=\frac1\lambda \mathbb E_h\sum_{x\in S_h}\Delta_h(x)^2.
```

Square **after** averaging over fresh measurements and substitutions. The sign can change with the restriction. For $`G\gt0`$ the unconditional probability of a seed with some $`x\in S_h`$ satisfying $`|\Delta_h(x)|\ge\sqrt{G/2}`$ is at least

```math
                   \frac{\lambda G}{2(2^t-1)}.                 \qquad (1)
```

Indeed, on the common space of $`(Q,D,Z)`$ and coins for a fixed $h$, the kernels $`K_x=2^t{\bf1}_{Z=QX}-1`$ have squared norm $`2^t-1`$ and are orthogonal for distinct payloads. Two distinct lifted words are linearly independent because of the leading one, so their measured vectors are independent uniform. The score is a single function on this space and $`\Delta_h(x)=\mathbb E[K_xg_h]`$. Bessel's inequality bounds the sum of all squared gaps by $`2^t-1`$. The contribution of seeds having only smaller gaps is at most $`\lambda G/2`$, proving (1). For singleton trials alone one can replace the norm bound by four since $`|\Delta_h|\le2`$.

Consequently fixed inverse-polynomial lower bounds for $G$ and $`\lambda G`$ on every YES would suffice. Draw seeds unconditionally, try both signs, run the bounded list search with the prescribed threshold and verify every candidate. The false-seed cost is included in (1), without any independence assumption among survivors. A direct alternative is to lower bound $`\mathbb E_h\sum_{x\in S_h}(\Delta_h(x)^2-\tau^2)_+`$ at a fixed inverse-polynomial threshold $`\tau`$, using the same norm bound. To start on a unique old input one may first use the [isolation and padding step](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) with its separate probability and a fresh seed. None of these statements infers a signed gap from an absolute difference at a single print.

## Exact affine calculation

Fix any nonempty affine set $U$ of dimension $d$ on the old bits before drawing $Q$. Write $`Q U=\{Q(1,v):v\in U\}`$. Try the publicly computable score $`2{\bf1}_{z\in Q U}-1`$. For $`x\notin U`$ the score gap is zero. Conditional on the restriction of the affine map to $U$, the value at $x$ is independent uniform. For $`x\in U`$ the true answer always passes. With $A$ the linear part of the measurement on the direction space of $U$, the gap is

```math
       2\mathbb E_A\big(1-2^{\mathrm{rank}(A)-t}\big).          \qquad (2)
```

Averaged over a uniform payload in $U$ with the score function held fixed, this is optimal even if the test reads the whole matrix. At fixed $Q$ the two address laws are uniform on $Q U$ and uniform on all addresses. Their signed mass difference is nonnegative exactly on the image, up to ties. This last optimality compares one rule on all candidates in a fixed set. It gives **no** upper bound on a rule that uses the old clauses to single out the genuine assignment.

For $t=1$ expression (2) is exactly $`2^{-d}`$. With a public random affine set $U$ and a fixed true word $x$, the gain is then exactly $`\Pr_{U,v\sim U}(v=x)`$. In particular for a uniform guess of a coset of any fixed direction space it is $`2^{-n}`$, whatever rank was chosen. An empty set can receive zero.

For $`t\ge1`$ put $`Y=|\ker A^\top|-1`$ and $`\mu=(2^t-1)2^{-d}`$. Indicators for distinct nonzero vectors in this kernel are pairwise independent with mean $`2^{-d}`$. Thus $`\mathbb EY=\mu`$ and $`\mathbb E[Y(1+Y)]=\mu(2+(2^t-2)2^{-d})`$. Cauchy–Schwarz and $`Y/(1+Y)\le Y/2`$ on nonnegative integers give

```math
 \frac{2\mu}{2+(2^t-2)2^{-d}}
 \ \le\ 2\mathbb E\frac Y{1+Y}
 \ =\ (2)
 \ \le\ \min(2,\mu).
```

A uniform guessed coset therefore gives at most $`(2^t-1)2^{-n}`$ in expectation. For arbitrary public proposals, a positive inverse-polynomial gain by this test alone already gives inverse-polynomial success from sampling one member and verifying, since $2^t$ is polynomial.

## Reusing a row and retaining a whole path

A restriction $`QX=b`$ on one bit, with $b$ guessed fairly, gives an apparent gap of one for $`(-1)^{b+z}`$ on the surviving guesses. Every missed guess gives minus one. On eligible answers the correctly conditioned synthetic value is the same as the actual value. There is no gain either way. More generally a public eligibility mask $`M(Q,D,z)`$ can be charged by multiplying it by the score minus its uniform mean on eligible addresses of that print. Use zero if none are eligible and divide by two to bound the result. Its synthetic mean is zero. The true contribution includes the probability of eligibility. The mean is available by summing over $2^t$ addresses or by estimating each term with fresh coins. Eligibility requiring an actual unknown word would need a separate implementation.

For a polynomial sequence of tests on one old word, use a fresh uniform measurement after choosing the pre-query state at each step. The state may depend on earlier answers. Hold the old lifted word fixed. Suppose the terminal score in $`[-1,1]`$ has signed expectation difference $`\delta\gt0`$ between all true and all uniform answers. Pad stopped paths to $T$ steps. Choose a step uniformly, generating all earlier answers truthfully for the analysis. Given that state, a one-step score runs the transition on a candidate answer and simulates the rest on independent synthetic answers. The successive hybrids give average one-step gap $`\delta/T`$. Hence the probability of a state with gap at least $`\delta/(2T)`$ is at least $`\delta/(4T)`$.

A public state proposal dominating the truthful state law up to a polynomial factor would suffice, as would a polynomial list hitting the truthful state with inverse-polynomial probability for each state in the good event. Freeze each proposed state across the list decoder's queries. There is no need to recognize the successful proposal. This applies even to a long sequence with only logarithmically many bits of state, by enumerating them. It is essential that a single fresh step with a supplied state and synthetic future can actually be executed.

Here is a path that defeats a direct substitution for that state. Collect $n+j$ independent affine bit queries. Keep each answer whose variable row is independent of earlier kept rows, ignoring every dependent answer even when inconsistent. Take $U$ to be the resulting coset. Use one fresh bit for the terminal test (2), subtracting its synthetic mean. The centered value is already in $`[-1,1]`$. With honest prefix answers the gap is at least $`1-2^{-j}`$ because a nonzero vector survives the variable rows with probability $`2^{-(n+j)}`$ and there are fewer than $2^n$ such vectors. With synthetic prefix answers it is exactly $`2^{-n}`$ for every $j$, by the uniform coset identity. Every hybrid step strictly before the last contributes zero since the final centered score on a synthetic answer has zero mean for every state. A large terminal gap alone says nothing about acquiring a useful prefix with independent guesses.

## Checks on the signed formula

The [checker](../experiments/charging_an_affine_bucket_on_the_genuine_signed_pair.py) at 9a9e5a73d enumerates all 67 direction spaces and 307 affine sets in four bits. It checks the first identity on all 16 payloads and the two-row bounds, then propagates exact probabilities on eight prefix steps. At the last step it obtains $`66733574971/68719476736`$ on truthful prefixes and $`1/16`$ on synthetic ones.

The full mode uses the [reduced signed generator](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) with f54ad2515. Keep the four old pins for word nine. Change one measurement share to make the first aggregate row the XOR of positions one and two or positions two and three, and add the same proposed XOR restriction in the old formula. Its matching right side is respectively one or zero. The other sign contradicts the existing pins. Both matching prints have 1,110,940 numbered names and 4,614,871 shuffled signed clauses. Both full assignments passed each entire file. On the eight legal diagonal changes the mask 22 in generator order reads the complement of the first root bit. Transporting it to the physical names gives separation zero then one. Multiplying the parity sign by the known factor $`(-1)^{1+b}`$ gives exactly the reuse test. The factor is part of the reduction's score. The mask gets no old word. The tiny pins are easy to read, and the example checks the accounting only.

These controls leave the full clause-dependent gap open. The next issue is whether a hidden long prefix can be used through a short signed computation without sampling that state.
