# Exact Gibbs sampling on the ten-symbol affine section

The ten-symbol verifier encodes the original SAT Gibbs law as independent biased binary bits conditioned on **linear equations only**. Use its binary sections, with an indicator at each of the ten symbols of every clause. Require odd mass per clause and agreement of all the projected Boolean variable bits, including literal signs. The latter are affine equations. Each section determines the original word by reading any incident port. The code is nonempty on every input. [Exact sparse-support cost](minimum-support-sections-of-the-ten-symbol-verifier.md)

## The seven local syndromes

Group duplicate copies of the same satisfying truth triple by XOR. Give each of the six bits belonging to doubled patterns positive odds $t$, and each of the four remaining bits odds $s=2t/(1+t^2)$. Under independent Bernoulli draws, each of the seven grouped bits has odds $s$. In unnormalized weights the constant from each pair is $1+t^2$, common to either parity. Take rational $`0\lt t<1`$.

Identify the seven satisfying patterns with the nonzero vectors of the binary three-space. At a clause whose literal truth tuple is $x$, select an odd subset of these seven vectors with sum $x$. The two conditional weight enumerators are
```math
 W_0=7s^3+s^7,\qquad W_1=s+4s^3+3s^5 \quad(x\ne0).
```
There are seven zero-sum triples, since each pair of distinct vectors has a distinct third completing it and each triple has three pairs. The other 28 triples divide equally over the seven nonzero sums by invertible coordinate changes. Five-element sets complement pairs and have each nonzero sum three times. Singletons and the full set give the remaining terms. Set $`a=W_0/W_1`$. It lies strictly between zero and one, since $`W_1-W_0=s(1-s^2)^3`$. As $t$ decreases to zero, $a$ decreases to zero in the limit.

Once the common word is fixed, all clause fibres are independent. Summing the unnormalized product law over its sections yields
```math
                  ((1+t^2)^3 W_1)^m\,a^{V_F(x)} .
```
Thus the word from the conditioned bits has exactly the original loss distribution tilted by $`a^{V_F(x)}`$. Conversely, from a sample of that word law, generate each clause's ten bits independently from its explicit local conditional table. The map back to the word is deterministic and undoes this sampling on the word register. In particular using a proposed word law and regenerating the conditionals preserves its total-variation and chi-squared distances from the target exactly. Private sections can be numerous even at fixed word.

On a YES the word partition sum is at least one. Therefore the target probability of $`V_F(x)\ge\gamma m`$ is at most $`2^n a^{\gamma m}`$. With the bounded-degree doubled source $`n\le3m/2`$, one fixed small rational $t$ makes this exponentially small. A uniform polynomial-time quantum sampler within constant total variation less than $1/2$ on every YES, at that fixed bias, would place SAT in BQP by scoring its word. Under the external premise $P=BQP$ this would give $P=NP$. The conditioned sampler remains unconstructed.

## Coherent preparation has the same remaining cost

The pure binary-section state with positive square-root amplitudes has a reversible local conversion to the pure word state proportional to $`\sum_x a^{V_F(x)/2}|x\rangle`$. Append the word in a fresh register by reading one port per variable. Conditional on that word, the clause registers are a tensor product of normalized ten-bit states, each described by the eight constant-size local tables. Unprepare each with its word as control. Conversely prepare all those factors conditional on a word superposition and erase the input word by reading the same ports. Both transformations have constant depth with bounded-fan-in ideal local gates at bounded occurrence, by scheduling overlapping controls with a constant number of colors. In a fixed fault-tolerant gate basis, compiling the constant-size rotations to inverse-polynomial error gives polynomial total size. The construction localizes the cost of the private conditional states. Preparing the common word or the conditioned binary section is the open global operation. [Exact partition and amplitude fibre checks](../experiments/biased_binary_sections_of_the_ten_symbol_verifier.py)

## Exact cost of measuring the common syndrome directly

First condition on odd mass at each clause separately, which takes constant expected time per clause for fixed bias. The three-bit vote of each clause is then independent, with probability $a/(7+a)$ for $000$ and $1/(7+a)$ for each other tuple. At every variable take one incidence as reference and record differences between the other votes and that reference, respecting literal signs. There are $3m-n$ binary differences. For any measured difference pattern $d$, fix its reference bits to a word $x$. This determines all incidence votes; the event that clause $C$ sees $000$ is one specified forbidden corner depending on $d$ and the original signs. Write $`V_d(x)`$ for the number of these corners hit. Consequently
```math
             \Pr[d]=(7+a)^{-m}\sum_x a^{V_d(x)}
                    \le (2^{3/2}/(7+a))^m .
```
The desired syndrome has $`V_d=V_F`$. Thus even after all private odd checks have been enforced, brute-force postselection on the common syndrome has exponentially small success on **every** input of this reduction. This bounds that preparation method. It leaves algorithms using the known syndrome inside their decoding circuit open.
