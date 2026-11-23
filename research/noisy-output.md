# How cold must a verifier history be?

An ideal equilibrium draw yields a checkable accepting witness and history with probability at least **3/4** on every yes input at the temperature below. A no input has no such history. For a fixed verifier, the sufficient inverse temperature grows with witness length plus the **logarithm** of the history size. Earlier counting charged for the whole history size. [Lean bounds](../PhysicalPnp/NoisyOutput.lean) · [Original thermal ensemble](thermal.md)

## Reading one proposed witness

Let `T = 2p+1` be the signal deadline when the verifier halts by tape step `p`. Its history has `K = (T+1)²` entries over `q` symbols. Each failed rule or top-row pin costs one energy unit. For weight `z` per defect, and with the output free, the probability that **every** check passes equals `[1+(q−1)z]⁻ᴷ`. The unique record without defects computes the honest answer. A different readout requires at least one failed check.

Thus the probability of reading yes differs from the honest zero-or-one bit by at most

$$
1-[1+(q-1)z]^{-K}
\;\le\; K\,\frac{(q-1)z}{1+(q-1)z}
\;\le\; K(q-1)z .
$$

The first inequality is Bernoulli’s inequality applied to the probability that a single cell is correct. It bounds even a verifier in which one error can spoil the output. A uniform choice over bounded witnesses has the same additive error bound around the **fraction** of accepting witnesses. With one accepting witness among a million, this measurement approaches one in a million as it cools. See `clean_history_probability`, `witness_probability_error` and `uniform_witness_error`. This calculation uses the independent error coordinates of the history construction. Related thermal circuit models use fault-tolerant logic to improve on the probability that every gate works. [Defect coordinates](defects.md) · [Crosson, Bacon and Brown](https://arxiv.org/abs/1006.4388)

## Sampling across unknown witnesses

Restore the one-unit penalty for a wrong output. Include every witness of length at most `s` once, giving `W = 2^(s+1)−1` possible witnesses, each with all its possible histories. Put `D = K(q−1)`. A witness’s honest history contributes at most `z` to the total weight of positive-energy configurations. Its remaining histories together contribute at most `[1+(q−1)z]^K−1`. When `Dz ≤ 1/2`, that excess is at most `2Dz`. Summing gives at most **W(1+2D)z** positive-energy weight. Every accepting witness contributes one unit-weight zero-energy configuration.

Choose **B = s + 2 + ⌊log₂(1+2D)⌋**. For **0 < z ≤ 2⁻⁽ᴮ⁺²⁾**, all excited configurations together have weight at most 1/4. On a yes input the partition sum is at least one, giving a zero-energy sample probability of at least 3/4. Halving this fugacity also puts the **mean total energy** in the earlier decision bands, at most 1/4 on yes inputs and at least one on no inputs. The proof uses `e zᵉ ≤ (2z)ᵉ` for each positive integer energy `e`. See `pinned_excitation_bound`, `sample_success` and `refined_decision_bands`. [Checked sampling and mean bounds](../PhysicalPnp/NoisyOutput.lean)

There is also a limit to increasing the temperature. For `0 < z ≤ 1` the honest history of each witness has weight at least `z`. If `A` witnesses accept, the probability of an energy-zero sample is therefore at most **A/(Wz)**. In particular, a single accepting witness makes `z ≤ 4/(3W)` necessary for a 3/4 hit rate. The bounds describe samples from the specified equilibrium law. Preparing such samples efficiently from the raw input remains a computational problem. [Upper bound](../PhysicalPnp/NoisyOutput.lean) · [Ground-state count](../PhysicalPnp/GroundCount.lean)
