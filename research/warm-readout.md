# Counting witnesses at a warm temperature

Every bounded verifier in the project admits a second thermal readout. A single **partition sum**, taken with a weight per violation between 2/5 and 1/2, contains the exact number of accepting certificates. This moves the resource question from cooling to numerical resolution. The required digital record has polynomial length. Reading the partition sum to the accuracy used below can require exponentially fine resolution in its units. [Lean construction](../PhysicalPnp/WarmReadout.lean)

## Why the low bits count certificates

Let s bound certificate length, a = 2^(s+1), b = 2a+1, and C be the number of constraints. There are a−1 certificates, counting all binary strings from length zero through s. Give a configuration with e violations weight (a/b)ᵉ. Write Z for the sum of these weights. Clearing the known common denominator gives an integer

$$
I=b^C Z=\sum_{\text{configurations}} a^e b^{C-e}.
$$

Every configuration with positive energy contributes a multiple of a. A zero-energy configuration contributes bᶜ, which has remainder one modulo a. Each accepting certificate has exactly one zero-energy history. Consequently **I mod a equals the number of accepting certificates**. The count is smaller than a, so no wraparound occurs. The remainder is nonzero exactly on yes inputs. [Remainder and decision proofs](../PhysicalPnp/WarmReadout.lean) · [Witness–history bijection](../PhysicalPnp/GroundCount.lean)

For example, take four configurations with energies 0, 1, 1 and 2. With a = 4, b = 9 and C = 2, their integer contributions are 81, 36, 36 and 16. The sum is 169, with remainder one modulo four. Changing the energy-zero entry to energy one changes the sum to 124, with remainder zero.

## What the detector would need

If the unnormalized Z is known with absolute error strictly below 1/(2bᶜ), multiplying by bᶜ and rounding to the nearest integer recovers I. The theorem `read_witness_count` checks the complete decoding from that reading. If the physical measurement instead reports the uniform average of the weights, divide this error tolerance by the number of configurations as well. A measurement of mean energy is a different observable with its own proven decision bands. [Warm readout](../PhysicalPnp/WarmReadout.lean) · [Cold mean-energy experiment](thermal.md)

At most 2ᴮ configurations contribute, where B = s+1+q(T+1)². Since b ≤ 2^(s+3), the integer I fits in at most B+(s+3)C+1 binary digits. Lean proves the bound and the polynomial identity when the certificate and clock limits are polynomials in input length. The specified fugacity a/b also varies with s. A physical device would have to control its setting, prepare or predict the specified observable, and meet the readout tolerance. A symbolic algorithm could instead compute the integer or its residue directly. Its worst-case deterministic time is the open question.

Encoding polynomial coefficients in integer evaluations has a long history in algebraic algorithms. Interpolation also appears in exact counting reductions, and deterministic approximations of some partition functions exploit restricted graph structure and zero-free regions. The arithmetic here singles out the constant coefficient of the verifier's partition polynomial. It provides a target for a symbolic algorithm and a numerical specification for a detector. [Harvey on Kronecker substitution](https://arxiv.org/abs/0712.4046) · [Curticapean on counting reductions](https://arxiv.org/abs/1511.02910) · [Patel and Regts on approximation](https://arxiv.org/abs/1607.01167)
