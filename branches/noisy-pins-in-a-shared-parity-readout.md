# How pin noise changes the probability of reading the whole word

Fix an isolated native word $w$ and use the [two probes per bit, one shared parity construction](one-parity-bit-for-coherent-witness-search.md). A pin probe is a pair of samplers, with a fair selector bit. At coordinate $i$ first suppose the close probe's laws are identical. Allow the other probe's two laws $`P_{i0},P_{i1}`$ to be arbitrary, including overlapping or identical. All draws use independent coins. Write $`d_i=\mathrm{TV}(P_{i0},P_{i1})`$. For the **ideal positive square-root state**, the only word observed with a minus check flag is $w$. Its joint probability $p$ satisfies
```math
          \frac14\prod_i d_i^2\ \le\ p\ \le\ \frac12\prod_i d_i .
```
Thus a polynomial probability of reading the flagged word is equivalent to an inverse-polynomial product of the per-pin variations. This is conditional on the hash isolating the word. If $`w\ne0`$, every unflagged output is zero, so the same criterion describes the total probability of reading $w$. Multiple successful hashes may isolate different words.

## Exact probability

The informative observation $`y_i`$ has law $`D_i=(P_{i0}+P_{i1})/2`$. Given $`y_i`$, the conditional mean of the sign of its fair selector is
```math
 m_i(y_i)=\frac{P_{i0}(y_i)-P_{i1}(y_i)}{P_{i0}(y_i)+P_{i1}(y_i)} .
```
Values at zero-mass observations are immaterial. At a zero bit the selector of this probe is $`r_i`$, and at a one bit it is $`r_i+s_i`$. The data of the identical probe are independent of either selector. The joint data law is independent of the public $s$. Conditional on all the data, with $`M=\prod_i m_i(y_i)`$, the shared check sign therefore has mean $`(-1)^{w\cdot s}M`$. In the positive square-root state the two check amplitudes at $s$ are the square roots of $`(1\pm(-1)^{w\cdot s}M)/2`$. Their sum is independent of $s$ and their difference is a multiple of $`(-1)^{w\cdot s}`$. The Hadamards on $s$ and the check consequently give
```math
       p=\frac12\,\mathbb E\left[1-\sqrt{1-M^2}\right],\qquad y_i\sim D_i\ \text{independently}.
```
Using $`x/2\le1-\sqrt{1-x}\le x`$ for $`0\le x\le1`$ bounds $p$ between one quarter and one half of $`\prod_i\mathbb E m_i^2`$. Finally $`\mathbb E|m_i|=d_i`$, so $`d_i^2\le\mathbb E m_i^2\le d_i`$. The calculation uses ordinary conditional probabilities and Fourier orthogonality, with no eigenvalue or state-preparation assumption.

For an erasure observation that reveals its selector with probability $`d_i`$ and otherwise emits a blank, $`p=\tfrac12\prod_i d_i`$. For a binary symmetric channel with reliability $`d_i`$, $`p=(1-\sqrt{1-\prod_i d_i^2})/2`$. These cover sharply different observations with the same variations. For constant $`d_i<1`$ on a linear number of pins, the full-word success is exponentially small even if the close channels are perfect. One can retain polynomial whole-word probability with a total deficit of order $`\log N`$ when the individual $`d_i`$ are bounded below by a positive constant. Full polarization to error $O(1/N)$ is sufficient for the earlier characterization.

If the close pair at pin $i$ has variation $`a_i`$, replace both members for analysis by their common mixture. Fair selection and coupling the draws give total variation of printed data including the public control and check at most $`b=\sum_i a_i/2`$. The unit positive-amplitude states differ in Euclidean norm by at most $`\sqrt{2b}`$. Projecting the actual readout onto the flagged word gives probability at least $`(\sqrt p-\sqrt{2b})_+^2`$ and at most $`(\sqrt p+\sqrt{2b})^2`$. A lower bound on the ideal probability is therefore robust when $b$ is a sufficiently small fraction of it. There is no independence claim about quantum copies with a reused random hash unless fresh sampler coins are used at that fixed hash.

## Which operation to pursue

On the same fixed good hash the pin circuits can also be used to print a separate shared-check sampler for any chosen subset of positions. Its success law has the shorter product. For exact close probes, a flagged outcome gives all the bits in that subset exactly. If every selected $`d_i`$ is bounded below by a constant, blocks of $`O(\log N)`$ bits can be collected by polynomial repetition using **fresh preparations of those block states**. Per-block tiny close errors can likewise be handled by reserving a union-bound error budget over repetitions. A method that can prepare these block states on an inverse-polynomial fraction of common good hashes and cover one coordinate of each raw ternary clause would be sufficient. Substitution of the recovered pins leaves a satisfiable 2-CNF, which supplies the full word. Uncovered clauses of total weight strictly below the NO rejection threshold can be omitted and the completed word verified. Merely specifying the pin circuits gives neither the physical preparations nor the native good hashes. The published forward implication supplies the descriptions assuming SAT in SZK. [One-layer characterization](one-parity-bit-for-coherent-witness-search.md) · [Aspvall, Plass and Tarjan on 2-SAT](https://doi.org/10.1016/0020-0190(79)90002-4)

The [finite check](../experiments/noisy_pins_in_a_shared_parity_readout.py) transforms the square roots of the **actual printed law**, including the unobserved private selectors, and compares every flag and word probability with the posterior formula.
