# Exact physical sampling from a bounded-error SAT decision

**Theorem.** Suppose SAT belongs to BQP. Every explicit finite spin model with polynomial-length configurations and polynomially tabulated positive rational factors has a uniform **exact** sampler with polynomial expected running time, using quantum computation and classical fair-bit control. In the classical model the corresponding hypothesis is SAT in RP. Both results permit arbitrary legal compiler strengths, selector-square sizes, and private-edge orders when the complete physical specification is given explicitly. Projecting the exact draw gives the exact marginal on any named sites.

Conversely, an exact expected-polynomial sampler on the project's complete SAT reduction, even just for its raw word, puts SAT in BQP in the quantum model and in RP in the classical model. Thus on the complete image these exact sampling statements are equivalent to the corresponding SAT decisions. This strengthens the earlier project equivalence for near-pointwise sampling. The hypothesis of a SAT decision remains open. [Earlier pointwise construction](isolating-weighted-physical-configurations.md) · [Literal YES/NO test](completing-raw-words-on-the-full-spin-reduction.md)

The proof uses the uniform NP-witness generator of Bellare, Goldreich and Petrank with an **exact** NP oracle. To implement this consequence starting with a **bounded-error** SAT decision, we evaluate its simulated output probabilities by expanding the unamplified oracle transcripts. This provides the exponential-time distribution evaluation needed for the rare exact correction of Göbel, Liu, Manurangsi and Pappik. Enumerating all random tapes of the amplified sampler would give an exponential cost in the requested accuracy parameter as well and would not establish the time bound. [Bellare, Goldreich and Petrank, Theorem 3.1](https://cseweb.ucsd.edu/~mihir/papers/ug.pdf) · [Göbel, Liu, Manurangsi and Pappik, perfect sampling reduction](https://arxiv.org/abs/2410.00882)

## One trial and the exact finite correction

First fix a nonempty polynomial-time verifiable set \(S\subseteq\{0,1\}^{L}\), presented by the instance. Its size \(s\) can be unknown. The promised nonemptiness is automatic in the physical application. One polynomial-time oracle trial \(G\) uses at most \(r\) fair bits and \(q\) classical SAT queries on every path, and, with exact answers, returns each \(y\in S\) with probability \(c/s\), for some \(c\ge c_0>0\). Its remaining probability is declared failure. Use a clock on every answer path and the fixed-length fair-tape version of the witness generator. Pad variable-length encodings canonically. The bounds depend polynomially on the presentation size, independently of any later accuracy request.

Choose a positive polynomially bounded integer \(d\) as below, and put \(\delta=2^{-d}\). Simulate each query using an independent odd majority of \(k\) copies of the bounded-error SAT decider. Choose \(k=O(d+L+\log(q+1)+\log(1/c_0))\) with a sufficiently large explicit amplification constant that the chance of any erroneous reply in a trial is at most
\[
                       \eta=c_0\delta\,2^{-L}/8 .
\]
This uses only the bounded error on the queried input, also after conditioning on any preceding history. Verify each purported witness literally, treating an invalid string as failure. Let \(h_y\) be the simulated trial's probability of returning \(y\), and \(h=\sum_{y\in S}h_y\). Coupling with the exact-oracle trial gives \(h\ge c-\eta\) and \(h_y\le c/s+\eta\). Repeating fresh trials until a valid return consequently takes constant mean trials and has law \(H_y=h_y/h\). In particular
\[
 sH_y \le 1+\frac{(s+1)\eta}{c-\eta}\le1+\delta/2.
\]
Invalid words have zero return probability even when an oracle answer is wrong.

With probability \(1-\delta\), return this repeated-trial output. With probability \(\delta\), draw from the residual
\[
             R_y=\frac{1/s-(1-\delta)H_y}{\delta}\qquad(y\in S).
\]
Its masses are nonnegative by the preceding bound and sum to one. The mixture is exactly uniform and halts almost surely. The rare branch needs no accuracy promise about a numerical estimate: it computes the masses exactly from the described algorithms.

## Why the rare branch is affordable

For the classical case, take a clocked fair-bit SAT decider with error at most \(1/3\). Its acceptance probability on a particular query is dyadic; enumerate the **single unamplified** decision tape to obtain it. For BQP choose uniform real circuits over Hadamard and classical reversible gates with initialized ancillas, taking standard bounded-error slack before amplification. This gate set suffices for bounded-error decision. A circuit with \(t\) Hadamards has final amplitudes equal to integers divided by \(2^{t/2}\). Summing the squares of the accepting integer amplitudes gives its exact acceptance numerator with denominator \(2^t\). Simulate the unamplified circuit in time exponential in its qubit count and polynomial in its size and coefficient lengths. The quantum normal branch uses the actual measured decision circuit. The rare branch uses its uniform classical description. [Computational universality of Toffoli and Hadamard, Aharonov](https://arxiv.org/abs/quant-ph/0301040)

For each unamplified decision probability \(a\), its amplified affirmative probability is the rational binomial tail
\[
               B_k(a)=\sum_{j>k/2}\binom{k}{j}a^j(1-a)^{k-j}.
\]
Enumerate the original \(2^r\) generator tapes and the at most \(2^{q+1}\) answer-tree nodes per tape. Reconstruct each query from the tape and previous simulated answers. Multiply the node probability by \(B_k(a)\) on its affirmative branch and by \(1-B_k(a)\) on the other. Sum valid leaf weights by output. Fresh decision calls make that product the correct probability even if a query string recurs. Let \(t_*\) be a polynomial bound on the unamplified dyadic exponent over these query lengths. A common denominator of all single-trial masses is \(2^{r+kq t_*}\), since each leaf reads at most \(q\) replies. Thus summing even exponentially many paths requires only polynomially many bits in the input size and \(k\) per accumulator. In particular the dimension of the answer tree, the list of generator tapes, and the width of each quantum state-vector simulation are **independent of \(k\)**.

Write \(a_y\) for the resulting common-denominator integers, \(A=\sum a_y\). On the rare branch enumerate \(S\) by its verifier and use nonnegative integer weights
\[
                  2^d A-(2^d-1)s\,a_y .
\]
Their sum is \(sA\). An exact uniform integer below \(sA\), followed by cumulative selection, implements the residual in polynomial expected random bits beyond enumeration. One may store the table in exponential space on this branch or recompute each entry while streaming at an additional factor of at most \(2^L\) in time and using polynomial-space path simulation for each unamplified quantum amplitude if desired.

More explicitly, for a fixed clocked generator and base decision family their worst-case enumeration work is bounded by \(2^{E(n)}\operatorname{poly}(n,k,d)\), for an effectively available polynomial \(E\) independent of \(k,d\), where \(n\) is the encoded input size. One can take a sum of bounds for \(r,q,L\), the base decision tape length or circuit width and simulation work, and polynomial indexing overhead. Even scanning the whole accumulator table per update only adds \(L\) to the exponent. Choose \(d\ge E(n)+1\); then \(k,d\) are polynomial in \(n\), and multiplying the branch cost by \(2^{-d}\) gives polynomial expected time. The rare coin itself uses at most \(d\) fair bits. All clocks and error bounds refer to the fixed programs in the implication. The runtime uses the bounded-error procedure and its uniform description.

## Physical laws, pins and the complete image

For each local factor clear its denominators with a configuration-independent multiplier. The resulting product \(w(y)\) is a positive integer of polynomial bit length at each physical configuration \(y\), evaluable in polynomial time. Use the witness relation on \((y,j)\) with valid configuration encoding and \(0\le j<w(y)\). A common fixed length for \(j\) follows from the product of the largest entries. Project a uniform witness onto \(y\). Its probability is exactly \(w(y)/\sum_z w(z)\), including after any explicitly specified pins. More generally, intersect with a uniform polynomial-time verifiable support predicate and assume the remaining total mass is positive. The same construction then works with nonnegative rational factors as well. For an arbitrary SAT witness set of uncertain emptiness, adjoining a single distinguished dummy makes the relation always nonempty. The dummy is the sole output on empty inputs, and returning a genuine witness has probability at least one half on nonempty inputs.

On the project image a true raw draw beats the registered old loss on every YES with probability at least \(1-0.55^N\) and no word can beat it on NO. A polynomial time cutoff from the uniform mean-time bound and Markov's inequality retains constant one-sided success for all large instances. Small inputs can be decided directly. Conversely, a uniform polynomial-time generator that yields a verifiably passing word with known inverse-polynomial probability on every YES already supplies the decision procedure by repetition. Applying it on the newly constructed SAT queries in this theorem then gives exact expected-polynomial sampling on **all** explicit positive rational layouts, including unrelated resized selector squares and arbitrary XOR padding. This is a uniform algorithmic implication. A sampling oracle callable only on one fixed old instance has a different interface. [Passing-word criterion](completing-raw-words-on-the-full-spin-reduction.md) · [Same-instance padding interface](comparing-the-old-word-before-and-after-xor-padding.md)

For the requested class implication, the unresolved premise is a uniform method to produce a passing old word on every YES. Under the external hypothesis \(P=BQP\), such a quantum method would imply \(P=NP\). The equivalence above identifies the exact cost of demanding a perfect physical sample once that method exists.

## Independent finite controls

Run `python3 -B experiments/exactifying_weighted_witness_draws.py`. On a three-site physical ring, the checker compares 4,096 amplified adaptive decision tapes with the compressed tree, then checks the repaired masses for a bounded finite oracle rank-search example. It verifies 78 residual probabilities and 16 projected physical weights across classical and Hadamard/Toffoli decisions. It also detects a negative residual when amplification is too weak. The finite rank-search trial tests the arithmetic; the uniform polynomial trial in the theorem is the Bellare–Goldreich–Petrank algorithm. [Checker](../experiments/exactifying_weighted_witness_draws.py)
