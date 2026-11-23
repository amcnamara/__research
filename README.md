# Physical information and P versus NP

**The investigation connects P versus NP to finite-speed local computation, thermal observables and interference.** Fix an NP verifier and its polynomial bounds. From the ordinary binary input, form an ensemble of possible witnesses and their spacetime histories. Each failed local check costs one unit of energy. At a sufficiently low positive temperature, the mean violation count is at most **1/4 on yes inputs and at least 1 on no inputs**. A deterministic polynomial-time predictor for this threshold, for every verifier, exists exactly when P = NP. The project has neither a universal predictor nor a proof that one cannot exist. [Cold mean-energy theorem](PhysicalPnp/ThermalDecision.lean) · [Temperature needed for a checkable witness](research/noisy-output.md)

An exact counting result holds in a **bounded warm temperature range**. Clear the known denominator of a single partition sum. Selected low bits give the exact number of accepting certificates. Efficiently deciding just whether that remainder is nonzero for every verifier would also prove P = NP. The integer fits in polynomially many bits, while the permitted spacing between two scalar readings can be exponentially small. [Warm decision theorem](PhysicalPnp/WarmReadout.lean) · [Explanation and sharp measurement example](research/warm-readout.md)

The [investigation log](INVESTIGATION.md) tells the story in chronological order. The [research index](research/INDEX.md) maps questions to declarations, assumptions, counterexamples, and open obligations.

## How a physical bound could settle the question

A line of finite-state cells with a radius-one update rule has **exactly the tape machine’s classes P and NP** when one fixed observer reads the origin at a polynomial deadline. In one direction a machine's answer reaches the origin within $2t+1$ ticks. In the other, one tape head starts with the original input and optional certificate, computes the deadline, and evaluates the observer in polynomial time. P ≠ NP is equivalent to finding one NP language for which every local device and polynomial deadline gives a wrong answer on some input. The separation remains open. [Local equivalences and physical interpretation](research/cone-loader.md) · [Official problem statement](https://www.claymath.org/millennium/p-vs-np/)

The simulation can also satisfy a **surface-area information cap on every finite region** of a cubic grid, including irregular and disconnected regions. Put the tape on one line. Every mutable cell in a region accounts for four distinct exposed faces. For an alphabet of q symbols, face area of at least the Planck area times ln q is necessary and sufficient for this encoding to obey the prescribed cap everywhere. One finite cell size per device suffices at every input length. Both P and NP survive with their original tape-line deadlines. [Area simulation and physical assumptions](research/area-simulation.md)

## Which physical restrictions produce a bound?

| Resource | Result | What drives it |
| --- | --- | --- |
| Storage and horizon area | A reusable memory answering every existential query on k designated witness bits requires exactly 2ᵏ retained bits across arbitrary predicates. A single existence verdict takes one retained bit after preparation. | Translating the count into area requires an entropy cap on jointly admissible, distinguishable records. A short formula can also be stored and recomputed. [Capacity](research/capacity.md) |
| Transmission | For a split SAT problem on n variables, h preloaded bits, b feedback bits and f reply bits suffice exactly when h + 2ᵇf ≥ 2ⁿ. | The observer chooses an assignment after the formula is stored. Expressing arbitrary resulting truth tables already costs exponential input length in the worst case. [Transmission](research/transmission.md) |
| Measurement | With only independent random-assignment verdicts, error at most one third requires at least 2ⁿ/2 trials for two explicit CNFs. Joint projective readout of clean amplitude-encoded copies still needs at least 2ⁿ/9 copies. | The observer's operations matter. Adding k forced variables preserves every solution by a bijection and makes a sampled hit 2ᵏ times rarer. [Classical precision and padding](research/precision.md) · [Quantum measurement](research/quantum-readout.md) |
| Finite experimental reach | Every finite collection of observed answers agrees with a language in P and with another language outside NP. | A finite machine can hardwire the table. A verifier can be defeated on a longer, untested input. [Finite observations](research/finite-observation.md) |
| Equilibrium preparation | A polynomial-length cooling schedule has at least half retention per step. Uniform particles that are only filtered survive the entire schedule with probability at most 5/(4qᴷ) for K history cells of q states each. | Computing each history forward from a proposed certificate removes that loss. Obtaining the right certificate distribution remains open. [Schedule and bypass](research/thermal.md#can-gradual-cooling-prepare-the-ensemble) |
| Exact symbolic evaluation | A supplied logarithmic-width variable ordering gives a polynomial logical operation count. On a 16-spin family, a rewrite preserving every witness reduces at least 65,536 operations to 947 on the same counter. | Every ordering of the original pairwise clauses forces all 16 spins live. The rewritten constraints need only two. [Counter and ordering bound](research/frontier.md) |

The repository can also generate a polynomial-size **binary CNF** from any bounded verifier. The count-preserving variant gives exactly one satisfying assignment per accepting certificate, including shorter and empty certificates. Extending an already halted machine's observation deadline can reduce the satisfying fraction by an arbitrarily large power of two. A one-step always-yes example has fraction 2⁻⁸⁹⁶ at deadline one and 2⁻²¹¹² at deadline two. [Clause generator](research/history-cnf.md) · [Witness-count and padding proofs](research/parsimonious-cnf.md)

An interference construction expresses the same witness count as a signed sum of a sparse cubic Boolean polynomial. Quadratic sums admit an exact polynomial-work elimination. Applying it to a cubic by fixing variables can cost at least $2^{895}$ logical operations even for the one-step verifier above. Other representations behave differently. On independent three-bit interactions the entire sum factors, and a family with few accepting witnesses has a fixed polynomial-size collection of parity tests. For an arbitrary verifier, a polynomial-size table fixed for each input length also permits one exact parity reading of a composed formula. An executable calibration can build those tables by exact counting. Even its first branch choice can encode SAT. Producing suitable settings and the final reading in deterministic polynomial time remains open. [Cubic compiler](research/cubic-encoding.md) · [Split bounds and factorization](research/phase-split-bounds.md) · [Sparse parity readout](research/sparse-moments.md) · [One reading with length-dependent settings](research/isolation-advice.md) · [Uniform calibration and its cost](research/conditional-isolation.md)

## Research context

Local Turing-machine simulation and physical proposals for SAT have direct precedents. Recent research includes certified projected compilation and numerical studies of analog Ising machines on SAT instances. The narrower question pursued here is which lower bounds survive a change of encoding, readout or allowed preprocessing. The experiments and literature comparisons support that choice of tests. Establishing research priority would require a broader literature review. [Smith, 1971](https://alvyray.com/Papers/CA/UniversalCA_1D.pdf) · [Ohya and Volovich, 1999](https://arxiv.org/abs/quant-ph/9912100) · [Bryant, Tan and Heule, SAT 2025](https://doi.org/10.4230/LIPIcs.SAT.2025.8) · [Analog Ising study, 2026](https://www.nature.com/articles/s42005-026-02781-7)

## Reproducing the checks

The repository pins Lean 4.19.0 and the matching mathlib revision. With Elan's `lake` on your path, run these commands from the repository root. The first two fetch the compiled dependencies used by the source files.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build Cache.Main
awk '/^import Mathlib\./ {print $2}' PhysicalPnp/*.lean | sort -u |
  xargs lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake build
lake env lean scripts/Audit.lean
```

On this workstation Elan is available under `$HOME/.elan/bin`. Once the dependencies are present, the last two commands suffice. The audit traverses every imported project theorem and its dependencies, detecting admitted proofs and axioms beyond Lean's standard foundations. Physical assumptions such as the horizon entropy cap appear as theorem hypotheses.
