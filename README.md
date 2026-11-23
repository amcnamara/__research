# Physical information and P versus NP

**Every NP verifier in this project has a polynomial-size spacetime representation.** Give a line of finite-state cells an input and a proposed witness. Record each cell in the causal past of the answer. Checking the record requires only local comparisons. Charge one unit of energy per failed comparison or boundary condition. The minimum is exactly **zero for yes and one for no**. Reading the minimum to inverse-polynomial accuracy per term would distinguish the two. Preparing a state that attains that minimum is the unresolved computational step. [Proof in prose](research/verification.md) · [Lean theorem](PhysicalPnp/GroundEnergy.lean)

The [investigation log](INVESTIGATION.md) tells the story in chronological order. The [research index](research/INDEX.md) maps questions to declarations, assumptions, counterexamples, and open obligations.

## How a physical bound could settle the question

The same line simulates every deterministic single-tape machine, even with a fixed observer. If the machine halts in t steps, its answer reaches the origin by tick 2t + 1. Consequently, **one NP language that defeats every such local device at every polynomial deadline would prove P ≠ NP**. Lean checks that implication. A polynomial-time physical solution would require an algorithm that works uniformly from the ordinary input and a polynomial-cost deterministic classical implementation to establish P = NP. The equality question remains open. [Local simulation and both transfer implications](research/locality.md) · [Official problem statement](https://www.claymath.org/millennium/p-vs-np/)

## Which physical restrictions produce a bound?

| Resource | Result | What drives it |
| --- | --- | --- |
| Storage and horizon area | A reusable memory answering every existential query on k designated witness bits requires exactly 2ᵏ retained bits across arbitrary predicates. A single existence verdict takes one retained bit after preparation. | Translating the count into area requires an entropy cap on jointly admissible, distinguishable records. A short formula can also be stored and recomputed. [Capacity](research/capacity.md) |
| Transmission | For a split SAT problem on n variables, h preloaded bits, b feedback bits and f reply bits suffice exactly when h + 2ᵇf ≥ 2ⁿ. | The observer chooses an assignment after the formula is stored. Expressing arbitrary resulting truth tables already costs exponential input length in the worst case. [Transmission](research/transmission.md) |
| Measurement | With only independent random-assignment verdicts, error at most one third requires at least 2ⁿ/2 trials for two explicit CNFs. Joint projective readout of clean amplitude-encoded copies still needs at least 2ⁿ/9 copies. | The observer's operations matter. Adding k forced variables preserves every solution by a bijection and makes a sampled hit 2ᵏ times rarer. [Classical precision and padding](research/precision.md) · [Quantum measurement](research/quantum-readout.md) |
| Finite experimental reach | Every finite collection of observed answers agrees with a language in P and with another language outside NP. | A finite machine can hardwire the table. A verifier can be defeated on a longer, untested input. [Finite observations](research/finite-observation.md) |

The most informative failed shortcut was to fix a candidate witness and let its history settle to minimum energy. **Every rejected witness gets exactly the same score.** Even choosing the next witness adaptively can require all 2ⁿ assignment tests when this verdict is the only formula-dependent information available. The clauses and intermediate physical states are possible sources of additional information. [Pinned-energy and adaptive-query proofs](research/verification.md#does-optimizing-a-history-help-select-the-next-witness)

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
