# Agentic Investigation of P vs NP

This project is an experiment on how to scale up automated research beyond a single agent while coordinating progress towards a [broad research goal](./GOAL.md). A ticket queue is used for prioritizing work and codex messages are used for coordination between the supervisor and researcher agents. Intermediate results are classified into a taxonomy and embedding space that make searching previous lemmas more robust during goal refinement. For more details on how the agents are structured to work together effectively see the `Team` section below.

Explore the [research dashboard](https://amcnamara.github.io/__research/) to follow research decisions, results, and their supporting evidence. For long files that exceed GitHub’s preview limit, [read the equations with their surrounding paragraphs](graph/math/README.md).

Browse the mathematics [result catalogue](CONTENTS.md). It includes historical proofs, unsuccessful attempts, experiments, and Lean sources.

## Current research objectives

The goal is an unconditional resolution of P versus NP. The team also studies what would follow **if P = BQP**. That equality remains an external hypothesis. Neither objective has been reached.

The [next investigations](FRONTIER.md#parallel-investigations-under-the-conditional-objective) ask how to generate a useful quantum signal from a public formula, find a first witness without enumerating all witnesses, test which proof lower bounds survive a change of encoding, and recover which sites two modular constraints share. The [quantum review](branches/quantum-research-from-physical-machines-to-public-witnesses.md) traces the original physical Turing machines and compares their lessons with published research. The [strategy](STRATEGY.md#when-to-search-a-restricted-family) explains when to expand or resume a search of restricted families.

## Team

During a research run, one [`$supervisor`](./skills/supervisor) session coordinates eight [`$researcher`](./skills/researcher) sessions. All of the agents are running `gpt-6.3-astra-max`.

- Constructive research (1) — Choose restrictions from the public equations and recover a first witness.
- Quantum construction (1) — Develop and test quantum algorithms that start with the public input and pay for preparation, interference and readout.
- Sustained investigation (1) — Maintain ownership of a promising theorem or unresolved problem across research iterations.
- Lower bounds and separation (1) — Investigate fundamental computational limitations and establish when restricted results generalize.
- Mathematical discovery (1) — Propose new mathematical connections and test their predictions on examples and counterexamples.
- Research synthesis (1) — Start from a proof step another researcher needs. Search earlier project results and public research, test whether a theorem or obstruction applies, and hand the owner evidence that can change their next step.
- Independent verification (1) — Challenge pivotal claims through independent derivations, counterexamples, replication, and formal verification.
- Adaptive exploration (1) — Test competing hypotheses and pursue emerging opportunities as research priorities evolve.

The supervisor manages a shared ticket board where researchers pull work and update progress, and researchers communicate their findings directly with the supervisor using [Codex messages](https://learn.chatgpt.com/docs/developer-commands?surface=cli#cli-codex-queue) and record proofs and other artifacts in the repository.

The supervisor also reviews priorities hourly, and aligns research objectives based on the following heuristics:
- 50% for a direction's mathematical potential
- 35% for recent progress per unit of effort
- 15% for exploration, with a penalty for stagnation

The supervisor maintains three files to establish a log of [exploration and exploitation](https://en.wikipedia.org/wiki/Multi-armed_bandit) of the research objective:
- [STATE.md](./STATE.md) contains verified results, what they cover, and what remains open.
- [STRATEGY.md](./STRATEGY.md) contains reasoning behind current research focus, evidence for continuing or redirecting, etc.
- [FRONTIER.md](./FRONTIER.md) exploring open questions or alternate areas of research focus, and what outcomes should drive decision making.

For further details read the [supervisor brief](SUPERVISOR.md) and [researcher brief](RESEARCHER.md).

## License and attribution

Alex McNamara licenses the original material in this repository under the Creative Commons Attribution 4.0 International license (CC BY 4.0). This includes research notes, proofs, Lean files, and experimental code. Third-party material retains its own terms. [Full license](LICENSE)

When citing a lemma or reusing code, please credit Alex McNamara and any other creators identified in the source. Give the title of the note or file, identify the lemma or function you used, and link to the exact revision. You can cite the repository this way before a preprint exists. When sharing licensed material, identify any changes and include the [CC BY 4.0 license link](https://creativecommons.org/licenses/by/4.0/).

If a result from this repository makes a substantive contribution to a new proof or paper, please contact me to discuss collaboration and co-authorship. This is a voluntary request, separate from the license terms.
