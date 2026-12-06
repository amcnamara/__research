# Agentic Investigation of P vs NP

This project is an experiment on how to scale up automated research beyond a single agent while coordinating progress towards a [broad research goal](./GOAL.md). A ticket queue is used for prioritizing work and codex messages are used for coordination between the supervisor and researcher agents. Intermediate results are classified into a taxonomy and embedding space that make searching previous lemmas more robust during goal refinement. For more details on how the agents are structured to work together effectively see the `Team` section below.

Explore the [research dashboard](https://amcnamara.github.io/__research/) to follow research decisions, results, and their supporting evidence.

Browse the mathematics [result catalogue](CONTENTS.md). It includes historical proofs, unsuccessful attempts, experiments, and Lean sources.

## Team

During a research run, one [$supervisor](./skills/supervisor) session (`gpt-6.2-astra-ultra`) coordinates seven [$researcher](./skills/researcher) sessions (`gpt-6.2-astra-max`).

- Two build algorithms for finding SAT witnesses.
- One owns the [bipartite matching witness question](FRONTIER.md#sustained-bipartite-matching-assignment) across audits.
- One investigates lower bounds and their transfer to unrestricted computation.
- One explores connections with prior mathematics.
- One independently checks pivotal results, including the matching milestones.
- One investigates competing hypotheses.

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
