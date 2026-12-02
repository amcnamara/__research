# P versus NP research

Explore the [research dashboard](https://amcnamara.github.io/__research/) to follow research decisions, results, and their supporting evidence.

Browse the mathematics [result catalogue](CONTENTS.md) by discipline and numbered family. It includes historical proofs, unsuccessful attempts, experiments and Lean sources.

## Agentic research team

The project ran with 8 concurrent Codex sessions, one ran the [$supervisor](./skills/supervisor) skill (with `gpt-6.2-astra-ultra`) and seven ran the [$researcher](./skills/researcher) skill (with `gpt-6.2-astra-max`). Of the researchers:
- 2x built algorithms for finding SAT witnesses
- 2x investigated lower bounds and how far they extend
- 1x explored connections with prior mathematics
- 1x independently checkd results
- 1x investigated competing hypotheses

The supervisor managed a shared ticket board where researchers would pull work and update progress, and researchers would communicate their findings directly with the supervisor using Codex messages and would record proofs and other artifacts in the repository.

The supervisor also riviewed priorities hourly, and would align research objectives based on the following heuristics:
- 50% for a direction's mathematical potential
- 35% for recent progress per unit of effort
- 15% for exploration, with a penalty for stagnation

For further details read the [supervisor brief](SUPERVISOR.md) and [researcher brief](RESEARCHER.md).

## License and attribution

Alex McNamara licenses the original material in this repository under the Creative Commons Attribution 4.0 International license (CC BY 4.0). This includes research notes, proofs, Lean files, and experimental code. Third-party material retains its own terms. [Full license](LICENSE)

When citing a lemma or reusing code, please credit Alex McNamara and any other creators identified in the source. Give the title of the note or file, identify the lemma or function you used, and link to the exact revision. You can cite the repository this way before a preprint exists. When sharing licensed material, identify any changes and include the [CC BY 4.0 license link](https://creativecommons.org/licenses/by/4.0/).

If a result from this repository makes a substantive contribution to a new proof or paper, please contact me to discuss collaboration and co-authorship. This is a voluntary request, separate from the license terms.
