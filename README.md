# Agentic Investigation of P vs NP

This project is an experiment on how to scale up automated research beyond a single agent while coordinating progress towards a [broad research goal](./GOAL.md). A ticket queue is used for prioritizing work and codex messages are used for coordination between the supervisor and researcher agents. Intermediate results are classified into a taxonomy and embedding space that make searching previous lemmas more robust during goal refinement. For more details on how the agents are structured to work together effectively see the `Team` section below.

Explore the [research dashboard](https://amcnamara.github.io/__research/) to follow research decisions, results, and their supporting evidence. If you're navigating GitHub's file viewer some very long files exceed the preview limit and are further broken down [here](graph/math/README.md).

Query the [research graph](graph/knowledge/README.md) by hypothesis, resource budget, accessible information, proof status or source. It links project records with public Lean declarations and literature.

Browse the mathematics [result catalogue](CONTENTS.md). It includes historical proofs, unsuccessful attempts, experiments, and Lean sources.

## Team

The [supervisor](SUPERVISOR.md) coordinates eight [researchers](RESEARCHER.md). The [proof register](OBLIGATIONS.md) shows what each candidate argument still requires. The [independent reviews](metrics/proof-reviews.md) distinguish proof coverage, originality relative to published work and relevance to the main problem.

| Researchers | Focus |
|---|---|
| 3 | Unrestricted lower bounds and barriers for general circuits, uniform time and full public input |
| 2 | Deterministic SAT search and uniform witness recovery |
| 1 | Quantum algorithms and conditional complexity |
| 1 | End-to-end formal verification of a consequential reduction |
| 1 | Independent novelty assessment and synthesis |

Promising arguments get three to six hours with one owner across routine checks. At each audit compare what follows for the original problem, which assumptions remain and which strategies a counterexample has ruled out. Ticket counts track operations. The [staffing baseline](metrics/research-capacity.md) separates researcher effort, review concentration and shared file activity.

Apply the research weights in [GOAL.md](GOAL.md) to mathematical potential (50%), progress per unit of effort (35%) and exploration (15%), with a penalty for stagnation.

The shared [ticket board](skills/researcher/scripts/tickets.py) records ownership, leases and handbacks. The supervisor tracks the research in three complementary records.

- [STATE.md](STATE.md) describes what the evidence establishes.
- [STRATEGY.md](STRATEGY.md) explains decisions to continue or redirect work.
- [FRONTIER.md](FRONTIER.md) identifies open questions and decisive tests.

For further details read the [supervisor brief](SUPERVISOR.md) and [researcher brief](RESEARCHER.md).

## License and attribution

Alexander McNamara licenses the original material in this repository under the Creative Commons Attribution 4.0 International license (CC BY 4.0). This includes research notes, proofs, Lean files, and experimental code. Third-party material retains its own terms. [Full license](LICENSE)

When citing a lemma or reusing code, please credit Alexander McNamara and any other creators identified in the source. Give the title of the note or file, identify the lemma or function you used, and link to the exact revision. You can cite the repository this way before a preprint exists. When sharing licensed material, identify any changes and include the [CC BY 4.0 license link](https://creativecommons.org/licenses/by/4.0/).

If a result from this repository makes a substantive contribution to a new proof or paper, please contact me to discuss collaboration and co-authorship. This is a voluntary request, separate from the license terms.
