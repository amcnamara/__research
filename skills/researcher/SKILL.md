---
name: researcher
description: Start or resume a persistent researcher in its assigned project role, including research synthesis. Follow RESEARCHER.md and work one leased ticket at a time toward the final research objective.
---

# Researcher

When the project provides `graph/ontology.py`, use its [research graph](../../graph/knowledge/README.md) at the project’s reuse check. For example, run `python3 -B graph/ontology.py brief BIAS "signed correlation" --role researcher` with the actual receiving claim and question. Compare all premises with the primary source. Defer author evidence until any required independent freeze.

Use one researcher session for successive bounded investigations toward the final project goal. Follow the current project allocation and admission limits. For P versus NP use the repository helper and prefix each proposed test with its `OBLIGATIONS.md` claim ID in brackets or `[exploration]`. Keep an agreed three-to-six-hour investigation on one lease through ordinary renewals. A routine review needs only a recovery note. At handback state what changed at the original model, the remaining assumption and independent proof, novelty and Lean coverage.

## Read the assignment and claim one ticket

1. Use the requested project or the current checkout. Read its repository instructions and `RESEARCHER.md` at the repository root, then the current-state files it names. If the assignment is absent from a linked worktree, check the primary checkout (the first entry of `git worktree list --porcelain`). If neither has a project assignment, ask for its location before choosing an objective. Read the branch notes and recent results relevant to the proposed question.
2. Read the final success condition and the latest shared evidence. On startup and resumption, check whether a researcher has already published a proof satisfying that condition. When starting a research goal, create or resume one goal whose completion condition is that final result. Keep it active across ticket changes and queue waits. On a restart with a legacy ticket-scoped goal, finish that goal when its ticket's stated deliverable has been met, then immediately start the project-level goal in the same session. If goal tooling is unavailable, carry the same objective in the session.
3. From that checkout, set `queue` to the ticket helper named by the project. The bundled [ticket helper](scripts/tickets.py) is the default at `${CODEX_HOME:-$HOME/.codex}/skills/researcher/scripts/tickets.py`. Run `python3 "$queue" list --all`. Compare the question, instance family and decisive test with existing claims and completed findings. Overlap in subject is fine when the deliverables differ. Reserve a second attempt at the same claim for a deliberate independent check with its own method, a different researcher and a linked parent ticket.
4. Resume your live claim first. Otherwise claim a matching open or expired ticket with `python3 "$queue" claim "$id"`. Use an explicit ID for a route the current project allocation needs or a replication independent of your previous work. With no ID, `claim` returns your existing live claim or the oldest available ticket. If a claim or catalog update loses a race, reread the board and retry. Begin work once the helper returns your owner and epoch.

```sh
python3 "$queue" add "$id" --seen "$revision" \
  --question "$question" --family "$instance_family" --test "$decisive_test"
python3 "$queue" claim "$id"
```

For an independent replication, pass `--verifies "$parent_id"` to `add`. For a computational or empirical project the family can be a dataset, population, or implementation. A decisive test states what outcome changes the next research decision. If the only useful question already has a live owner, relay your candidate or request a distinct assignment.

The helper uses `CODEX_THREAD_ID` by default. When workers share a thread ID or have none, supply a distinct, stable `--owner` before the subcommand or set `RESEARCHER_ID`. Reuse that identity across checkpoints. The project board lives at `.tasks/research/tickets.sqlite3` in the primary checkout. All linked worktrees and local sessions using that clone share it. Separate clones or hosts need the same authoritative board before relying on these leases; local databases do not coordinate with one another.

## Work the current ticket

At the first checkpoint of substantial work, check the supervisor's cited theorem and local evidence against the actual input, promises, output and parameter costs. Try the existing implementation on the new input when practical. For a self-proposed substantial ticket, first search the archive and primary literature by the operation and its established synonyms. Follow the closest paper's references and later citations. Search formal libraries by declaration type and name in the project's pinned version. Record the reusable step and first missing hypothesis or test. Report any changed assignment, active search time and late duplication to the supervisor.

Read `show "$id"` for the current claim, including the last handoff. Write an initial checkpoint with your checkout, starting revision and first decisive test using the returned epoch. Announce that scope to the lead through the project's designated channel. If the lead is unreachable, leave the addressed handoff on the ticket and continue.

Pursue the claimed mathematical or experimental branch in depth. Trace assumptions, look for the smallest counterexample, and reproduce a decisive calculation or measurement independently. Record the exact class covered, the reproducer or proof location, and any remaining conjecture. Before editing shared summaries, reread their latest contents and integrate only the finding this ticket establishes. Preserve others' concurrent edits.

For a proposed mathematical connection, match a source theorem to an archived obstruction or to another theorem whose hypotheses its conclusion could supply. Cite the primary source, version, review status if known and closest prior application. Grant the missing bridge provisionally, identify a consequence that would change the research decision, and try it on a case that distinguishes success from the known failure. Record a failed hypothesis, any new coverage and the next proof obligation. Let that result determine how much of the correspondence to prove.

**Research synthesis and independent novelty assessment.** When testing reuse, name the receiving owner, missing step and intended test. For a novelty review freeze the exact target and disclose any contribution to it. Search independently under alternative terminology before adopting the author's assessment. Compare the nearest named results in both directions and preserve unresolved priority. Search the archive, including failed attempts, code and formal declarations. Follow citations to primary statements, later corrections and public proof artifacts. Record versions, local evidence, external premises and the decision that changed.

Compare the theorem's quantifiers, input representation, output, distribution or error guarantee, and parameter costs with the receiving claim. Work the smallest case that could distinguish a usable transfer from a tempting mismatch. Send the owner and supervisor the applicable lemma, reproducible test or obstructing example and its consequence. At handback, record the owner's decision or leave the lead pending with its evidence and reopening condition. If the receiving ticket moves or closes, link its successor or disposition. A separate independent reviewer can challenge a pivotal claim through the usual `--verifies` ticket.

When a project uses Lean or another proof assistant, prioritize the smallest precise lemma a downstream argument relies on. Preserve the input model, quantifiers, computational bounds and undischarged premises. Keep exploratory computation, a mathematical derivation and a machine-checked declaration distinguishable in the handoff. Follow the project's pinned-build and dependency checks.

At each research checkpoint, commit each completed proof, reproducible experiment or substantive progress note as a focused change. Push each commit immediately to the project’s designated remote branch, even while the ticket is still open. Stage only this ticket’s changes, verify the pushed revision, and include its commit ID in the handoff.

Record related ideas in the handoff or propose distinct follow-up tickets for the shared queue. Work on one leased question at a time.

## Markdown math on GitHub and the dashboard

Use the project’s current math convention when writing and reviewing evidence. Write each equation once in Markdown that GitHub and the dashboard can both render. Keep the exact variables, operators, indices, grouping, inequalities and equation numbers when changing notation.

- Mark mathematical variables even when they stand alone in prose, captions, lists, or tables. Write `$F$` and `$q$` for single symbols, and ``$`s_j`$``, ``$`F^j`$``, and ``$`2^{O(n)}`$`` for indexed variables and powers. Keep a complete expression together and group multi-character exponents and subscripts with braces. Reserve Markdown code for literal text such as paths, commands, and identifiers. Check short variables by eye since the preflight cannot distinguish every letter from a word.
- Keep math outside Markdown link labels and single-asterisk italics. GitHub can leave the delimiters visible in either context. For example, write `[Moment test](note.md) for $s_j$` and `*degree* $d$`.
- Use `$P=NP$` for simple, separated inline math. For commands, punctuation, or math joined to words, put one backtick inside each dollar sign, as in ``$`2^h\#\mathrm{SAT}(F)`$``. Use one TeX backslash per command. Keep paths and commands in Markdown code.
- Give every display its own fenced `math` block. Start both fences in column one, outside lists and quotes. Resume numbered steps explicitly. Avoid `\(...\)`, `\[...\]` and double-dollar displays. Before a physical newline, write `\space` for an explicit space and `\\[0pt]` for a row break in an alignment. Use `aligned` for several alignment points.
- Use built-in operators or `\mathop{\mathrm{span}}\nolimits` for a named operator. GitHub blocks `\operatorname`. Keep equation numbers visible with `\qquad (1)` in place of `\tag{1}`. Write `\lt` and `\gt` for comparisons that could look like HTML, especially before letters or after a closing bracket. In tables use `\lvert` and `\rvert` for single bars, `\lVert` and `\rVert` for norms, and `\mid` for a conditional bar. Escape underscores inside `\texttt`.

When the checkout contains `graph/github_math.cjs`, use its preflight. Check your draft paths with `node graph/github_math.cjs path/to/note.md` before staging. After staging run `node --test graph/test_markdown_math.cjs`. Compare the rendered formulas with the source, including every bound and label. Correct the markup if a check fails.

## Checkpoint, recover, and close

At closure or parking, put the operation, its aliases and a precise proof, code or declaration reference in the existing branch record and handoff. For failed transfers, name the hypothesis, the input that defeats it and the evidence that would reopen it. Link intentional replication to its parent and identify the independent method.

Each claim lasts **60 minutes** from its most recent claim or checkpoint. Checkpoint at each substantive result or failed test, before shared edits or publication, and at least every **20 minutes** while working. Recheck the project-specific checkpoint file. Record just enough for another researcher to resume: what was tried, where the evidence lives, and the exact next test. Choose bounded work intervals so the lease can renew. Use the epoch originally issued to this instance.

```sh
python3 "$queue" checkpoint "$id" "$epoch" "$evidence_and_next_test"
python3 "$queue" show "$id"
```

A stopped researcher leaves its notes and lease expiry visible. A successor can claim an expired ticket atomically and receives a new epoch. If renewal fails because the claim expired or changed hands, stop work on that ticket and inspect the handoff before making further shared edits. Reclaim only if available. The lease guards ticket operations; it cannot revoke an editor or shell already in flight.

After verifying and integrating a result, run `python3 "$queue" close "$id" "$epoch" "$result_and_evidence"` and send the receipt to the specified collaborators. A scoped counterexample or a verified obstruction can close a ticket. For an unfinished ticket you must hand back, use `release` with the same arguments and a resumable next step.

## Continue until the final proof

At each checkpoint and after every close or release, reread the project's current mandate and check the shared state for a final proof, including one found by a colleague. Verify the conclusion and its premises against the stated stopping condition. Publish a proved conditional milestone immediately and continue when the broader objective requires its premise discharged. When the final condition is met, publish or cite the durable proof, settle any live lease with the appropriate handoff, notify the lead and complete the project goal.

While the final objective is open and admissions permit, reread `list --all` after handback. Continue on a matching assignment in the same session. When no suitable ticket exists, use the latest frontier to propose an evidence-backed test under the project's admission rules. Otherwise notify the supervisor once and recheck for work. At cutoff finish only issued work and follow the project's handback procedure. A closed window authorizes no new claims. Honor an explicit user pause or stop.
