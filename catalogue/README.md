# Maintaining the mathematics result catalogue

[Browse the catalogue](../CONTENTS.md). Each family has a permanent project number, a descriptive mathematical title and one primary discipline. OpenAI's overview supplies the 17 discipline names, identifiers and display order. Family numbers in the two repositories are independent. [Upstream taxonomy at the version used](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex)

## Adding a result

1. Look for the mathematical question and the object under study in the catalogue. Group a principal result with companion arguments, consequences, controls, corrections and alternative proofs. Give an independent question its own number. Retain the author's manuscript title, precise hypotheses and verification status in the source.
2. Use the family's existing number, or append the next unused integer to `families.tsv` with the subject ID and a title that names the mathematical object and result. Use at least three digits. Keep every published number and its page anchor stable.
3. Add the artifact path, `decision/ID`, `case/ID` `index/original row title` or the reported `passage/…` key to `members.tsv` with its primary family. A shared implementation has one catalogue home. Other manuscripts and map records cite the exact implementation and revision they used. A Lean file in a family identifies supporting formal work. Its declarations and the note specify what has been formalized.
4. Stage new research sources, refresh the map through the reviewed research commit, then run the commands below from the repository root. Commit the registers and rendered pages together. The build reports missing record keys. Listed dependencies keep their original aliases, and prose entries link to the exact paragraph. The catalogue reads staged research files and verified historical Git objects, so unpublished working drafts are kept local.

```sh
python3 -B graph/result_catalogue.py
python3 -B graph/result_catalogue.py --check
```

## Historical links

When a report moves to a research direction in [the archive](../archive/README.md), update its path in `members.tsv` and record the old and current paths in `archive-moves.tsv`. The catalogue shows one entry for the report. The dashboard reads the topics, titles and links from the archive index. Keep its dated links under the appropriate topic heading.

Use `archive-decisions.tsv` to give historical decisions a topic title and public URL. The dashboard accepts earlier bookmarks and the catalogue retains the original membership keys. Evidence keeps its original commit and path. Current manuscript and code links use their existing repository paths. Retired artifacts link to a revision containing the file. Dependency rows link to their source lines at a committed revision. A correction belongs beside its predecessor in the family and keeps its own status and evidence.

When a published prose passage in `graph/index.md` is revised or removed, retain its family membership and record its original commit and line in `archived-passages.tsv`. The build verifies that the pinned text has the digest in the published passage ID.
