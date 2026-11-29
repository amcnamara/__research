# First-read colors for adaptive verifier witnesses

The finite read bound of d80d03ef holds for arbitrary honest reference choices, including histories that continue after a successful comparison. If at most \(s\) different witness names verify on any table, and each tested accepting path uses at most \(v\) distinct addresses, all the rounds together reveal at most \(sv(v+1)/2\) new addresses. At most \(sv\) rounds reveal any new address. A successful final comparison certifies the returned name on every table extending its observed path. These three statements have been checked by the Lean 4.19.0 kernel with trust zero. [Original relation and reference procedure](how-many-verifiable-witnesses-can-a-quantum-oracle-search-need.md) · [Lean declarations](../lean/ColoredVerifierTranscripts.lean)

## A common table for each color

Let a witness name specify a deterministic binary verifier tree. Its queries may depend on earlier answers and an address may occur several times. A fixed ordinary input and classical base can be incorporated into this tree. The true table is arbitrary. Each round supplies a reference agreeing with every previously observed true answer and a name accepted at that reference. Read all previously unknown addresses in its accepting path from the true table. The proof allows arbitrary initial pins.

When an address is first read, record the color of that round and its reference bit. Initially known addresses may all have color zero. Give the current round a nonnegative color absent from the recorded colors of the **old** addresses on its path. If there are \(h\) old addresses, some color in \(\{0,\ldots,h\}\) is available. The Lean function computes such a color by bounded search. With \(\ell\) distinct addresses on the path, \(r\) fresh ones and color \(c\), this gives \(r+c\le\ell\).

For each color \(c\), start with the true table and overwrite addresses first read at color \(c\) by their reference bits. Every accepting path of color \(c\) replays in full on this one table. Its fresh addresses have their own reference values. Its old addresses have other colors, so they retain their true values and the reference agrees there. Later rounds never change first ownership. These tables witness compatibility in the proof. The reference algorithm computes colors using only its paid observations and the supplied accepting paths.

Only rounds with \(r>0\) contribute reads. No two such rounds of one color can have the same witness name. Indeed, deterministic verification of that name on the common table follows the same complete path in both rounds. Its addresses were already observed in the earlier one, contrary to the later fresh read. This also explains why a valid name may reappear in a different color. Each color has at most \(s\) paid paths, even when arbitrarily many names are available across different tables. Summing the per-round bound \(r\le v-c\) over colors \(0,\ldots,v-1\) proves the triangle. Each failed comparison has a fresh disagreement, giving the \(sv+1\) cap on reference calls for the stop-on-success procedure. The width-zero case takes one reference call and zero true reads.

The Lean construction defines the actual walk of the verifier, removes duplicate addresses, computes the old and fresh parts, selects a color, and constructs its full table. The theorem `observed_domain` identifies the owner map's domain with the initial pins and complete earlier paths. `distinct_true_reads` proves the concatenated fresh lists contain no duplicates. `color_replay` and `color_names_nodup` certify both prerequisites for counting names. The two cost bounds are `triangular_reads` and `paid_rounds`. The declarations `failed_pays` and `matched_certificate` connect them to the stop rule. The address and witness types need no finite enumerations in the proof. Finite Boolean tables are obtained by using a finite address type.

## What the history assumptions exclude

With one name, let its verifier read a complete binary tree of depth \(v\) and accept at every leaf. The true table contains ones everywhere. Feed the reference procedure every possible prefix of length \(v-1\) in lexicographic order, using a final one at its last query. Every reference accepts, the previous rounds all disagree with the truth, and the last comparison succeeds. The union has \(2^v-1\) distinct reads, already seven against a budget of six at \(v=3\). These references reuse earlier observed addresses with contradictory bits. The example concerns this reference policy on a trivial relation.

Under the honest rule itself, take a depth-two verifier asking a root and then one of two children. Two successive accepting references for the same name can disagree at the root. Their fresh sets are disjoint and contain no conflicting prescriptions. Counting names after testing compatibility only on fresh sites would count the same name twice. The proof replays the full path, including the root.

The independent enumeration tried every compatible reference and accepted name on 256 three-bit families, including adaptive branching and repeated actual queries. It checked 94,961 rounds, 25,382 repeats of a name on different paths, 56,764 complete path replays and 59,485 final certificates on all extensions. Seven inconsistent histories with depths three through nine exceed the claimed budget when old pins are ignored. [Independent finite enumeration](../experiments/check_colored_verifier_transcripts.py)

## Sharp cost from the widths of jointly valid witnesses

For \(j\ge1\), let \(s_j\) bound the number of distinct names which are valid on any one table **and whose verifier on that table actually reads at least \(j\) different addresses**. The sharper Lean theorem `profiled_reads` gives the hard bound
\[
                         \sum_{j=1}^v j\,s_j .
\]
It needs no bound on the number of zero-read names. Acceptance and path width are both evaluated on the same table.

Indeed a paid path of width \(\ell\) and color \(c\) costs at most \(\ell-c\). Give it one unit at each integer level \(c<j\le\ell\). At level \(j\) only \(j\) colors can contribute. Within each color every contributing name accepts on its common table, with its entire original deterministic path and therefore its original width. Each color can contribute at most \(s_j\). Summing proves the formula. Constant \(s_j=s\) recovers the original triangle. Any true-query lower bound on a total relation must fit under this profile budget for every total verified refinement with a read-free answer map.

The bound is sharp for arbitrary nonincreasing integer profiles, as a guarantee for all legal reference choices. Take \(s_j-s_{j+1}\) disjoint groups of width \(j\), with \(s_{v+1}=0\). In a width-\(d\) group the unique valid name gives the first zero among \(d\) designated bits together with the \(d-t\) private filler bits behind that first zero at position \(t\), or gives a default if none is zero. Checking a name can run the group decoder and compare, using precisely \(d\) distinct addresses on every accepting path. Therefore the number of width-at-least-\(j\) valid names is exactly \(s_j\) at every table. At a truth with all designated bits one and fillers zero, the known-ones reference can exhaust each group in turn. Its fresh reads in that group are \(d,d-1,\ldots,1\), with a final free default. Summing their triangles gives exactly \(\sum_j j s_j\). At the all-zero profile a zero-read default suffices for totality.

For \(v^2\) groups of width one and one group of width \(v\), the sharp cost is \(v^2+v(v+1)/2\). The old maximum multiplicity and width alone give \((v^2+1)v(v+1)/2\). The sharp policy statement permits any eligible name at each reference. A policy deliberately committing to the easiest group has its own guarantee.

## Reproduction and scope

The profile checker found a strict improvement on 87 of the 256 three-bit families. It exercised 461 attaining policies with heterogeneous widths, covering 11,550 actual reference reads.

The project pins Lean 4.19.0. From the repository root run the following commands.

    (cd lean && lean --trust=0 -DwarningAsError=true ColoredVerifierTranscripts.lean)
    python3 -B experiments/check_colored_verifier_transcripts.py
    python3 -B experiments/check_bounded_witnesses_on_unknown_tables.py

The ten axiom reports list only `propext`, `Classical.choice` and `Quot.sound` as applicable. The kernel checks finite read accounting and replay. Efficiently obtaining an accepted name at each explicitly represented reference is a separate computational hypothesis. With such a finder the original simulation uses its guarantee on the references and the certified cap on actual table queries. A robust ordinary separation or either desired implication from \(\mathrm P=\mathrm{BQP}\) remains open.
