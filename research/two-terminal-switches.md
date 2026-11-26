# Can two terminal readings carry an entire SAT question?

A switch has three positions. Its off position changes nothing. Each of its other positions toggles the parity at two distinct numbered junctions. Given only the four addresses on each switch and the addresses of two terminals, can the switches be set so the terminals are odd and every other junction is even? The required reading always contains exactly two bits. Closely related path problems with forbidden pairs and edge colors have long been studied. Here the public directory, physical changes, recovered SAT witness and experiments with signed currents use the same records. [Forbidden-pair paths](https://kam.mff.cuni.cz/~kolman/papers/fpath3.pdf) · [Two-terminal rainbow paths, Theorem 2.3](https://eldar.cswp.cs.technion.ac.il/wp-content/uploads/sites/55/2016/04/rainbow_final.pdf) · [Endpoint format](../PhysicalPnp/ClauseTwoTerminalContacts.lean)

## Building the panel

Arrange the variables and clauses in series. A variable stage has two routes, one for each truth value. A clause stage has one direct route for each literal occurrence. Make a private junction by cutting into the variable route that falsifies that literal. Give the occurrence one switch. It can close that cut or supply the direct route through its clause. Each switch can do at most one of those jobs. A dummy variable keeps the two terminals distinct even for an empty formula. With $n$ variables, $c$ clauses and $q$ literal occurrences, the panel has $n+q+1$ switches and $n+c+q+2$ junctions. [Construction and geometry](../PhysicalPnp/ClauseTwoTerminalCNF.lean) · [Joining the private segments](../PhysicalPnp/ClauseTwoTerminalTally.lean)

To light just the terminals, each private junction must receive either both adjacent variable segments or neither. Following these equalities to the variable switch forces its chosen route to be continuous. Along the chain an odd number of routes must cross every stage. Each variable therefore chooses a truth value. Each clause uses at least one occurrence whose variable route left its switch available. Reading the variable switches gives a satisfying assignment. Conversely a satisfying assignment can supply one true occurrence in every clause while closing every cut on its chosen variable routes. An empty clause has no route to supply. [Conservation at the splices](../PhysicalPnp/ClauseTwoTerminalFlow.lean) · [Two directions of the SAT equivalence](../PhysicalPnp/ClauseTwoTerminalCNF.lean)

The standalone file stores a width, two terminal addresses and four endpoint addresses per switch. Unary addresses make the polynomial expansion explicit. Translating an $L$-bit SAT file writes at most $12(L+1)^2$ bits. A construction using indexed occurrence records makes at most $3(L+1)^2$ comparisons to locate previous cuts. A proposed physical setting takes two bits per switch and can be replayed directly. The standalone reader returns an original-verifier-accepted SAT mask. The Lean equivalence with P = NP applies to an ordinary machine deciding the composed language on the original SAT spelling. The separate native transfer for a decider on standalone panel bytes states its polynomial single-tape encoder premise explicitly. [Encoding and raw equivalence](../PhysicalPnp/ClauseTwoTerminalRaw.lean) · [Comparison count](../PhysicalPnp/ClauseTwoTerminalConstruction.lean) · [Certificate and native transfer](../PhysicalPnp/ClauseTwoTerminalTicket.lean)

With one changed coordinate per active setting, a bipartite matching finds the requested switch settings in polynomial indexed work. Two changed coordinates suffice for the full SAT construction. The count measures the number of addresses per setting. Cable length, spacing and the time for a signal to travel between its endpoints are additional geometric quantities. [One-coordinate reader](../PhysicalPnp/ClauseSyndromeAxisWork.lean) · [Two-coordinate controls](../scripts/CheckTwoTerminal.lean)

## Feasibility at a panel boundary

Split the switches into two lists $F$ and $G$, keeping each switch and its three legal settings together. Let $S_F$ and $S_G$ be the junctions touched by each list. Their intersection $B$ is the boundary. Fix the desired final pattern $t$. A query supplies a set $b\subseteq B$ of lights that $F$ must toggle an odd number of times. The Boolean answer $R_F(b)$ is yes when some setting of $F$ produces exactly $p=(t\setminus S_G)\cup b$. The junctions beyond $G$ already need their final values. The two pieces fit when $G$ can produce $p\mathbin{\triangle}t$, where $\triangle$ is XOR. Thus the decision for the whole panel is an OR over compatible boundary patterns. If a requested light lies beyond both pieces, every query fails. [Reachable switch settings](../PhysicalPnp/ClauseSyndrome.lean) · [Composition of two pieces](../PhysicalPnp/ClauseSyndromeReader.lean) · [Support at a cut](../PhysicalPnp/ClauseSyndromeCutLayout.lean)

<details>
<summary>Lean proof for arbitrary switch lists, targets and empty boundaries</summary>

```lean
import PhysicalPnp.ClauseSyndromeCutLayout
open PhysicalPnp.ClauseSyndrome PhysicalPnp.ClauseSyndrome.Cut
open scoped symmDiff

example (F G : List (Cell r)) (t : Signal r) :
    t ∈ outputs (F ++ G) ↔ ∃ b ⊆ bag F G,
      let p := (t \ support G) ∪ b
      p ∈ outputs F ∧ p ∆ t ∈ outputs G := by
  rw [outputs_split]
  constructor
  · rintro ⟨p, hp, hq⟩
    refine ⟨p ∩ support G, Finset.inter_subset_inter (output_subset _ _ hp) (by rfl), ?_⟩
    have eq : (t \ support G) ∪ (p ∩ support G) = p := by
      ext i
      have reach := @output_subset _ G (p ∆ t) hq i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_symmDiff] at *
      tauto
    simpa only [eq] using And.intro hp hq
  · rintro ⟨b, _, hp, hq⟩
    exact ⟨_, hp, hq⟩
```

</details>

### First experiments

**The fixed-cut experiment is complete.** At the original cut with $3^m$ feasible patterns, each disjoint four-junction block admits three settings. At most $m$ four-bit tests decide a query, and a successful scan recovers a setting that replays on the full panel. All 256 queries at two switches agreed with the explicit table. At 24 switches the all-zero query used 96 bit probes with 282,429,536,481 possible rows. The survey of public endpoints also detects overlapping blocks. [Midpoint theorem and replay](../PhysicalPnp/ClauseSyndromeCutProductDirectory.lean) · [Executable comparison](../scripts/CheckSharedBoundary.lean)

**The coupled panels remain a benchmark.** On two four-switch files, each had 81 locally legal patterns and 512 patterns with the required parity. Their intersections contained zero and two patterns respectively. The accepted patterns replayed on the physical switches and verified on the original SAT file. The general shared-pattern equivalence and the recovery of SAT from exact replica meters are proved. Finding a common pattern efficiently on every input, or paying for a sufficiently accurate meter from the public wiring, remains open. We have closed this route as the primary objective. It gives the surface investigation a concrete example where counting possible records greatly overstates the work of answering one query. [Original-word equivalence](../PhysicalPnp/ClauseTwoTerminalSharedBoundary.lean) · [Exact replica readouts](positive-replica-readouts.md) · [New geometric investigation](hypersphere-tape.md)

Dechter's bucket elimination gives a comparison algorithm for explicit constraints. Its time and space bounds depend on the width induced by the chosen order. Count the work from the raw file to the final answer, including choosing cuts, constructing and combining summaries, and answering queries. A reader can inspect both fragments, reread the input and decide which pattern to try next. [Bucket elimination](https://ics.uci.edu/~dechter/publications/r76A.pdf)

A uniform polynomial time bound for the composed decision on every raw SAT word would give P = NP. A lower bound for an enumerated table or an ordered reader describes that model. To infer P ≠ NP, prove that every ordinary polynomial-time SAT decider would yield an evaluator subject to the same lower bound with polynomial overhead. This includes solvers that never construct the full boundary function. [Raw decision equivalence](../PhysicalPnp/ClauseTwoTerminalRaw.lean) · [Standalone encoder premise](../PhysicalPnp/ClauseTwoTerminalTicket.lean)

### What to carry over from VP versus VNP

OpenAI and Anthropic use geometric communication costs and a computation that counts accepting runs. Adding one accepting run always changes a count. It leaves a positive existence answer unchanged. OpenAI charges for wire length and width while allowing free local computation. If $k$ one-bit inputs lie within unit distance of a central table, they can all reach it for cost at most $k$. An arbitrary Boolean truth table there can occupy $2^k$ entries. The hypersphere comparison carries over the accounting for local storage, computation and transmission. The panel study also identified an open algebraic comparison. Can a finite tensor identity over a field shorten the wires after charging for distribution of the wiring choice? OpenAI's conditional theorem would then give a $2^{n^\sigma}$ lower bound for its universal counting polynomial in that characteristic for some $\sigma>0$. [OpenAI's wire model](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/build/Paper.tex#L132-L191) · [Conditional lower bound](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/build/Paper.tex#L252-L260) · [Anthropic's comparison, §2](https://github.com/anthropics/formal-math/blob/918c8e2778aee18b0283dc5a33ed39ab3cd63a96/vp-vnp/paper.pdf)

## What an exact mean current can miss

Orient each route from entrance to exit. Suppose every clause has at least two literal occurrences. In a first frame, use the first position on every variable and occurrence switch. In a second frame, use the other variable route, use the clause position on the first two occurrence switches of each clause, and turn the remaining occurrence switches off. Both frames use legal local positions. Over the two frames each variable route carries one unit and each clause carries two units. Adding the signed currents gives $-2$ at the source, $+2$ at the sink and zero at every interior junction. Dividing by two gives exactly one unit of mean current. [Signed readout on actual contacts](../PhysicalPnp/ClauseTwoTerminalCurrent.lean) · [General two-frame theorem](../PhysicalPnp/ClauseTwoTerminalAveraging.lean)

Take all four possible two-literal disjunctions on two variables, one for each sign combination. Every assignment falsifies one of the four clauses. The emitted panel has 16 junctions, 11 switches and 364 file bits. Its mean passes every conservation test above. No individual legal switch setting achieves the requested terminal parity. A measurement can therefore have exact first moments everywhere while missing the simultaneous constraints that determine the answer. [Formal counterexample](../PhysicalPnp/ClauseTwoTerminalAveraging.lean) · [Independent file, witness and mean-current checks](../scripts/CheckTwoTerminal.lean)

## How many possibilities does the wiring actually leave?

Give each distinct nonzero flip pattern a binary label indicating whether an odd number of selected switches use it. The measurements give linear equations in those labels. When the typed formula has $n$ variable slots, $u$ variables that actually occur, $q$ occurrences and $a$ nonempty clauses, the panel has $n+1+u+q+a$ labels. Their rank is $n+1+q+a$. Each occurrence adds a private junction. Eliminating it recovers the older stage wiring and contributes one independent equation. Each occupied clause adds one independent stage direction. A variable that occurs has two distinct initial segments, and the two complete routes end at the same junction. This leaves exactly one free binary choice per occurring variable. [Dictionary and distinct edges](../PhysicalPnp/ClauseTwoTerminalRankDictionary.lean) · [Independent directions](../PhysicalPnp/ClauseTwoTerminalRankSpan.lean) · [Formula and raw nullity](../PhysicalPnp/ClauseTwoTerminalRankFormula.lean)

The target asks for an odd crossing of every stage. An empty clause has no crossing, so the binary equations immediately reject it. Otherwise, on the independently parsed panel from an ordinary file with $u$ distinct variable names, the enumeration writes exactly $2^u$ binary proposals. On every unsatisfiable such file the matching decoder actually tests all $2^u$. For a particularly simple family, require each variable to be true and add a second unit clause on the first variable. Giving that last clause the opposite sign makes two units contradict each other. Both sign choices produce the same candidate count. This shows exactly how a decoder can spend exponential work on files that another reader can settle by checking their units. [Raw candidate count](../PhysicalPnp/ClauseTwoTerminalRankDemand.lean) · [Exact failed attempts and paired family](../PhysicalPnp/ClauseTwoTerminalRankTrials.lean) · [Decoded-file checks](../scripts/CheckTwoTerminalRank.lean)

Cutting the four endpoint wires at every switch gives two independently evaluable tests on the same proposed boundary word. On an infinite pair of raw SAT families, the exact number of words passing each test separately depends only on file geometry, while a common word exists on just one member of each pair. [Boundary-word counts and exact common-word criterion](boundary-word-counts.md)
