# Tape and information on a hypersphere

A geometric verifier can put one candidate SAT assignment at each of exponentially many sites. Our primary question is whether a compact record on its boundary lets an ordinary tape compute their combined answer in polynomial time. The models below specify the storage, coordinates and allowed routes for a signal. [Lean models](../PhysicalPnp/HypersphereTape.lean) · [Next transfer test](#next-transfer-test)

## A tape on a round sphere

Take a sphere of radius $R>0$ in $d$ dimensions, with $d\ge 2$. Place $N\ge 3$ tape cells at equal angular intervals on a great circle. A head moves one cell clockwise or anticlockwise per step. For addresses $i,j$, let $h=\min(|i-j|,N-|i-j|)$. Their shortest surface separation is $2\pi Rh/N$. Additional dimensions give signals more possible routes, but the shortest distance between those same two addresses stays the same. At speed at most $v>0$, an antipodal signal takes at least $\pi R/v$ along the surface. If signals can traverse the ball at that speed, the straight route takes $2R/v$. In Lean, `ring_cells` proves the distance for every pair of tape addresses, including wraparound, and `antipodes` checks both ways to travel between opposite points. The intrinsic metric convention is equation (6) in the sphere appendix of Alimisis and colleagues. [Round tape](../PhysicalPnp/HypersphereTape.lean) · [Geometry of the sphere, Appendix A](https://www.unige.ch/math/vandereycken/papers/published_Alimisis_DVA.pdf#page=13)

## What the surface represents

For a finite memory, take the integer grid $\{0,\ldots,L\}^d$ with $L\ge 1$. The boundary of the solid cube has the topology of a sphere of dimension $d-1$. Its lattice sites carry bits and its links change one coordinate by one. This gives us a discrete model with a specified metric. Lean proves that a tape along one edge has shortest travel time $|i-j|$ over **all** surface walks, including ones that leave the tape. [Shell graph and optimal traversal](../PhysicalPnp/HypersphereTape.lean)

| Ambient dimension | Surface sites at $L=8$ | Strict interior sites | Can one bit per surface site retain every independent interior bit? |
| --- | ---: | ---: | --- |
| 2 | 32 | 49 | No |
| 3 | 386 | 343 | Yes |
| 4 | 4,160 | 2,401 | Yes |

In general there are $I=(L-1)^d$ interior sites and $S=(L+1)^d-I$ surface sites. With $b$ bits per surface site, recovery of any later requested interior bit from the surface alone is possible exactly when $I\le bS$. At one bit per site this is exactly $2(L-1)^d\le (L+1)^d$. For $L>1$, the least positive integer dimension meeting this storage threshold is $\lceil\log 2 / \log((L+1)/(L-1))\rceil$. This derivation follows from taking logarithms of the checked inequality. The experiment allows arbitrary encoding and decoding time and reserves the surface for the record. At fixed $d$, the binomial expansion gives $I/S\sim L/(2d)$ as $L$ grows. The reversal in the table holds at fixed side length. A separate physical postulate limiting total stored bits to $B$ requires $I\le B$ for this task even when $bS$ is larger. [Exact capacity theorem and finite examples](../PhysicalPnp/HypersphereTape.lean)

There is also a world whose entire volume can always be read from one face. Give each column a freely chosen bit and copy it along the column. A reader recovers the bit at any bulk coordinate by reading the face at its transverse coordinates. There are exactly $(L+1)^{d-1}$ independent bits across all the columns. Lean proves recovery and counts the distinct admissible volume configurations. A query for an address and the physical trip to that address have different costs. For a physically motivated alternative, Pastawski and colleagues encode logical bulk degrees of freedom in boundary quantum states and study which boundary regions reconstruct a bulk operator. Bousso's covariant entropy conjecture bounds entropy on a null light-sheet. The choice of a classical code and its decoder is an additional postulate. [Classical reconstruction](../PhysicalPnp/HypersphereTape.lean) · [Holographic quantum codes](https://arxiv.org/abs/1503.06237) · [Covariant entropy conjecture](https://arxiv.org/abs/hep-th/9905177)

## Which computational class does the device realize?

Put one processor at each of the $2^k$ corners of a unit subcube on one face in ambient dimension $k+1$. Give every processor the same SAT input and its own $k$-bit address as a candidate certificate. For the project's raw encoding one can take $k$ equal to the input bit length. Each processor checks its candidate. Then pair neighboring addresses along one coordinate at a time and keep the OR of each pair. The flags reach one corner after $k$ parallel rounds with exactly $2^k-1$ scheduled OR operations. The physical assumptions include simultaneous processors, initialized work tapes and a copy of the input at each processor. The formal evaluator returns the ordinary SAT answer on every raw word, including malformed ones. [Corner count, adjacency, work and SAT verdict](../PhysicalPnp/HypersphereTape.lean)

For general verifiers, $k+1$ address bits and $2^{k+1}$ processors cover certificates of every length up to $k$. The first true bit marks the beginning of the certificate suffix. **The languages decided by this particular deterministic array are exactly ordinary NP.** One direction runs every address and takes the OR. In the other direction a single ordinary verifier need only check the short certificate represented at an accepting corner. Lean's `array_iff_np` proves both directions with one fixed verifier and polynomial bounds on certificate length and local running time. The only communication between verifier copies is the final OR. Polynomial elapsed time counts the verifier ticks and the OR rounds after initialization. A uniform ordinary polynomial-time decider exists for each language recognized by these arrays exactly when P = NP (`sequential_iff`). A physical limit on the number of processors excludes this construction at sufficient input lengths. Even copying a word reaches a size cutoff in a universe with fixed finite memory. The ordinary class question quantifies over arbitrarily large inputs. [Array classification and sequential equivalence](../PhysicalPnp/HypersphereTape.lean) · [Brent on parallel time and processor count](https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf)

## What the hyperbolic results settle

Margenstern and Morita's 3-SAT construction uses a two-dimensional hyperbolic tiling to reach an exponential number of witness sites in polynomial time. Iwamoto and Margenstern establish $P_h=NP_h=\mathrm{PSPACE}_h$ for their automata. A related theorem identifies polynomial time on the hyperbolic plane with **ordinary PSPACE**. A polynomial-time tape algorithm for the verdict of every such computation would therefore give P = PSPACE. For this investigation it suffices to transfer the verdict of the SAT construction on all inputs. [Hyperbolic 3-SAT, §3](https://www.jucs.org/jucs_5_9/a_polynomial_solution_for/Margenstern_M.pdf#page=7) · [Time and space theorems](https://globals.ieice.org/en_transactions/information/10.1587/e87-d_3_700/_p) · [Margenstern on the ordinary PSPACE characterization, §3](https://www.iaeng.org/publication/IMECS2010/IMECS2010_pp376-382.pdf)

A literal layout already has a geometric obstruction. Give each of $2^k$ witness cells a distinct site on a flat, fixed-dimensional unit grid. If every site can reach one reader in $T$ nearest-neighbor steps, each coordinate lies within $T$ units of the reader. The bounding box has at most $(2T+1)^d$ sites, so $2^k\le(2T+1)^d$. At fixed $d$, this requires exponentially many steps in $k$. On families where $k/\log_2(n+1)$ grows without bound in the raw file length $n$, this rules out polynomial latency for that cell-for-cell layout. SAT still supplies a compact public description of all the cell values.

<details>
<summary>Lean check of the packing inequality</summary>

```lean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

example {k d T : ℕ} (place : (Fin k → Bool) → (Fin d → Fin (2 * T + 1)))
    (distinct : Function.Injective place) : 2 ^ k ≤ (2 * T + 1) ^ d := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective place distinct
```

</details>

## Next transfer test

Take the original binary word $x$ of length $n$. On a valid parse, let $F$ be the formula on its $k$ distinct variable names. An ordinary reader can already evaluate the bit $F(a)$ at any specified assignment $a$. What must the boundary store and how much work must it do to return the OR of all those bits? [Packed formula and raw SAT equivalence](../PhysicalPnp/SpectralRawFormula.lean) · [Geometric OR and raw verdict](../PhysicalPnp/HypersphereTape.lean)

### A boundary loop in homotopy type theory

For each raw word, the one-clause construction already gives a boundary with a single maximal row. Its flag is the SAT verdict. A polynomial-time reader for that flag exists exactly when P = NP. This makes the cost of obtaining even one bit the question to carry into the loop experiment. [One-clause construction and transfer](../PhysicalPnp/IncidenceBagGate.lean)

Place a register of $k$ bits at a point on a circle. Each segment carries a reversible update, and their composition $T$ transports a register once around the circle. In homotopy type theory (HoTT), a *section* assigns a state consistently all the way around. For a finite, discrete register this amounts to choosing $z$ with $T(z)=z$. A candidate $z$ is a polynomially verifiable certificate when its length and the time to compute one lap from the public input are polynomial in $n$. Deciding whether any such $z$ exists is the readout problem. The section theorem is formalized in Agda. The Lean check below uses its finite fixed-point formulation and the project’s ordinary tape classes. [Sections of families over the circle](https://unimath.github.io/agda-unimath/synthetic-homotopy-theory.sections-descent-circle.html) · [Atkey on polynomial time and dependent types](https://arxiv.org/abs/2307.09145)

- **Unrestricted SAT control.** On a parsed formula $F$, carry an assignment $a$ and one extra bit $b$. A lap leaves $a$ unchanged and flips $b$ exactly when $F(a)$ is false. Two laps restore every state. A fixed state exists exactly when $F$ is satisfiable. Rejecting malformed words gives the same language as raw SAT, so it lies in NP and lies in P exactly when P = NP. The `decide` in the Lean definition can enumerate register values. Its role here is to specify the bit. [Polynomial-time verifier](../PhysicalPnp/BinarySATMembership.lean) · [Raw SAT transfer](../PhysicalPnp/HistoryWriterReduction.lean)
- **Affine control.** For an explicitly given invertible affine update $T(z)=Az+c$ over binary vectors, a fixed state solves $(I-A)z=c$. Gaussian elimination decides existence in polynomial time. A nonempty solution set is a translate of the kernel of $I-A$, so its size is a power of two. The SAT loop for $F=u\lor v$ has six fixed states, two for each of its three satisfying assignments. A bijective relabeling preserves that count and therefore cannot turn this loop into an affine update. A summary that preserves only existence can merge witnesses. [Lean count of a nonempty affine fiber](../PhysicalPnp/ParityWitnessMultiplicity.lean) · [Existing affine reader on raw formulas](clause-frontier-affine.md#two-growing-controls)

The final experiment varies how many junctions share a bit while keeping the local update fixed. The earlier independent clause pairs supply a simple readout control. [Sharing experiment and stopping rule](#final-boundary-experiment) · [Decision and read count for uncoupled pairs](../PhysicalPnp/IncidenceBagExamplesDecisions.lean)

<details>
<summary>Lean check of the finite loop, the raw language and the six fixed states</summary>

Run the block with `lake env lean --stdin` from the repository root.

```lean
import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.SpectralRawFormula

namespace BoundaryCircle
open PhysicalPnp

def lap {α : Type} (test : α → Bool) (s : α × Bool) : α × Bool :=
  (s.1, if test s.1 then s.2 else !s.2)

theorem reversible {α : Type} (test : α → Bool) : Function.Involutive (lap test) := by
  rintro ⟨a, b⟩
  cases h : test a <;> simp [lap, h]

theorem fixedAt {α : Type} (test : α → Bool) (a : α) (b : Bool) :
    lap test (a, b) = (a, b) ↔ test a = true := by
  cases h : test a <;> cases b <;> simp [lap, h]

theorem hasFixed {α : Type} (test : α → Bool) :
    (∃ s, lap test s = s) ↔ ∃ a, test a = true := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, (fixedAt test a b).mp h⟩
  · rintro ⟨a, h⟩
    exact ⟨(a, false), (fixedAt test a false).mpr h⟩

def sectionBit (x : Word) : Bool :=
  match SpectralRawFormula.parse x with
  | none => false
  | some p => decide (∃ s, lap p.formula.eval s = s)

theorem raw : sectionBit = HistoryCNF.binarySATLanguage := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct, SpectralRawFormula.parse_sat]
  cases h : SpectralRawFormula.parse x <;> simp [sectionBit, h, fixedAt]

theorem verification : InNP sectionBit := raw ▸ BinarySATMembership.inNP
theorem decision : InP sectionBit ↔ PEqualsNP := raw ▸ HistoryWriter.Reduction.raw_sat_iff

example {V : Type} [AddCommGroup V] (A : V →+ V) (c z : V) :
    A z + c = z ↔ (AddMonoidHom.id V - A) z = c := by
  change A z + c = z ↔ z - A z = c
  rw [sub_eq_iff_eq_add, add_comm c (A z)]
  exact eq_comm

example : (Finset.univ.filter (fun s : (Bool × Bool) × Bool =>
    lap (fun a : Bool × Bool => a.1 || a.2) s = s)).card = 6 := by decide

end BoundaryCircle
```

</details>

### Final boundary experiment

Give each junction three distinct positive variables and require exactly one to be true. Keep the proposed assignment fixed during a lap. Each junction flips its own marker if its check fails. The updates commute, two laps restore the register, and a fixed state exists exactly when every junction can pass at once. An ordinary verifier can check a proposed assignment in polynomial time on the explicit wiring. The remaining question is how the wiring affects the cost of deciding existence.

| Uses of each variable | Decision on the same local rule |
| --- | --- |
| Two distinct junctions | Form a graph with junctions as vertices and variables as edges. The selected edges must cover every vertex exactly once. Edmonds’ algorithm decides perfect matching in polynomial time. [Edmonds, *Paths, Trees, and Flowers*](https://doi.org/10.4153/CJM-1965-045-4) |
| Three distinct junctions | This is cubic monotone one-in-three SAT. Moore and Robson prove NP-completeness even when the bipartite graph of variables and junctions is planar. [Moore and Robson, §3.1](https://arxiv.org/abs/math/0003039) |

A four-vertex star tests what parity loses. Each leaf forces its edge to be selected. The center then sees three selected edges, satisfying odd parity and violating exact-one. The four-vertex path also has three edges and admits a perfect matching. For more general two-use wiring, Kazda, Kolmogorov and Rolínek give a polynomial algorithm when the explicitly listed allowed patterns at each junction satisfy the even delta-matroid exchange rule. Include the cost of producing those lists if a proposed model describes them succinctly. [Generalization of the matching algorithm](https://arxiv.org/abs/1602.03124)

**Mixed two- and three-way sharing.** Let $n$ be the original file length and $h$ the number of variables each shared by three junctions. All other variables serve two. On raw CNF, recognize an exact-one block by its positive triple and the three binary clauses forbidding a pair from being true together. Check that the blocks account for the whole formula. Count sharing in distinct junctions after removing duplicate checks.

The baseline tries the $2^h$ assignments to the three-use variables. Reject a branch if two selected variables already meet at one junction. A junction hit once is satisfied and forces its remaining incident edges off. Remove those junctions and edges. The as-yet unsatisfied junctions require a perfect matching in the remaining graph. This gives $2^h p(n)$ work for a fixed polynomial $p$ and already runs in polynomial time for $h=O(\log n)$.

A finite enumeration compared this baseline with exhaustive assignment search on every set of distinct positive triples on four through six named variables in which each variable occurs two or three times. The decisions agreed on all 2,592 systems, including 1,984 satisfiable and 190 unsatisfiable cases with both sharing counts present.

**The circle already has an ordinary reader.** On a straight circle of circumference $m$, summing the reduced junction equations gives three times the number of selected data bits equal to $m$. When $3\mid m$, selecting every third bit supplies a witness. At $m=3r+3$, permuting three copy addresses at the seam produces an unsatisfiable file of the same length. Each file has $m$ three-use data bits, all other bits have two uses, and the wiring is connected. A fixed reader evaluates a periodic assignment directly on the numbered files and returns the correct answer on both in $n+1$ tape transitions. Use it as the baseline on these files. A claim that a dual reader discovers the same structure under relabeling needs an explicit input representation and a timed recognition procedure. [Conservation and raw SAT equivalence](../PhysicalPnp/SharingCircle.lean) · [Matched seam](../PhysicalPnp/SharingCircleSeam.lean) · [Degrees and connectivity](../PhysicalPnp/SharingCircleShape.lean) · [Equal file lengths](../PhysicalPnp/SharingCircleSize.lean) · [Native reader](../PhysicalPnp/SharingCircleNative.lean)

**The nonperiodic comparison is complete.** The twelve-site ring has more than logarithmically many three-use variables and a bounded-width solver. Growing the interface and disrupting the residue patterns produced the six-lane family. Its nine-phase files have a one-pass canonical reader and a polynomial indexed-work checker after injective renaming in public station order. These serve as comparisons for the ring compiled from every raw SAT file. [Twelve-site width comparison](crossed-boundary-counts.md#what-the-ordinary-solvers-see) · [Nonperiodic comparison and renaming](nonperiodic-wire-phases.md) · [Single-rail compiler](../PhysicalPnp/SingleRailSAT.lean)

The finite spin duality below identifies the signed sum, and a triangular puzzle remains an alternative when the wiring supplies its three boundary strings. Either representation can be tested against the integer threshold on the full compiler image. The research index sets the order of work across physical and mathematical approaches. [Current priorities](INDEX.md#current-intermediate-objective) · [Finite spin duality](#physical-duality-at-the-junctions) · [Triangular puzzles](#a-polynomial-decision-from-three-boundary-strings) · [Robust zeros](#robust-zeros-under-physical-uncertainty)

<details>
<summary>Lean check of reversible markers, perfect matching and the star counterexample</summary>

Run this block with `lake env lean --stdin` from the repository root. It checks the matching equivalence and the two small graphs. Edmonds supplies the algorithmic bound used above.

```lean
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace BoundarySharing

def mark {V : Type} (ok bits : V → Bool) : V → Bool :=
  fun v => if ok v then bits v else !(bits v)

theorem reversible {V : Type} (ok : V → Bool) : Function.Involutive (mark ok) := by
  intro bits
  funext v
  cases h : ok v <;> simp [mark, h]

theorem fixed {V : Type} (ok bits : V → Bool) : mark ok bits = bits ↔ ∀ v, ok v = true := by
  constructor
  · intro same v
    have eq := congrFun same v
    cases h : ok v
    · cases b : bits v <;> simp [mark, h, b] at eq
    · rfl
  · intro allOk
    funext v
    simp [mark, allOk v]

open Classical in
theorem matching {V : Type} {G : SimpleGraph V} (M : G.Subgraph) (bits : V → Bool) :
    mark (fun v => decide (∃! w, M.Adj v w)) bits = bits ↔ M.IsPerfectMatching := by
  rw [fixed, SimpleGraph.Subgraph.isPerfectMatching_iff]
  simp

def hasMatching (incident : List (List (Fin 3))) : Bool :=
  decide (∃ use : Fin 3 → Bool, incident.all (fun edges => (edges.filter use).length == 1) = true)

def star : List (List (Fin 3)) := [[0, 1, 2], [0], [1], [2]]
def path : List (List (Fin 3)) := [[0], [0, 1], [1, 2], [2]]

example : hasMatching path = true ∧ hasMatching star = false ∧
    star.all (fun edges => edges.length % 2 == 1) = true := by decide

end BoundarySharing
```

</details>

### Physical duality at the junctions

Kapustin and Witten relate electric–magnetic duality in a twisted four-dimensional gauge theory to geometric Langlands. Gaiotto and Witten study how the boundary conditions themselves transform. Freed and Teleman give a finite analogue closer to the lattice here. A two-dimensional Ising model is a boundary theory for a three-dimensional finite gauge theory, and its order and disorder operators are endpoints of bulk line defects. Use this correspondence to ask where the detector and its reference information go. The exact-one network below has its own finite transform and proof obligations. [Kapustin and Witten](https://arxiv.org/abs/hep-th/0604151) · [Gaiotto and Witten](https://arxiv.org/abs/0807.3720) · [Freed and Teleman](https://arxiv.org/abs/1806.00008)

For an open spin chain, the disagreements on its bonds and one endpoint spin recover every spin. Both uniform ground states have the same bond data. In the quantum model, the preparations for zero and one have identical eigenvalues and yield opposite results at a fixed detector. A proposed dual reader should specify the endpoint, query or operator it uses and the cost of constructing and reading it. The late-clause SAT files already have a polynomial tape reader. Discarding their prefix costs exactly $k$ qubits for certain readout, with the area consequence conditional on the lattice calibration. The two-bit test averages $17/20$ with a qubit and at most $3/4$ with a classical bit. The repeated tautologies give a separate check on the permitted moves. The barrier between the same two logical solutions is $m+1$ with a shared switch and at most three along the chain. Keep these as controls for access, measurement and allowed moves. [Spin reconstruction](../PhysicalPnp/IsingSyndrome.lean) · [Late SAT readout](sat-color-records.md#when-a-late-question-changes-the-sat-verdict) · [Nayak's random-access bound](https://arxiv.org/abs/quant-ph/9904093) · [Spin barriers](sat-color-records.md#moving-between-zero-energy-configurations)

**First calculation.** Draw one edge for each variable occurrence. At one end put the junction's exact-one rule. At the other end put a factor requiring all copies of that variable to agree. The sum of the products of these zero-or-one factors counts the satisfying assignments. Apply the unnormalized binary Fourier transform on both ends of each edge. Agreement becomes weight two on even parity and zero on odd parity. Exact-one has weights $3,1,-1,-3$ when zero, one, two or three dual bits are set. On a closed network with $e$ occurrence edges, summing the transformed products gives $2^e$ times the original count. The Lean check below proves the one-edge identity. The next proof is to lift it to the network parsed from the raw word and identify its nonzero sum with the original SAT verdict. With external pins, also translate the pins that specify the observation. [Al-Bashabsheh and Mao on factor-graph transformations](https://arxiv.org/abs/1004.3833) · [Forney and Vontobel on partition functions](https://arxiv.org/abs/1102.0316)

Require exactly one true bit in each of $abc,abd,acd,bcd$. Adding the four equations gives $3(a+b+c+d)=4$, impossible for bits. The all-zero dual labeling still has positive weight. Across all labelings the positive terms total $10{,}368$ and the negative terms total $-10{,}368$. A dual reader that checks only for an allowed labeling therefore accepts this no instance. The open question is whether the wiring lets an ordinary tape decide when the **signed sum vanishes** without enumerating it. Charge for finding the structure and for the bit lengths of intermediate integers. If using planar matchings, verify the graph and local factors meet the matching algorithm's hypotheses. The existing field-free verifier compiler already has a $K_5$ minor. [Matching hypotheses](matching-readout.md) · [Verifier minor](ising-minor.md)

<details>
<summary>Lean checks of the Fourier weights, the cancellation and the fixed detector</summary>

The four triples use the project's exact-one predicate and Walsh character. Run this block with `lake env lean --stdin` from the repository root.

```lean
import PhysicalPnp.ClauseWalshCharacters
import PhysicalPnp.SharingCircle
import PhysicalPnp.IncidenceBagColorMenuQuantumBasis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace BoundaryDuality
open PhysicalPnp
abbrev Bits3 := Fin 3 → Bool
def junction : SharingCircle.Triple (Fin 3) := ⟨0, 1, 2⟩
def exactOne (x : Bits3) : ℤ := if junction.rows.eval x then 1 else 0
def copies (x : Bits3) : ℤ := if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

def transform (f : Bits3 → ℤ) (s : Finset (Fin 3)) : ℤ :=
  ∑ x : Bits3, f x * ClauseWalsh.character s x

theorem junction_weights : ∀ s, transform exactOne s = 3 - 2 * (s.card : ℤ) := by decide
theorem copy_weights : ∀ s, transform copies s = (if Even s.card then 2 else 0) := by decide

theorem contract_edge (a b c d : ℤ) :
    (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by ring

theorem four_triples_unsat (x : Fin 4 → ℕ) (h₁ : x 0 + x 1 + x 2 = 1) (h₂ : x 0 + x 1 + x 3 = 1)
    (h₃ : x 0 + x 2 + x 3 = 1) (h₄ : x 1 + x 2 + x 3 = 1) : False := by omega

example : (1 / 3 : ℚ) + 1 / 3 + 1 / 3 = 1 := by norm_num

-- Each copy has even parity. Its first two edge labels fix its third.
-- The junctions in order use 012, 013, 023, 123. Each of the four copies contributes 2.
def fourTripleTerm (edges : Fin 4 → Bool × Bool) : ℤ :=
  let first := fun i => (edges i).1
  let second := fun i => (edges i).2
  let third := fun i => (first i).xor (second i)
  let weight := fun (x y z : Bool) => (3 : ℤ) - 2 * (x.toNat + y.toNat + z.toNat : ℕ)
  16 * weight (first 0) (first 1) (first 2) * weight (second 0) (second 1) (first 3) *
    weight (third 0) (second 2) (second 3) * weight (third 1) (third 2) (third 3)

theorem all_zero_contributes : fourTripleTerm (fun _ => (false, false)) = 1296 := by decide

set_option maxRecDepth 4096 in
theorem signed_totals : (∑ edges, max 0 (fourTripleTerm edges)) = 10368 ∧
    (∑ edges, min 0 (fourTripleTerm edges)) = -10368 := by decide

open PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum in
theorem same_spectrum_opposite_readout :
    (label (0 : Fin 2)).op.charpoly = (label (1 : Fin 2)).op.charpoly ∧
    born (label (0 : Fin 2)) (projector 0) = 1 ∧
    born (label (1 : Fin 2)) (projector 0) = 0 := by
  refine ⟨?_, by simp [observed], by simp [observed]⟩
  simp [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    label, projector, mul_comm]

end BoundaryDuality
```

</details>

### A polynomial decision from three boundary strings

Geometric Satake relates convolution on the affine Grassmannian to tensor product for the Langlands dual group. For $GL_r$, a Littlewood–Richardson coefficient counts how often a specified irreducible component occurs. Knutson, Tao and Woodward realize these coefficients as counts of triangular puzzle fillings with three prescribed binary sides. A proposed filling can be checked tile by tile. Bürgisser and Ikenmeyer give a polynomial algorithm for deciding positivity from the partition triple. In the equivalent hive model, if a rational hive exists for an integral partition boundary, saturation guarantees an integral hive with that same boundary. For a SAT reduction, a proof must connect that feasibility to a Boolean solution of the source file. On our four-triple counterexample, setting every bit to $1/3$ satisfies the real equations. [Mirković and Vilonen](https://arxiv.org/abs/math/0401222) · [Puzzle theorem](https://arxiv.org/abs/math/0107011) · [Knutson and Tao on saturation](https://arxiv.org/abs/math/9807160) · [Bürgisser and Ikenmeyer's decision algorithm](https://arxiv.org/abs/1204.2484)

**What a transfer must compute.** Starting with the raw wiring, produce three partitions $(\lambda,\mu,\nu)$ and prove in Lean that a consistent assignment exists exactly when $c_{\lambda,\mu}^{\nu}>0$. For a puzzle encoding, give the three boundary strings and their orientations. Bound the rank, the binary lengths of the parts, and the time to produce the input actually consumed by the target algorithm. An explicitly written puzzle side can be much longer than a binary-encoded part. The HoTT section model supplies the source existence statement. The computational work lies in constructing the target from the file and deciding it on both outcomes. Horn's formulation offers a physical version of the target through the possible spectra of two Hermitian matrices and their sum. A map using those spectra must still account for the fixed detector in the quantum example above. [HoTT section model](#a-boundary-loop-in-homotopy-type-theory) · [Christandl on Horn's problem](https://arxiv.org/abs/0804.1712)

There is a known hard comparison. When the junctions form three parts and each variable touches one junction in each, selecting variables that cover every junction once is three-dimensional matching. Ikenmeyer, Mulmuley and Walter map general three-dimensional matching in polynomial time to positivity of a **Kronecker** coefficient. Their paper also gives triples whose coefficient vanishes at the original scale and becomes positive after stretching. A polynomial map from all their matching outputs to Littlewood–Richardson positivity, preserving both answers at the original scale, would prove P = NP. A map on the selected mixed family establishes tractability on that family. [Ikenmeyer, Mulmuley and Walter, Theorem 5.3](https://arxiv.org/html/1507.02955#S5)

### An elliptic curve for the signed boundary sum

**Research goal.** For the next family, allow copy wires to cross blocks. From the raw mixed exact-one file $F$ of bit length $L$, construct a prime $p>3$ and $A,B\in\mathbb F_p$ with $4A^3+27B^2\ne0$. For $E:y^2=x^3+Ax+B$, prove in Lean that its Frobenius trace $a_p(E)=p+1-\#E(\mathbb F_p)$ vanishes exactly when the signed boundary sum vanishes, equivalently when $F$ has no satisfying assignment. Schoof computes the trace deterministically in polynomial time in $\log p$. Charge for recognizing the family, producing the prime and coefficients, and performing the readout on an ordinary tape. All costs must be polynomial in $L$. The curve must come from the public wiring without being supplied the SAT verdict or the solution count. [Schoof's point-counting algorithm](https://pages.cs.wisc.edu/~cs812-1/Schoof85.pdf) · [Boundary sum](#physical-duality-at-the-junctions) · [Crossed-wiring specification and twelve-station test](wiring-curve-trace.md#which-crossed-wirings-give-a-curve)

**A coefficient on each side.** Write $J(v)$ for the junctions that use variable $v$. The number $N(F)$ of satisfying assignments is

$$
N(F)=\left[\prod_j y_j\right]\prod_v\left(1+\prod_{j\in J(v)} y_j\right).
$$

Choosing a variable's monomial sets that variable true. The exponent of $y_j$ then counts how many true variables reach junction $j$. On the curve side the coefficient of $t^{p-1}$ in $(t^3+At+B)^{(p-1)/2}$ equals $a_p(E)$ modulo $p$. Hasse's bound $|a_p(E)|\le2\sqrt p<p$ makes its vanishing an exact test. Try to derive $p,A,B$ by eliminating groups of junctions while preserving this one zero test. Record the largest intermediate expression and the work to produce it. Expanding the source product or the powered cubic term by term can consume exponential time in the input length. [Harvey and Sutherland, Hasse–Witt coefficient formula and (1.1)](https://arxiv.org/pdf/1402.3246) · [Sutherland on testing supersingularity](https://math.mit.edu/~drew/AMS2012.pdf)

**Two tests that can reject a construction early.** There are two six-junction wirings below with the same seven variable degrees $(3,3,3,3,2,2,2)$. Both raw files are 409 bits. One has five solutions and the other has zero. Reducing the count modulo five loses the verdict even within this mixed family. A second obstruction applies at any fixed prime $p>3$. Supersingularity depends only on the curve's $j$-invariant and is equivalent here to trace zero. Mapping opposite verdicts to the same $p$ and $j$ therefore fails. In particular, a quadratic twist can change the sign of the trace while preserving its vanishing. The Lean checks below include both source counts, the character-sum identity for twists, and two nonsingular curves at $p=5$ with traces zero and two. Producing opposite example traces is straightforward. The research goal is to derive the right trace from growing inputs. [Sutherland on the $j$-invariant](https://math.mit.edu/~drew/AMS2012.pdf#page=3)

There is a physical precedent for looking at the wiring. Doran, Harder, Pichon-Pharabod and Vanhove extract an explicit family of elliptic curves from the double-box Feynman graph. A 2026 classification of two-loop integrals also finds higher-genus curves and K3 surfaces. These results suggest checking which algebraic curve a proposed elimination actually produces. For the SAT experiment, the specialization to a prime field must also preserve both verdicts. [Double-box construction](https://arxiv.org/abs/2302.14840) · [Bargiela and coauthors, 2026](https://arxiv.org/abs/2512.13794)

<details>
<summary>Lean checks of the coefficient formula, matched wirings, twists and sample curves</summary>

Use an incidence vector with a one at each junction that uses a variable. In `cover_coefficient`, setting the target to one at every junction counts exact covers. `counts` uses the SAT clauses of the project’s exact-one junction. `word_iff` transfers their verdict to the serialized binary input and `file_lengths` checks the number of bits. For an odd prime the negative quadratic-character sum `traceSum` gives the trace of the smooth projective cubic, including its point at infinity. `trace5` independently enumerates the affine points and adds that last point. Run the block with `lake env lean --stdin`.

```lean
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import PhysicalPnp.SharingCircle
import PhysicalPnp.SerializedCNFSize
import Mathlib.Algebra.MvPolynomial.Basic

namespace EllipticBoundary
open scoped BigOperators
open PhysicalPnp.SharingCircle

open MvPolynomial in
theorem cover_coefficient {V J : Type*} [DecidableEq J]
    (vars : Finset V) (incidence : V → J →₀ ℕ) (target : J →₀ ℕ) :
    coeff target (∏ v ∈ vars, (1 + monomial (incidence v) (1 : ℕ))) =
      (vars.powerset.filter fun s => (∑ v ∈ s, incidence v) = target).card := by
  classical
  have product (s : Finset V) :
      (∏ v ∈ s, monomial (incidence v) (1 : ℕ)) = monomial (∑ v ∈ s, incidence v) 1 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      rfl
    | insert v s hv ih => simp [hv, ih, monomial_mul]
  rw [Finset.prod_one_add, coeff_sum]
  simp_rw [product, coeff_monomial]
  simp

abbrev Wiring := List (Triple (Fin 7))

def fiveSolutions : Wiring :=
  [⟨0, 2, 4⟩, ⟨0, 2, 5⟩, ⟨0, 2, 6⟩, ⟨1, 3, 4⟩, ⟨1, 3, 5⟩, ⟨1, 3, 6⟩]
def noSolutions : Wiring :=
  [⟨0, 1, 2⟩, ⟨0, 2, 6⟩, ⟨0, 3, 4⟩, ⟨1, 2, 3⟩, ⟨1, 3, 5⟩, ⟨4, 5, 6⟩]

def formula (w : Wiring) : Std.Sat.CNF (Fin 7) := w.flatMap Triple.rows

def word (w : Wiring) := PhysicalPnp.HistoryCNF.serialize (formula w)

def models (w : Wiring) : ℕ :=
  (Finset.univ.filter fun x : Fin 7 → Bool => (formula w).eval x).card

def degrees (w : Wiring) : List ℕ :=
  (List.finRange 7).map fun v => (w.flatMap Triple.sites).count v

theorem matched_degrees : degrees fiveSolutions = [3, 3, 3, 3, 2, 2, 2] ∧
    degrees noSolutions = degrees fiveSolutions := by decide

set_option maxRecDepth 8192 in
theorem counts : models fiveSolutions = 5 ∧ models noSolutions = 0 := by decide

theorem word_iff (w : Wiring) : PhysicalPnp.HistoryCNF.BinarySAT (word w) ↔ 0 < models w := by
  rw [word, PhysicalPnp.HistoryCNF.serialize_sat_iff, models, Finset.card_pos]
  simp [Finset.Nonempty]

theorem raw_verdicts : PhysicalPnp.HistoryCNF.BinarySAT (word fiveSolutions) ∧
    ¬PhysicalPnp.HistoryCNF.BinarySAT (word noSolutions) := by
  simp [word_iff, counts.1, counts.2]

set_option maxRecDepth 8192 in
theorem file_lengths : (word fiveSolutions).length = 409 ∧ (word noSolutions).length = 409 := by
  have digits (i : Fin 7) : PhysicalPnp.SerializedCNFSize.digits i.val =
      (if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val < 4 then 2 else 3) := by
    fin_cases i <;> norm_num [PhysicalPnp.SerializedCNFSize.digits, Nat.log2]
  simp only [word, PhysicalPnp.SerializedCNFSize.exact_size, PhysicalPnp.SerializedCNFSize.length,
    PhysicalPnp.SerializedCNFSize.body, digits]
  decide

def traceSum {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K → K) : ℤ :=
  -(∑ x : K, quadraticChar K (f x))

theorem twist_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : K → K) {d : K} (hd : d ≠ 0) :
    traceSum (fun x => d * f x) = 0 ↔ traceSum f = 0 := by
  have hu : quadraticChar K d ≠ 0 := fun h => hd (quadraticChar_eq_zero_iff.mp h)
  simp only [traceSum, map_mul, ← Finset.mul_sum, neg_eq_zero, mul_eq_zero, hu, false_or]

def trace5 (a b : ZMod 5) : ℤ :=
  6 - (1 + ((Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card : ℤ))

def nonsingular5 (a b : ZMod 5) : Prop := 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

theorem sample_curves : nonsingular5 0 1 ∧ nonsingular5 1 0 ∧
    trace5 0 1 = 0 ∧ trace5 1 0 = 2 := by
  unfold nonsingular5
  decide

end EllipticBoundary
```

</details>

### Other models of global consistency

**A full hypersphere with discrete states.** On $S^d$ for $d\ge2$, suppose reversible transport is consistent around every face and the register at one point is a known nonempty set. Simple connectivity makes transport independent of the path, so each starting value extends to a section. This settles existence when transport supplies all the constraints. Pinning values at additional sites, adding local feasibility rules, or giving the fiber its own topology changes the problem. [Hou and Harper on covering spaces in HoTT](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TYPES.2016.11) · [Connectivity of spheres, HoTT Book §8.2](https://homotopytypetheory.org/book/)

**Quantum contextuality and consistency tests.** Abramsky and Brandenburger characterize strong contextuality by the absence of a global assignment compatible with locally allowed outcomes. Ó Conghaile’s polynomial-time cohomological consistency test decides, among other cases, bounded-arity linear systems over a fixed finite ring. Conneryd, Ghannane and Pang show that worst-case three-coloring instances require levels growing linearly with graph size in this hierarchy. Use it as a comparison where a completeness proof covers the chosen family. The project’s encoding of raw SAT into three-colorability makes the scope of this bound relevant here. [Contextuality and global sections](https://arxiv.org/abs/1102.0264) · [Cohomological constraint satisfaction](https://doi.org/10.4230/LIPIcs.MFCS.2022.75) · [SODA 2026 lower bound](https://arxiv.org/abs/2511.17272) · [Three-color boundary model](incidence-bag-records.md#overlapping-compact-regions)

### Robust zeros under physical uncertainty

This is the next physical model if the sharing experiment falls short. Franek and Krčál start with a finite mesh $K$, a piecewise-linear field $f:K\to\mathbb{R}^m$ with rational vertex values, and a rational tolerance $\alpha>0$. Using the uniform max norm, they decide whether **every** continuous field $g$ with $\|g-f\|_\infty\le\alpha$ has a zero. For fixed $m$ and $\dim K\le 2m-3$, the decision is polynomial in the explicit input size. In particular, a three-component field on a three-dimensional mesh is in range. The algorithm reduces robustness to extending a map into a sphere. This is a published example where a physical uncertainty condition admits an ordinary polynomial decision. [Franek and Krčál, Theorem 1.2](https://arxiv.org/abs/1402.0858) · [Čadek, Krčál and Vokřínek on lifting and extension](https://arxiv.org/abs/1307.6444)

There is already a raw-input control. With $d$ distinct variable names, the scalar interval construction writes $2\cdot 2^d+1$ vertex samples. Every continuous perturbation of pointwise error strictly below one has a zero exactly on satisfiable files, so a closed tolerance of $1/2$ works. A second control characterizes when a scalar trace placed in a three-component cube field survives coupled perturbations. These give an exact SAT signal and an explicit cost to beat. [Interval file, sample count and robustness](../PhysicalPnp/RobustWitnessMeshRaw.lean) · [Coupled cube field](../PhysicalPnp/RobustRibbon.lean)

Every public word now has a polynomial-size folded circuit on the three-dimensional cube that preserves the verdict at closed error one. For this particular field exact meshes already require at least $2^k$ affine cells on $k$-variable tautologies. A related pulse has a global power mean with a constant SAT gap, and the time to read that mean from the circuit remains open. Two objectives remain. One is to decide the robust verdict symbolically from the public gates. The other is to construct a different rational mesh and field with the same verdict, polynomially many simplices and polynomial total bit length. For the latter, include the construction time, prove every allowed perturbation has a zero on yes, exhibit one zero-free allowed perturbation on no, and charge the published algorithm on the resulting mesh. [Folded construction and exact mesh lower bound](robust-zero-geometry.md#what-the-device-costs) · [Global power mean](../PhysicalPnp/FoldedPulsePowerMean.lean)

### Incidence-width benchmark

1. **Reuse exact variable elimination.** In a chosen variable order let $R_0=F$ and $R_{i+1}(u)=R_i(0,u)\lor R_i(1,u)$. The remaining assignment $u$ passes exactly when it extends to a model of $F$. The existing reader supplies this update and checks the final bit on raw words. [Exact update and executable reader](../PhysicalPnp/ClauseFrontierSearch.lean) · [Checked sparse elimination](../PhysicalPnp/ClauseSparseEliminateRaw.lean)
2. **Compare with a supplied decomposition.** Each bag records boundary variable values and which open clauses the processed region has satisfied. Lean proves the meaning of each row and bounds the work of evaluating the supplied table. For a supplied tree decomposition of the variable–clause graph of width $w$ (largest bag size minus one), Slivovsky and Szeider count all solutions in $O^*(2^w)$ time, suppressing polynomial factors. Thus $w=O(\log n)$ on a polynomial-size supplied decomposition already gives polynomial-time decision. To test a gain beyond that width guarantee, choose inputs whose minimum incidence width grows faster than $\log n$. [Lean row semantics](../PhysicalPnp/IncidenceBag.lean) · [Table work bound](../PhysicalPnp/IncidenceBagWork.lean) · [Published counting algorithm](https://ac.tuwien.ac.at/files/tr/ac-tr-20-006.pdf)
3. **Measure construction and readout.** Record the largest intermediate description in encoded bits and the total work from $x$ to the last bit. Charge parsing, validating the supplied decomposition, constructing and combining records, addressing and final readout. For a claim about ordinary P, include finding the order or decomposition from $x$ and prove a uniform ordinary tape clock in $n$. Then test growing widths on matched yes and no families. Compare different orders and the existing affine reader on the same words, with the formula available for rereading. [Frontier size bounds and same-input comparisons](clause-frontiers.md) · [Affine controls](clause-frontier-affine.md#two-growing-controls)

Use these measurements to assess the final sharing experiment. Exponential growth for one encoding or order limits that method. Transferring a lower bound to P ≠ NP would require it to cover every ordinary polynomial-time SAT decider, including readers that compute the answer directly. [Decision after the final experiment](#final-boundary-experiment) · [Native transfer theorem](../PhysicalPnp/HypersphereTape.lean) · [Cost of comparing partial answers](clause-frontier-semantic.md)

## Geometric comparisons

Use fixed-dimensional shell simulations to calibrate input loading, movement and readout. A copied bit and a parity of distant bits test how different observables can take different times with the same boundary capacity. A finite hyperbolic disk and a cubical shell with equal hardware, per-link throughput and a single input source can test whether a proposed SAT update saves time after communication is charged. Higher-dimensional and hypothetical geometries remain available for such tests. [Edge simulation and ordinary classes](../PhysicalPnp/ShellEdgeClasses.lean) · [Area-limited simulation](area-simulation.md) · [Multidimensional tape simulation](https://logic.pdmi.ras.ru/~grigorev/pub/turing.pdf)

Two further physical approaches remain candidates after the robust-zero model. For disordered constraints, compare random SAT with XOR systems that admit Gaussian elimination even when local dynamics struggle. For quantum spin chains, test whether a uniform SAT encoding satisfies the assumptions of a classical polynomial-time algorithm for a one-dimensional gapped system, including bounded local dimension, a constant spectral gap and enough readout separation to distinguish yes from no. The VP versus VNP work remains a reference for charging communication and local computation. The shell proofs use Boolean existence directly. [Restricted random SAT algorithms](https://arxiv.org/abs/2106.02129) · [Local algorithms for random XOR](https://doi.org/10.4230/LIPIcs.ICALP.2024.123) · [Gapped-chain simulation](https://arxiv.org/abs/1406.6355) · [Arithmetic comparisons and their hypotheses](two-terminal-switches.md#what-to-carry-over-from-vp-versus-vnp)
