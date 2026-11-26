# Reading a SAT verdict from an elliptic curve

Can the original wiring of an exact-one formula determine a small elliptic curve whose point count decides whether there is a solution? Once a prime and nonsingular curve have been constructed, Schoof’s algorithm computes the trace in time polynomial in the prime’s bit length. The construction below takes that first step on a growing family of connected files. It also exposes two ways a proposed extension to arbitrary files can lose the verdict. [Schoof’s original algorithm](https://pages.cs.wisc.edu/~cs812-1/Schoof85.pdf)

## A coefficient that comes from the file

Form a circle of $3k$ data sites in $k\ge1$ consecutive blocks. Each block independently permutes three outgoing copy wires. All six permutations are available, so there are $6^k$ different serialized files. The junctions require exactly one occupied site. A satisfying setting on the data sites must repeat one of three length-three patterns. To see why, record the two incoming bits and the two outgoing bits of a block. Checking the three junctions shows that each viable input pair returns unchanged. A block can rule out some patterns. Intersecting the sets of patterns admitted along the circle returns all the surviving ones. [Local transfer calculation](../PhysicalPnp/WiringCurveBlocks.lean) · [Distinct files, exact contraction and SAT equivalence](../PhysicalPnp/WiringCurveContraction.lean)

If $s$ patterns survive, the full formula has $M=4^k s$ models. Each false data site has two choices for its auxiliary pair, and each true site has one. A surviving pattern has two false sites per block. Over $\mathbb F_5$, $4^k$ is a unit and $0\le s\le3$, so $c=M\bmod5$ vanishes exactly on the negative files in this family. A finite-state reader computes $c$ by checking the three candidate valuations against the original numbered clauses. A fresh-tape writer emits three bits for $c^2$. No curve coefficient is supplied as input. [Multiplicity proof](../PhysicalPnp/WiringCurveFactors.lean) · [Raw scan](../PhysicalPnp/WiringCurveScan.lean) · [Ordinary tape writer](../PhysicalPnp/WiringCurveWriter.lean)

Take $E_c:y^2=x^3+c^2x+1$ over $\mathbb F_5$. All five curves are nonsingular. For $c=0,1,2,3,4$, their projective point counts are $6,9,8,8,9$. Thus a count other than six answers yes. At this prime every count fits in a five-entry table. The ordinary reader can also answer yes as soon as its final set of viable patterns is nonempty. Both readouts take the same $L+1$ native transitions on the specified files. A one-pattern reader previously used on the circle rejects a satisfiable transposition. Checking all three repairs that failure. [Actual projective points](../PhysicalPnp/WiringCurveFive.lean) · [Transposition test](../PhysicalPnp/WiringCurveSeam.lean) · [Native decisions](../PhysicalPnp/WiringCurveContraction.lean)

## Which crossed wirings give a curve?

Keep the data sites on one circle, with successor $\rho(i)=i+1\bmod n$, and let a permutation $\sigma$ route the third wire of a junction into another block. After eliminating the private copy bits, each row requires $x_i+x_{\rho(i)}+x_{\sigma(i)}=1$ for Boolean $x$. Each surviving data assignment has exactly $2^{n-n/3}$ extensions. Thus two questions arise when the three periodic patterns cease to exhaust the possibilities. Can the wiring reveal other satisfying assignments? Can an arithmetic quantity still detect their existence when their total is a multiple of the field characteristic? [Reduced equations](../PhysicalPnp/SharingCircle.lean) · [Extension multiplicity](../PhysicalPnp/WiringCurveFactors.lean)

**Start with this matched pair.** Each row below lists the twelve values of $\sigma$, with sites numbered from zero. All reduced triples have distinct sites. The files have the same bit length. On the yes file, setting exactly sites $0,3,6,10$ true gives one of five allowed data assignments. Each has 256 extensions. Applied outside its recognized family, the old scanner misses all five. Even a reader that computed the true solution count modulo five would get zero on both files.

| Copy destinations in source order | Data assignments | Full SAT assignments | Old scanner's curve trace |
| --- | ---: | ---: | ---: |
| 4, 10, 1, 5, 3, 2, 8, 6, 0, 11, 9, 7 | 5 | 1,280 | 0 |
| 5, 4, 1, 10, 3, 2, 8, 6, 0, 11, 9, 7 | 0 | 0 | 0 |

**What ordinary elimination explains.** A finite enumeration fixed $\rho$ and varied $\sigma$ over all permutations. Conservation forces exactly $n/3$ true sites, with no two adjacent. For each such subset, checking the displayed rows gives the ground truth. For every satisfiable file missed by the three phases, row reduction of those same equations modulo five gives the number $d$ of free coordinates. Trying the two Boolean values at each free coordinate gives a $2^d$-candidate comparison. For Boolean inputs a row sum is in $\{0,1,2,3\}$, so equality to one over $\mathbb F_5$ is exact.

| Stations | Permutations | Satisfiable | Satisfiable files missed by the scan | Free coordinates among those misses |
| ---: | ---: | ---: | ---: | --- |
| 6 | 720 | 320 | 192 | All 192 have one |
| 9 | 362,880 | 102,624 | 90,096 | 70,326 have one and 19,770 have two |

For the twelve-station pair, the same elimination leaves three free coordinates on the positive file and two on the negative file. At most eight Boolean trials suffice on either. The pair tests correctness before scaling. In a separate connected family, each unobserved block contributes a factor of five to every integer-valued local sum. Recording one more base-five digit per such block costs only linearly many bits. The computational question there is how to derive those digits, or a decisive normalization, from the clauses. [Exact divisibility and an attaining measurement](../PhysicalPnp/WiringResiduePrecision.lean)

**The nonperiodic comparison is complete.** The twelve-site construction distinguished the 1,280-model and zero-model controls, and a bounded-width solver explains that family. The later six-lane nonperiodic grid also has an ordinary modular decision. A further curve experiment would be useful if a polynomial-time construction from the original input preserved the Boolean verdict on every ring compiled from SAT. Its cost would include both constructing the curve and reading its trace. [Twelve-site width comparison](crossed-boundary-counts.md) · [Six-lane results](nonperiodic-wire-phases.md) · [Current research priorities](INDEX.md#current-intermediate-objective)

**What the ternary reader settles.** Encode false as one and true as two in $\mathbb F_3$. After affine elimination, let $\ell_i(t)$ give the value on wire $i$. A Boolean solution exists exactly when $\prod_i\ell_i(t)$ is nonzero at some ternary point. Lean proves that expanding and reducing this product gives the correct SAT verdict on every binary file parsed as exact-one junctions. An assignment can also be recovered and checked. Greedy elimination sometimes finds a witness directly. When a parameter occurs in at most two distinct forbidden affine hyperplanes, at least one of its three values is available after fixing the others. Use this as a comparison on positive inputs. [Raw decision and witness](../PhysicalPnp/TernaryGridRaw.lean) · [Greedy rule and discovery](../PhysicalPnp/WiringTernaryGreedy.lean) · [Alon on polynomials over grids](https://www.tjhsst.edu/~rlatimer/papers/null2CombinatorialNullstellensatz.pdf)

Full expansion has a proved cost. A file made of $k$ independent four-site blocks has one Boolean solution and a product of $4k$ affine factors. Its reduced polynomial requires at least $2^k$ monomial entries after **every** bijective relabeling of the ternary parameter space. The short explanation is that the product is supported at a single point $a$. Up to a nonzero scalar, its unique reduced polynomial is $\prod_j(1-(t_j-a_j)^2)$. Each factor contributes two nonzero monomials over $\mathbb F_3$, and a bijection only moves the point. Solving each block separately gives the unique assignment directly. The crossed-wiring objective is to use the factors or other wiring data to decide existence, including certifying a zero on negative files, while keeping intermediate work polynomial. Writing down a short product by itself leaves the decision open. [Explicit blocks and expansion bound](../PhysicalPnp/TernaryGridLocks.lean) · [Single-point interpolation proof](../PhysicalPnp/TernaryGridSingleton.lean)

The graph promise also matters for the scope of a successful algorithm. On distinct-port inputs the reduced incidence graph consists of the alternating cycle $v_0,c_0,v_1,c_1,\ldots,v_{n-1},c_{n-1},v_0$ and the perfect matching $c_i v_{\sigma(i)}$. A chosen set of variable vertices must cover each clause vertex exactly once. Moore and Robson prove hardness for cubic monotone one-in-three SAT with planar incidence. Pilz proves hardness for a positive planar variant whose graph can be augmented by a cycle visiting the variables and then the clauses. The project’s direct compiler now realizes the alternating cycle on actual incidence edges, with three distinct data sites in each reduced row, for every raw SAT input. The next complexity obligation is the time to write the ring on an ordinary machine. [Moore and Robson, §3.1](https://arxiv.org/abs/math/0003039) · [Pilz, definition 1 and theorem 4](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SWAT.2018.31) · [Single-cycle construction](../PhysicalPnp/SingleRailSAT.lean)

<details>
<summary>Lean check of the twelve-station files, counts and curve traces</summary>

Run the block with `lake env lean --stdin` from the repository root. It uses the raw SAT serializer and the same scanner and curve as the positive family theorem.

```lean
import PhysicalPnp.WiringCurveContraction

namespace CrossedWiringControls
open PhysicalPnp PhysicalPnp.SharingCircle PhysicalPnp.WiringCurve

def positive : Order 12 where
  toFun := ![4, 10, 1, 5, 3, 2, 8, 6, 0, 11, 9, 7]
  invFun := ![8, 2, 5, 4, 0, 3, 7, 11, 6, 10, 1, 9]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def negative : Order 12 where
  toFun := ![5, 4, 1, 10, 3, 2, 8, 6, 0, 11, 9, 7]
  invFun := ![8, 2, 5, 4, 1, 0, 7, 11, 6, 10, 3, 9]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def count (σ : Order 12) := Fintype.card (Full (rot 12) σ)
def raw (σ : Order 12) := word (rot 12) σ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem core_counts : Fintype.card (Core (rot 12) positive) = 5 ∧
    Fintype.card (Core (rot 12) negative) = 0 := by decide +kernel

theorem distinct_ports : (∀ i, positive i ≠ i ∧ positive i ≠ rot 12 i) ∧
    (∀ i, negative i ≠ i ∧ negative i ≠ rot 12 i) := by decide +kernel

theorem witness : Reduced (rot 12) positive (fun i => decide (i.val ∈ [0, 3, 6, 10])) := by
  decide +kernel

theorem full_counts : count positive = 1280 ∧ count negative = 0 := by
  simp [count, full_count, core_counts.1, core_counts.2]

theorem verdicts : HistoryCNF.BinarySAT (raw positive) ∧ ¬HistoryCNF.BinarySAT (raw negative) := by
  have yes := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Core (rot 12) positive) by
    rw [core_counts.1]
    decide)
  have no := Fintype.card_eq_zero_iff.mp core_counts.2
  exact ⟨(word_iff ..).mpr ⟨yes.some.val, yes.some.property⟩,
    fun h => ((word_iff ..).mp h).elim fun x hx => no.false ⟨x, hx⟩⟩

theorem blind (σ : Order 12) (empty : survivors σ = ∅) : Five.trace (Scan.coefficient (raw σ)) = 0 := by
  apply (Five.zero_iff _).mpr
  change Scan.coefficient (word (rot (3*3+3)) σ) = 0
  rw [coefficient_value 3 σ, empty]
  simp

theorem controls : (raw positive).length = (raw negative).length ∧
    Five.trace (Scan.coefficient (raw positive)) = 0 ∧ Five.trace (Scan.coefficient (raw negative)) = 0 ∧
    (count positive : Five.Scalar) = (count negative : Five.Scalar) := by
  refine ⟨same_length .., blind _ (by decide +kernel), blind _ (by decide +kernel), ?_⟩
  rw [full_counts.1, full_counts.2]
  decide +kernel

end CrossedWiringControls
```

</details>

## When a curve family excludes the desired answer

For an odd prime, a nonsingular cubic with three distinct rational roots has four rational points of order dividing two, including the identity. Its projective point count is divisible by four. At primes congruent to one modulo four its trace is therefore two modulo four and cannot encode a negative instance by zero. This rules out *every* nonsingular Legendre curve at $p=5$ for this target. Conversely, for each prime congruent to three modulo four the curve $y^2=x^3-x$ has trace zero by cancellation under $x\mapsto-x$. At $p=7$ the Legendre parameters $-1$ and $3$ give eight and four points, respectively. The four-divisibility is classical. [Group and trace proof](../PhysicalPnp/SplitCubicTraceTorsion.lean) · [Lean classification](../PhysicalPnp/SplitCubicTraceClassification.lean) · [Auer and Top](https://arxiv.org/abs/math/0106273)

## When local measurements cannot recover a missing residue

There are 409-bit positive exact-one files with the same number of occurrences of every variable and counts five and zero. Replace each by $k$ copies. A measurement may assign an arbitrary joint weight in $\mathbb F_5$ to the complete settings of any proper subset of copies and sum it over all solutions. On the positive file every such sum is multiplied by five for each untouched copy. On the negative file the sum is empty. Every adaptive sequence of these measurements therefore receives identical answers, even when the rounds together touch every copy. Access to all copies in one measurement can matter: pinning variable 4 in each positive block gives residue one. [Serialized base files and model counts](../PhysicalPnp/WiringResidue.lean) · [Adaptive measurements and sharp test](../PhysicalPnp/WiringResidueQueries.lean)

A connected version adds six junctions per block. Three force a unique auxiliary setting. Three more carry an already determined bit and connect the blocks in a ring. The auxiliaries are determined by the bits of their own block, so the factor of five survives even when the measurement sees those wires. This obstructs a specific way of constructing coefficients by local sums modulo five. An algorithm that inspects the raw clauses can tell these fixtures apart. [Connected construction](../PhysicalPnp/WiringResidueConnected.lean)

## Can perfect matching compute the same contraction?

An invertible change of binary coordinates is allowed at each port, with the inverse transpose on the opposite end of a shared edge so that contractions are preserved. A perfect-matching signature has definite parity. Deleting an odd or an even number of designated vertices leaves an odd number of vertices on one of the two classes, making its matching sum zero there. This parity condition is standard. [Perfect-matching proof](../PhysicalPnp/WiringParityBasisMatching.lean) · [Cai and Gorenstein](https://theoryofcomputing.org/articles/v010a007/)

One edge between an exactly-one junction and a three-use copy junction already prevents both signatures from acquiring definite parity. Slice either changed tensor at that edge and take the determinant of $S_0+tS_1$. Definite parity makes the linear term vanish. The two requirements on the shared matrix contradict its invertibility, even when the other four matrices are independent. The obstruction holds over every field, with an additional single-vertex obstruction for COPY in characteristic two. It applies to the direct local replacement on the public wiring. Grouping several junctions or enlarging the edge register changes its hypotheses. [Single-edge obstruction](../PhysicalPnp/WiringParityBasisEdge.lean) · [Arbitrary port order](../PhysicalPnp/WiringParityBasisPorts.lean) · [Application to the circle](../PhysicalPnp/WiringParityBasisCircle.lean)

Two explicit groupings settle how far this local obstruction extends. Summing out the bit between one exact-one junction and one copy junction gives a four-port tensor. Its three ways of splitting the ports into pairs have ranks two, three and three. Every cyclic port order exposes a forbidden rank-three cut for the direct matching construction. Grouping the two auxiliary clauses at a circle site instead, and summing their private bits with the data copy, gives a three-port equality with weights two and one. Over $\mathbb F_5$ it does have a four-vertex planar matching realization after a change of coordinates. The neighboring exact-one junction and this patch still cannot both satisfy the matching parity condition in compatible coordinates on their shared wire. Reopen this approach for a proposed larger grouping that removes that specific interface and can be assembled on the full crossed family. [Four-port rank obstruction](../PhysicalPnp/WiringParityBasisFused.lean) · [Planar realization and residual edge](../PhysicalPnp/WiringParityBasisFusedPatch.lean) · [Standard parity condition](https://theoryofcomputing.org/articles/v010a007/)

## How much does it cost to discover the wiring?

Given an arbitrary word, the recognizer parses the clauses, tries all six local permutations per block, regenerates the proposed canonical file and compares every bit. It accepts exactly the files in the family. Its optional Boolean result is correct for raw SAT whenever it returns either answer. The verified allowance for recognition, regeneration, comparison and readout is $18(L+1)^3+6000(L+1)^2$ indexed operations, with arithmetic on names and positions. The $L+1$ ordinary-tape clock above applies to computing the coefficient on a recognized file. The cost proof for discovering membership uses the indexed model. [Exact recognition](../PhysicalPnp/WiringCurveDiscovery.lean) · [Metered implementation](../PhysicalPnp/WiringCurveDiscoveryWork.lean)

The matched test programs have at least one surviving pattern in *each* block considered separately. Opposite transpositions can still eliminate every common pattern. There are $2^{k-2}$ distinct controls on each side at each $k\ge2$, with equal file lengths. An independent baseline decodes the raw clauses, propagates exact-one constraints, splits components and uses matching on residuals of degree at most two. On all 126 controls at two through seven blocks, all four variable/value orders agreed with the curve reader. At seven blocks it used 4–17 branch points on negative files and 8–13 on positive ones. These measurements give no evidence for an exponential separation from ordinary preprocessing. Run `python3 scripts/wiring_curve_baseline.py` to repeat the 504 comparisons. [Matched controls](../PhysicalPnp/WiringCurveControls.lean) · [Raw-word exporter](../scripts/WiringCurveWords.lean) · [Comparison](../scripts/wiring_curve_baseline.py)

For the connected five-model controls, the modular obstruction also has an exact precision cost. An integer-weighted observation touching $h$ of $k$ blocks always has total divisible by $5^{k-h}$. Pinning the same marked variable in each observed block gives exactly $5^{k-h}$. A residue modulo $5^r$ can therefore distinguish that particular measurement precisely when $r>k-h$. The eighth bit of these particular canonical files already distinguishes the two outcomes. This shows where the restriction on the detector enters. [Precision calculation](../PhysicalPnp/WiringResiduePrecision.lean) · [Raw reader](../PhysicalPnp/WiringResidueReader.lean)
