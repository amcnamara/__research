# Failed proof transfers and counterexamples

## Iteration 1

| Attempt | Decisive example or hypothesis | Surviving alternative |
|---|---|---|
| Charge a Boolean evaluator for the arithmetic cost of its canonical multilinear polynomial | TENSOR-2READ, including sparse monotone CNF. TABLE-AFF gives a cheap evaluator agreeing on whole coefficient down-sets. | Bound all small representatives or exploit visible circuit syntax. |
| Reconstruct a formal lower bound from leading witnesses | TENSOR-TROP admits polynomial-delay optimization of the first polynomially many terms. TENSOR-ADAPT rules out exact hidden-predicate weight recovery below its probe bound. | Nonlinear symbolic combination with explicit size accounting. |
| Decide SAT from finitely many fixed jets of its violation enumerator | B-POLY constructs opposite-SAT examples at all prescribed algebraic sites. | Occurrence-dependent deformations or preprocessing. B-POWER locates the cost of a single fixed-activity readout. |
| Substitute a short terminal fingerprint for an arbitrary merge state | FP2 separates distinct flats after one hyperplane, FP3 has exponential cut rank, FP7–FP9 erase product-probe information. | Contract explicitly restricted residual families at a proved total cost. |
| Use the linear span for arbitrary joint readouts | Two endpoint pins on a marked three-vertex path pass the span check and are infeasible. | SYM-TWO, special component images, or pivot search. |
| Generate all unmarked cubic zero identities by affine multiples of local equations | SYM-PRISM gives a 13-term dual and an impossible triple. | Higher-degree certificates or pivot-based recognition. |
| Freely symmetrize directed dependencies | SYM-COST gives a linear rank loss on disjoint directed edges for affine lifts preserving the whole relaxation. | A witness-selective encoding or a justified low-rank factorization. |
| Replace signed affine-clause evaluation with a worst-case constant-factor positive count | SYM-COUNT encodes Max Cut at zero rank deficiency. SYM-FOURIER excludes positive unit-activity pin amplification. | Direct decision signatures or different access to the signed sum. |
| Bound cancellation order by rank deficiency for shared literal-position weights | DEF-LAYERS gives a d-flat invisible to all degree-below-d probes at deficiency one. | Distinct per-site weights or DEF-SPARSE when ambiguity is bounded. |

## Iteration 2

| Proposed transfer | Failure and surviving target |
|---|---|
| Infer a bounded-codimension affine isolating slice from bounded surplus and alternating rank | On b disjoint symmetric matching guards any such slice needs at least b equations even at δ=p=0. A product algorithm handles these examples. [Proof](../../branches/isotropic-flat.md) |
| Treat a fiberwise nonzero baseline as a nonzero joint contraction | A product with k independent odd-pair constraints forces k changes at the common baseline. Interpolation or sparse univariate perturbations can hit many independent factors simultaneously. [Construction](../../branches/coupled.md) |
| Infer constant proof degree on unrestricted boundary-readout counts from acyclicity or matching structure | A copy reduction from hard graph colouring gives degree Ω(k) and exponential size at k growing linearly with input size. The fixed three-readout case is open. [R6](../../branches/readout-frontier.md) |
| Exclude the Fano plane at deficiency one or deduce bounded width from exclusion of one nonplanar projective geometry | An actual matched core at δ=1 realizes the Fano plane. Planar graphic matroids can have arbitrarily large width. More specific restrictions on the syndrome space are required. [Sharpness example](../../branches/orbit-geometry.md) |

## Iteration 3

| Attempt | Decisive evidence and scope |
|---|---|
| Extend the aligned bound of at most δ tetrahedral blocks verbatim to all exact flats | An explicit δ=1 core has two blocks. Finite-state recurrence still bounds their number for fixed δ. [Example](../../branches/unaligned-minors.md) |
| Bound hidden pathwidth by input surplus and invoke the polynomial path solver | Zero-surplus affine cores realize cone graphs over arbitrarily tall ternary trees. Their direction pathwidth grows linearly with height. [Construction](../../branches/series-parallel-flats.md) |
| Repair every series-parallel pole evaluation by giving sites independent labels over $`F_2`$ | A ten-leaf affine tree cancels identically at explicit linearly independent tags. Regular shifted baselines still work. [Example](../../branches/branching-hits.md) |
| Infer a general circle-graph solver from independent tight-cut sums, proper projections, one arbitrarily fixed cycle partition, or all translated voltage demands | A six-cycle loses its crossing-edge consistency; a two-edge matching misses a target despite full proper projections; a doubled triangle defeats both the fixed partition and voltage lifting. The supplied brace proof also has a failed centered evaluation. [Details and hypotheses](../../branches/circulation-labels.md) |
| Make a logarithmic-surplus decision reduction preserve a full Hamiltonian cycle enumerator through polynomial-size affine factors | The formal contraction has a $`2^{\delta}`$ poly-size border circuit at bounded output degree. Under EXT-HC-PERM this excludes the proposed weighted preservation even for nonlinear supports. A decision-only reduction remains open. [Proof](../../branches/symbolic-residue.md) |

## Iteration 4

| Attempt | Evidence and surviving scope |
|---|---|
| Pay only one unit per ordinary three-literal clause by routing its exact test through an arbitrary raw three-row gadget | The exact optimum in this model is $`\max_J(2\lvert J\rvert-\lvert\mathrm{vars}(J)\rvert)`$. Shared nonlocal preprocessing that preserves only the decision can escape it. [EX-TABLE](../../branches/existential-encodings.md) |
| Infer small visible normal width from small hidden width after all bounded local affine deductions and global signed-literal implication closure | Surplus-zero essential guarded circuits encode any binary matroid in visible cut ranks, even after these deductions. Conditioning a guard and testing its forced parity equations can reveal more. [REG-GUARD](../../branches/regularization.md) |
| Assume one independent-pole perturbation repairs every mixed-chart tree, or search only sparse strongly connected supports for one parity | A twenty-leaf product vanishes identically on the first layer. A dense directed family has only its full support at the target parity. Repeated layers or induced-component operators solve their respective examples. [Pole example](../../branches/regularization.md) · [Dense support](../../branches/flat-identification.md) |
| Transfer a universal logarithmic-deficiency table compiler by allowing uncontrolled witness multiplicity while keeping the set of decoded outputs | The cubic graph forces linear deficiency even for distributed additive decoding. A bounded number of nonlinear decoder gates or sufficiently few false-positive outputs still incurs a quantitative cost. Raw-port 2-CNFs can also require linear deficiency. The pure decision problem with a freshly compiled instance remains open. [Sidon and rectangle proofs](../../branches/sidon-interfaces.md) |
| Infer a connected overlap graph or small tree syndrome for every abstract zero-deficiency core | Cyclic matched two-planes have no pairwise overlaps, admit no direct sum decomposition, and have k=m. EX-TREE applies to genuine table networks. [Explicit construction](../../branches/shared-normal-trees.md) |

## Iteration 5

| Attempt | Evidence and surviving scope |
|---|---|
| Use small two-side rectangle rank or Gaussian elimination to infer inexpensive raw parity ports | Every bipartite parity split has at most two rectangles. Three-row existential networks still require linear deficiency because a three-way junction cannot realize all four incident parity states. [Tripod argument](../../branches/parity-ports.md) |
| Infer that a Fano minor decides the exceptional bit, or that its coset always contains the homogeneous offset | A colorable nine-column core has a Fano minor, whereas the Fano restriction fails. Nonquaternary two-bit offsets can have a genuinely translated hole. [Strict counterexample](../../branches/critical-codes.md) · [General classification](../../branches/offset-markings.md) |
| Resolve every exceptional bit by a quadratic separator, bounded static degree, or recursively splitting along intersections of dimension at most two | Even directed cycles yield nonisotropic failing cores with no such split and logarithmic separator degree. Acyclic guarded pebbling instances require almost-linear static degree at one readout, although degree-two polynomial calculus resolves them. [Cycle family](../../branches/offset-markings.md) · [Pebbling family](../../branches/static-pebbling.md) |
| Treat two signed matching elimination rules, or a compact exact CNF on the raw guards, as a general SAT reduction | Arbitrary 3SAT reduces to fixed points of both rules. A middle threshold needs exponentially many raw clauses and has a compact auxiliary formulation. [Constructions](../../branches/decision-compilation.md) |
| Transfer a bound on affine offset templates to affine input-dependent coefficients or arbitrary repeated input access | Layered branching programs, including both orientations of cubic-graph membership, have unit-equation templates of deficiency one with varying coefficients. Repeated single-bit row masks implement ordinary Boolean formulas on a tree. [Branching programs](../../branches/affine-offsets.md) · [Row masks](../../branches/adaptive-interfaces.md) |

## Iteration 6

| Proposed transfer | Evidence and remaining route |
|---|---|
| Enumerate an entire high-rank separator or pay one determinant correction per assignment coordinate | The projection of a tight group has at most one forbidden value. All coordinate correction graphs on an unsplit core are cliques of size at least three in every basis. A shared residual edge helps some split instances. A separate determinantal reference can still solve all offsets. [Split](../../branches/tight-core-splits.md) · [Correction obstruction](../../branches/offset-determinants.md) |
| Cover every first-deficiency core by one of the Fano or Kuratowski minor exclusions | A rejecting six-site core already has all four minors. Single rim contractions propagate these minors to every larger member. Its cycle presentation and special energy give separate algorithms. [Minimal certificates](../../branches/mixed-local-minors.md) |
| Drop the deficiency bound symmetrically from the four excluded-minor algorithms | The primal bipartite graphic exclusion admits arbitrary-deficiency optimization. The other three contain all graphic normal matroids, hence arbitrary signed NAE-3SAT. [Reduction](../../branches/positive-walsh-compilation.md) |
| Treat two passes of witness-dependent coefficients like formal independent weight variables | Two-pass, width-two partial deterministic pencils with a guaranteed extension-field completion can encode arbitrary SAT on the Boolean cube. Invertible width two has a constructive Fourier algorithm. [Pencils](../../branches/witness-pencils.md) |
| Solve all canonical private deficiency-two blocks by one ordinary slot matroid | Mixed signatures have incomparable modes. They encode arbitrary 3SAT even with every variable in a canonical group, degree three and acyclic raw binary implications. Matching-tight blocks admit ordinary demands at arbitrary deficiency. [Mixed reductions](../../branches/private-compilation.md) |

## Iteration 7

| Proposed transfer | What the test establishes |
|---|---|
| Use optimization with one freely chosen affine parity on visible bits as a black box for two simultaneous parities. | Exact linear costs and an adversarial optimal witness need exponentially many oracle queries. The Boolean projections have small parsimonious bipartite matching realizations. The bound concerns the projected interface. [Proof](../../branches/parity-oracle-separation.md) |
| Forget directions when using undirected labelled full immersions, or summarize exact balance once by a constant number of parity bits. | Two labelled trails on the doubled triangle give an impossible directed target. Uniform zero-label port replacements preserve the failure. Even preserving existential two-readout tests can cost linearly many fixed sketch bits. [Immersions](../../branches/signed-chord-parities.md) · [Sketches](../../branches/balance-quotients.md) |
| Conclude that a hard normal core must have a removable minor obstruction or a small modular violation certificate. | Linear resilience holds even on rejecting asymmetric examples. Their actual realizable violation sets defeat all sufficiently small group labels and persist on a branch of an adaptive parity tree. [RC-RING](../../branches/robust-normal-cores.md) |
| Prove a Boolean circuit lower bound by polynomial-size Walsh objectives with unrestricted hidden variables. | Such projections characterize NP/poly, and one negation of a conjunction gives an asymptotically sharp jump in projected nullity. [SW-NOT and SW-VERIFIER](../../branches/semantic-walsh-rank.md) |
| Bound distance to a solution of two Pfaffian constraints by the polynomial test degree and the rank of their difference. | A degree-one test and one rank-two companion force an arbitrarily long even path. [PP-PATH](../../branches/pfaffian-proximity.md) |

## Iteration 8

| Candidate operation | What the evidence rules out or preserves |
|---|---|
| Use the published apex-circle vertex-minor decision theorem for exact readouts. | The theorem permits changes between apex vertices. The two terminals representing a bit need their relative edge preserved. The affine transport remains exact and the recognizable regular bipartite orbit is decidable. [Local moves](../../branches/local-complement-readouts.md) · [Recognition](../../branches/css-regular-recognition.md) |
| Replace the five quaternary count evaluations by one coherent integral norm lift or recover specified phases from the two residue charts. | A five-point rank-two restriction fails already modulo four. Prescribed ternary/quaternary phases can disagree on four indices. Independent lifts with four synchronized factors do recover each support indicator modulo eight. [Counterexamples](../../branches/quaternary-phase-transport.md) · [Four-copy computation](../../branches/modular-principal-isolation.md) |
| Compress all modular deletion counts into polynomial-dimensional linear boundary states on every cut. | The binary table has rank exactly exponential in the cross rank. A connected three-readout construction retains this even for the parity of discrepancies alone. Decision at high rank may discard these unrequested outputs. [MI-RANK](../../branches/modular-principal-isolation.md) |
| Complete every Euler gain using all or some coherent trails of one maximum packing. | A doubled triangle has a feasible target missed even on insisting on any nonempty subpacking of the exhibited maximum packing. Full-rank packing remains sufficient. [Example](../../branches/euler-tour-gain.md) |
| Infer an efficient general private compiler from an exchange, closure, or arithmetic presentation of each block. | Three-input OR admits opposite parities, unrestricted copies obstruct the edge network, common Horn signs can fail, and sparse arithmetic encoding of arbitrary clauses can have excessive degree or rank. Even an easy power-coordinate family can have superpolynomially many indicator frequencies. [Exchange](../../branches/mixed-edge-interfaces.md) · [Horn calibration](../../branches/horn-private-agreement.md) · [Arithmetic tests](../../branches/artin-schreier-interfaces.md) |
| Use constant or logarithmically many internal support pins after first removing pendant factors and rank-one splits. | The same split-prime graph with vertex connectivity n−O(1) and linear rank-width supports yes and no systems whose five counts vanish under fewer than (n−1)/24 arbitrary ordinary pins. The bound prices the number of pinned coordinates, independently of the number of queries. [PC-DEPTH](../../branches/prime-cancellation.md) |
| Infer from signed local marginal agreement that the two sides can choose compatible positions for their exceptional edge. | Iteration 15 correction. Conditioning a compatible integer family on one wildcard exposes the opposite conservation contradiction even before a selector is added. The dense and selector encodings both reject at bounded width. [COH-SELECT](../../branches/cohomological-private-agreement.md) |

## Iteration 9

| Attempt | Evidence and surviving question |
|---|---|
| Expose every polynomially sparse target with one polynomial-size graph-independent list of partial vertex assignments. | A connected cactus with d free pairs requires at least binom(m,d)/2^d probes even when arbitrary required and forbidden bits are allowed. Dense XOR probes have optimal codimension d. Evaluating that probe on one direction remains open at high cut-rank. [Proof](../../branches/sparse-principal-isolation.md) |
| Reach every fixed projective competitor on both parities through pointwise transport of the terminal signatures. | The even and odd nuisance planes must be paired annihilators. Two fixed projective directions violate this condition. Singular auxiliary maps cannot supply a pointwise sound subtest for those pairs. [Certificate](../../branches/terminal-signature-actions.md) |
| Obtain a larger connected split-prime host and a sound full-rank affine projection onto an entire connected source of at least three vertices. | The universal cut identities preclude it. One additional marker and restriction to its even slice permit a prime host. This costs a readout row. [Substitution](../../branches/readout-substitution.md) |
| Extend field-product solvability to all local ring multiplications under affine coupling. | A nilpotent in the radical modulo its square yields a missing value after an explicit affine perturbation. The fixed-block coupling then simulates SAT. The necessity proof covers all nonreduced finite commutative unital binary algebras. [Proof](../../branches/singer-sat-interfaces.md) |
| Detect every attainable extra probe on an odd product fiber using a bounded-degree weight. | A directed cycle has a nonempty selected side with arbitrarily many free bits, erasing every fixed-degree weight. An independently computed exception confines the unresolved targets to one reachable configuration. [Product readouts](../../branches/product-readout.md) |

## Iteration 10

| Proposed inference | Counterexample and surviving operation |
|---|---|
| A universal constant number of affine-coupled block tests certifies all larger powers of every fixed Boolean block. | The first failure is any prescribed power of two, with dimension growing and polynomial-size local circuits. A common diagonal produces actual witnesses strictly below that threshold. [Delayed obstruction](../../branches/power-obstruction.md) |
| A positive exterior coefficient automatically provides a common binary isotropic half-space, possibly after mixing copies. | A Hermitian triple generates the full three-by-three algebra over the four-element field, precluding a rational three-plane and bounding every global isotropic space by two dimensions per copy. Narrow outgoing readouts allow a different constructive procedure. [Counterexample](../../branches/quadratic-triple-planes.md) |
| A zero triple wedge yields a one-copy or a two-copy rejection. | Three six-input equivalence classes pass every such test, including the vector cross product. The census exhausts the small inputs and neither asserts nor needs all-power robustness of these classes. [Census](../../branches/quadratic-triple-holes.md) |
| Separating ever more terminal charts with additive characters, convex optimization, or any fixed number of moment coordinates decides one projective direction. | A connected true-twin expansion has nonempty nuisances in all sixteen choices and defeats every group-valued linear separator in all 96 disjoint pairs. Uniform parity fibers have matching moments in every fixed degree for sufficiently many clones. [Witness and lift](../../branches/projective-character-isolation.md) |

## Iteration 11 counterexamples and successful replacements

| Proposed inference | Evidence and remaining scope |
|---|---|
| No graph splits and high rank-width remove the obstruction to additive terminal separation or moment lifting. | Connected split-prime graphs with linear connectivity and width still defeat all charts and linear-degree moments. Verified parity aggregation on the raw rows decides this family. [Obstruction](../../branches/prime-moment-obstruction.md) · [Recovery](../../branches/recognizing-type-ports.md) |
| A robust quadratic triple on seven inputs must restrict to one robust six-input triple. | Every hyperplane of the explicit eleven-monomial triple has a hole. Its four-dimensional translation code nevertheless yields a pivot on every coupled system. [Certificates](../../branches/seven-variable-quadratic-core.md) |
| The quartic private-lifting construction should keep row images at degree three under arbitrarily many private constraints at fixed output size. | A dense incomplete cubic row loses an attained value in bounded codimension by trilinear slice rank and a quadratic bias argument. This leaves other cubic mechanisms open. [Degree boundary](../../branches/quartic-delayed-powers.md) |
| A local affine right inverse is necessary for a fixed block to meet all affine couplings at all targets. | Flat-supported three-color maps can lack even an unperturbed affine section and have an odd weighted count in every coupled fiber. [Flat construction](../../branches/graph-moment-certificates.md) |

## Iteration 12 counterexamples

| Proposed transfer | Failure and replacement |
|---|---|
| Carry the three binary polar directions through symbolic elimination of unmarked traversal sites. | Constant-parity actual inputs can generate arbitrarily many projective directions over the Schur field. Interface representatives or one-sided bipartite parity still give algorithms. [Counterexample](../../branches/tagged-cut-interfaces.md) |
| Preserve an ordinary graph's entire rank-three readout in one unrestricted balanced graph. | A full-rank balanced three-bit image misses at most one point; an edge with a third isolated vertex can miss two ordinary outputs. Target-specific reductions remain possible. [Proof](../../branches/balanced-three-completion.md) |
| Once the leaf readouts are spanned, remaining leaves can always be removed without changing target feasibility. | A second leaf can recover the target even at join rank k−1. The actual deficit is at most one per provider, yielding the bounded-extra-leaf theorem. [Examples](../../branches/near-threshold-stars.md) |
| Find a witness in the positive flat-supported family by repeatedly querying polynomial-time feasibility with one bit fixed. | A single fixed normal bit already encodes graph coloring. Odd prefix parity and channel structure give separate search procedures. [Reduction](../../branches/flat-normal-witnesses.md) · [Search](../../branches/normal-channel-search.md) |

## Iteration 13 counterexamples

| Proposal | Exact failure |
|---|---|
| Apply a connected three-root vertex-minor theorem directly to three positive pins. | Root operations can change a positive triangle into a rejecting path. Each pendant retains its terminal coordinate, and the target matching on six named vertices retains all three constraints. [Framing](../../branches/framed-positive-pins.md) |
| Test the three-plane by solving its linear contraction equations, possibly after choosing the most favorable terminal chart. | The five-site fan with a triangle switch passes the equations. All 144 legitimate recodings of a single prime rejecting family do so as well. [Trivector counterexample](../../branches/framed-trivectors.md) |
| Use separate positive tests on all two-dimensional terminal quotients, or replace labelled local-complementation minors with pivot-minors on bipartite inputs. | An eight-site graph passes all seven projections with the same fixed terminal slopes and attains exactly the six noneven core graphs. A seven-site bipartite example reaches the named matching but has no pivot-minor realizing it. [Exact examples](../../branches/framed-schur-targets.md) |
| Binary-defined principal radicals imply a binary symmetric matrix with the same principal support. | A directed asymmetric four-site component has no such symmetric representative, yet fifteen circle parity lifts count the requested gains for both a yes and a no target. [Descent criterion](../../branches/symmetric-rank-one-detectors.md) |

## Iteration 14 counterexamples

| Proposal | Exact failure |
|---|---|
| Replace arbitrarily many required ports by one fixed three-pin gadget while preserving every host decision. | A feasible local port word belongs to a flat of codimension at most three. An alternate point, parity repairs and a negative path host force acceptance after attachment. Adaptive opaque-host queries also need linear total pin budget. [Proof](../../branches/pin-broadcast.md) |
| High connectivity and full linkage to the three terminals imply a bounded routing certificate for the prescribed matching. | Positive and negative split-prime graphs can agree on all small-budget target graphs despite linear balanced cut-rank; a forced cycle consumes linearly many original helpers. [Families](../../branches/prime-framed-routes.md) |
| Any polynomial construction at bounded backward influence also decides existential normal completion at fixed prefixes. | A single prescribed site at backward rank one can encode coloring. Parity differs from nonemptiness, even on the acyclic instances in the reduction. [Proof](../../branches/backward-normal-parity.md) |
| Two inputs per quadratic output plus a constant always suffice to preserve robustness under restriction. | For each k at least three there is an all-power constructive example needing all 2k+floor(k/3) inputs already for one-copy robustness. [Construction](../../branches/quadratic-rank-kernel.md) |
| A universally sufficient list of actual feasible pasts always has size single-exponential in the readout count times a fixed polynomial in dimension. | A product of $`k`$ transitive tournaments on $`b`$ sites per group has $`b^{k}`$ different words isolated by $`k`$ positive reads. [Proof](../../branches/guarded-cascade-moments.md) |

## Iteration 15 counterexamples and limits

| Proposal | Exact failure |
|---|---|
| The complete wildcard conflict biclique itself survives high cohomological levels. | Pin a single left wildcard. The opposite charge contradicts signed integer edge totals; after pruning all left wildcards its own charge also contradicts. The occurrence-split encoding rejects by level 19. The new hard family uses independent random 3NAE instances. [Correction and replacement](../../branches/projected-cohomological-agreement.md) |
| Apply tensor Noetherianity directly to increasing sets of maps with failure by power t to obtain a failure horizon. | Restriction-closed rank-bounded tensor classes can form infinite increasing chains. Local recognition and first-failure time are different conclusions. [Direction and example](../../branches/bounded-degree-restrictions.md) |
| Specializing the canonical multilinear representative at one non-Boolean weight preserves the complexity of graph cut membership. | On simple bipartite subcubic graphs a single tied numeric evaluation is parity-P-complete. Retaining four variable edges already makes recognition of robust projected scalar quadratics parity-P-complete. [Cut simulation](../../branches/diagonal-cut-projection.md) · [Four-edge projection](../../branches/projected-rule-hierarchy.md) |
| Hiding the coefficients of a quadratic rule behind NP witnesses has the same proved cost as reading its coefficient array. | For h outputs the projected presentation is complete for Boolean hierarchy level 2h+2, even on 2h visible bits. The coefficient-array problem is in P. A strict separation of these classes is open. [Proof](../../branches/projected-rule-hierarchy.md) |

## Iteration 16 counterexamples and limits

| Proposal | Exact failure |
|---|---|
| Relative approximation of a cubic fourth moment can use ordinary additive cube sampling at the scale needed for SAT. | The no value is $`2^{(-2n)}`$, and a single witness changes it by a huge factor while the absolute value remains tiny. Relative accuracy on this sparse cubic family is equivalent to deciding SAT. [Normalization and reduction](../../branches/cubic-fourier-accuracy.md) |
| A cubic without a compositional graph-moment certificate cannot support constructive witnesses for every coupling. | A five-bit table has an affine section on each of 1,024 self perturbations. No single direction plane works for them all, but elimination solves arbitrary powers. [Concrete table](../../branches/cubic-pair-power-kernel.md) |
| Hard counts modulo an odd prime diagnose hard unpinned witness construction. | An acyclic instance admits direct construction yet its unpinned count modulo any fixed odd prime can encode arbitrary SAT counts. Hidden odd cycles separately force logarithmic degrees for moment-only recovery. [Examples](../../branches/normal-search-signatures.md) |
| Deterministic single parity evaluation suffices for arbitrary fixed nonzero-modulus witness multiplicity promises at polynomial black-box cost. | Exact degree depends on the modulus; any fixed modulus with an odd divisor incurs exponential per-branch probes in the number of witness bits. Power-of-two moduli have bounded cost. [Exact formula](../../branches/witness-probe-isolation.md) |

## Iteration 17 counterexamples and limits

| Proposal | Exact failure |
|---|---|
| Replace the finite analytic or geometric rank by its tensor-power growth rate, or query all Strassen support functionals. | On cubic regular graphs these data are identical at fixed order and degree, while geometric rank determines maximum cut and the binary analytic rank has a hard constant-rate additive gap. $`K_{3,3}`$ and the triangular prism give explicit finite deficits nine and seven. [Proof](../../branches/local-grid-ranks.md) |
| Typical quadratic twists suffice to recover the exceptional twist encoding SAT. | Every sign phase has the same shift mean and even a constant input-independent answer has a high constant fraction of accurate shifts. At one input length the top cubic is shared by yes and no instances. [Moment identities](../../branches/quadratic-twist-moments.md) |
| Apply a four-bit homogeneous selector within a compulsory tripartite chart with a bilinear shift omitting one group. | Summing the omitted group gives a fiber-quadruple count. Adding that shift can only sign some of the existing contributions. The strict 5/32 to 11/32 increase uses a different arrangement. [Gadget and obstruction](../../branches/homogeneous-fourier-selector.md) |
| A tractable recognition test or a compact virtual LP implies a compact ordinary linear extension of a projected SAT hull. | Odd-component membership is a connectivity test and its support function has a two-LP representation under the registered preprint. Perfect-matching extension complexity forces exponentially many ordinary inequalities in graph order. [Exact hull](../../branches/charged-cut-proofs.md) |

## Iteration 18 · Hypotheses falsified by recognized mixed formulas

- Low internal product width cannot ensure tractability. At dimension two an arbitrary observed dot-product mask expresses three-colouring. Increasing the dimension admits a uniform label-blind approximation on all masks and can erase the original decision gap. [Rank characters](../../branches/laminar-dot-product-groups.md)
- Grouping invertible multipliers by rank or valuation misses the full circuit encoded in a reciprocal with coordinate pins. Nilpotent tails of fourth power zero suffice. [Fixed unit target](../../branches/truncated-reciprocal-groups.md)
- Separate low-rank approximations in a single balanced layout fail on the middle-layer identity extracted from a mixed grid. This supplies no lower bound for signed adaptive mixtures of layouts. [Rank obstruction](../../branches/affine-selector-fourier-groups.md)
- Summing identical block charge cuts can accept a nonextendible public bit even with arbitrarily large cut slack. Two logical graph probes also miss a deleted state when every accepted point lies on an accepted affine line. [Joint feasibility](../../branches/charged-profile-packing.md) · [Port test](../../branches/transverse-port-flats.md)

## Iteration 19 · Local swap rank and marked presentations

- The optimal symmetric singlet rank-product exponent is separated from Appendix B’s unrestricted crossing exponent. Further optimization inside that two-dimensional algebra cannot close the gap. [Two-flag lower bound](../../branches/swap-shell-flags.md)
- Discounting shared tag bits in an input-only promise can understate the mixed rank by an exponential factor in the word length. Adding output promises changes which entries must be correct. Minimum rank alone also says little about recovering the factors or contracting their chain. [Shared labels](../../branches/promised-swap-rank.md) · [Optimal synthesis](../../branches/shared-label-prices.md) · [Hard chain](../../branches/local-swap-factors.md)
- Small dual codimension after projective descent stops being an efficient feasibility criterion at codimension two. In knot diagrams, an independently certified large bridge number still coexists with the original hard colouring promise. [Projective chart compiler](../../branches/projective-chart-covers.md) · [Bridge inflation](../../branches/marked-twist-certificates.md)

## Iteration 20

| Proposed transfer | Decisive test and surviving scope |
|---|---|
| Reproduce the arbitrary-SAT density by constructing a small exact arithmetic circuit or a polynomial list of determinant or Pfaffian sign predictors. | A fixed equality form already projects to the directed Hamiltonian cycle polynomial. Four repeated bits per block can force exponential Pfaffian rank even with independent gauges and pointwise error on the sampled matrices. Direct estimates of one scalar remain open. [Sparse form](../../branches/paired-grassmann-signs.md) · [Query error](../../branches/pfaffian-sign-density.md) |
| Use positive capacity or relative-interior Newton membership to detect the required common-base monomial. | The central half vector lies in both base polytopes for every unit-free input. On the all-eight-clause contradiction, two complementary common bases certify the target in the square although it is absent initially. [Proof](../../branches/paired-grassmann-signs.md#why-capacity-and-basis-polytopes-lose-the-decision-gap) |
| Recover the sign by sampling small ideal norms of the original cyclotomic scheme, or give an analytic routine the global degree as inexpensive input. | Every small coefficient is identical up to exponential norm, and computing the original degree is #P-hard. The square-subgroup quotient genuinely removes the norm obstruction and puts the full count in coefficient four. [Norms](../../branches/positive-cyclotomic-values.md) · [Local factor](../../branches/quadratic-cyclotomic-quotient.md) |
| Infer a general compiler certificate from Montesinos parsings, field invertibility, cheap local sharing or sparse polynomial calculus. | Some actual hard knots are outside the Montesinos isotopy class. Every Boolean circuit has coordinate-only masks of the public cubing permutation, and on hard negatives sparse refutations can still be exponential. [Knot range](../../branches/marked-twist-certificates.md) · [Proof systems](../../branches/gold-mask-refutations.md) |

## Iteration 21

| Proposed transfer | Evidence and remaining operation |
|---|---|
| Use an explicitly small module with the same mean sign or a short expanded cyclic inverse on negatives. | A uniform positive sign density with the original queries forces exponentially many characters. The inverse Cauchy table of a two-clause contradiction has exponential rank across a balanced partition. The deterministic Frobenius-factor description remains small. [Density](../../branches/character-support-compression.md) · [Inversion](../../branches/cyclic-euler-norms.md) |
| Read the full local count from a few invariant configurations at small binary precision. | With $`r`$ observed fiber coordinates, support $`D`$ and precision $`\ell`$, the positive-support count vanishes whenever $`r+\mathrm{floor}(\log_{2}D)+\ell`$ is at most the free-fiber dimension. Pinned subsets attain the bound; a linear-size nonequivariant circuit can select a representative. [Local probes](../../branches/local-etale-certificates.md) |
| Exploit an outerplanar quotient by counting the lifted straight-ahead strands, or replace individual link markings by one uniform meridian value. | Guarded positive inputs force genus at least half the totient of the deck order in every equivariant graph rotation. Ordinary uniform meridian marking has a polynomial algorithm; full branching alone permits all hard inputs. Decision-only interval conversion and geometric compression remain open. [Genus](../../branches/medial-cyclic-surfaces.md) · [Link height](../../branches/cyclic-branched-link-homology.md) |

## Iteration 22

| Proposed transfer | Evidence and remaining operation |
|---|---|
| Recover a new finite coloring by deforming the known cyclic one, adding solvable stages, or measuring more twisted homology on the planted manifold. | On the actual compiler the knot commutator is perfect. The fixed reference epimorphism induces homology equivalence on every pulled-back coefficient module, and the cyclic component has a global projector. Further representations lie on a different component. [Plus map](../../branches/alexander-trivial-gate-compiler.md) · [Projector](../../branches/alexander-component-projector.md) |
| Infer a small sheet computation from a nearly disjoint twist system or compile the literal masks in one interval order with auxiliary space. | One exceptional twist curve already restores the entire hard family. An arbitrary number of auxiliary interval points cannot lower the number of terminal isometries needed for faithful shared-order masks. [Disjoint-twist algorithm](../../branches/normal-satellite-algorithms.md) · [Interval bounds](../../branches/interval-orbit-compilation.md) |
| Read the exact Boolean answer from the usual approximate high-temperature free energy or a fixed number of low-order coefficients. | The new strictly positive system has a uniform contraction coefficient and all Taylor coefficients below the clause count agree with the signal-free model. The witness enters in the final unit residue. [Exact gap and probes](../../branches/high-temperature-euler-signal.md) |

## Iteration 23

| Proposed transfer | Evidence and remaining operation |
|---|---|
| Use bounded Seifert genus, an unknotting crossing, ribbon data or a smoothly contractible filling to certify the entire finite-color decision efficiently. | A genus-one zero-baseline compiler has all four properties. Its ordinary closed double cover has its first five-sheeted cover exactly on positive inputs. Restricting to homology of the displayed filling discards the necessary representation. [Phase compiler](../../branches/longitude-phase-gates.md) |
| Derive a general certificate separation from hard raw polynomial-calculus refutations. | The expander family has the optimal planar exponent in raw PC/PCR and resolution, but genuine color indicators can expose integer carries, giving polynomial-size ordinary cutting-planes refutations of those very knots. [Carry proof](../../branches/knot-width-and-carries.md) |
| Replace the relative primitive-root minimum by sublinear scalar moments or by expanded parity products. | The parity cycle has opposite decisions and identical moments through its penultimate order. On expanders every binary product derivation of the charge contains a parity with exponential expanded cyclotomic support. Direct recovery and binary elimination do decide these cases. [Moments](../../branches/relative-cyclotomic-roots.md) · [Products and extraction](../../branches/cyclotomic-fourier-filters.md) |
| Apply unconditioned high-temperature access to arbitrary dense fixed boundary data at the same cost. | A physical spin at fixed additive precision already suffices for visible SAT under one pinned construction. An actual influence bound or small total bias allows approximation on different, explicitly recognized instances. [Pinned observable](../../branches/pinned-gibbs-clauses.md) |

## Iteration 24

| Proposed transfer | Evidence and remaining operation |
|---|---|
| Detect the exterior's hard representation by trying all ordinary Dehn fillings or completing their local schemes at all rational points. | A fixed nonexceptional extension field admits active peripheral images of rank two, so no primitive filling retains any of them. One fixed splice reads the count; its fixed chart still has to be located. [Slope and local-ring analysis](../../branches/slope-invisible-quotients.md) |
| Use the full relaxation by every redundant parity word, or represent the entire zero face by polynomially many linear or semidefinite constraints. | The relaxation value is always zero on a hard one-apex class. Some always-feasible zero faces project to grid correlation polytopes. One supplied secondary objective can still be tractable. [Cut obstruction](../../branches/walsh-code-polytope.md) · [Exact face lower bounds](../../branches/walsh-zero-face-lifts.md) |
| Remove local Pfaffian incompatibilities by per-edge gauges or by contracting arbitrarily long tree or cactus patches. | A single equality–exactly-one edge forbids simultaneous good gauges at both ends. Every mixed cubic cactus disk region has a rank-three contiguous cut. This leaves nonlocal decisions or reblockings with interacting cycles. [Gauges](../../branches/one-in-three-matchgate-gauges.md) · [Large patches](../../branches/cactus-tensor-ports.md) |

## Iteration 25

| Proposed transfer | Evidence and remaining operation |
|---|---|
| Combine negative raw EF/CP knot proofs with ordinary CE quotients to cover more sources. | For both explicit physical compilers every such raw certificate already gives a short ordinary CE quotient. A genuinely complementary certificate requires a stronger verifier or different proof interpretation. [Local and satellite transfers](../../branches/knot-proof-to-quotient.md) · [Whitehead charts](../../branches/raw-whitehead-refutations.md) |
| Descend through a small common field or estimate a generic circuit by taking its trace on one active primitive fiber. | The simultaneous primitive field degree is superpolynomial and any nonzero fiber-supported Hankel functional has at least this rank. Arbitrary circuit traces can be parity-hard. The true quotient's trace on a fiber can already be obtained without the witness circuit. [Degree and trace](../../branches/cyclic-quotient-descent.md) |
| Evaluate the zeta sign of a disjoint product by a generic polynomial-time mixed-Pfaffian coefficient algorithm. | A prescribed sparse graphic matrix can put all of a parity-SAT instance into the query. The input formula can be the same equality pattern at every size. Average binary sign density remains a different target. [Parsimonious construction](../../branches/equality-sign-queries.md) |
| Recover exact local marginal geometry from exact answers on all fully pinned products, or solve weighted Boolean flows by column rescaling to a network matrix. | Local cones at every grid witness require large LP and PSD lifts. Unsplittable columns scaled by two suffice for NP-hardness despite a unit spanning tree and an interior feasible point. [Tangents](../../branches/single-witness-tangent.md) · [Relative accuracy](../../branches/robust-walsh-tangent.md) · [Double arcs](../../branches/walsh-convex-flows.md) |

## Iteration 26

| Proposed transfer | Evidence and remaining operation |
|---|---|
| Prove an exact negative quotient large by observing finitely many low-order derivatives, or infer its complexity from arbitrary ordinary carries. | Every polynomial-order jet of an exactly divisible binomial numerator has a short circuit without the quotient. Symbolic Euclidean division can expose HC when the remainder is nonzero, even on disjoint two-tap factors. [Local extraction](../../branches/ordinary-quotient-jets.md) · [Single carry](../../branches/disjoint-crt-carries.md) |
| Expose every nonempty source by a few sparse cyclic addresses without using its syntax. | Monomial addresses are exact subcube-parity probes; exp(Ω(n)) total taps can be necessary even against a single unknown subcube. General short circuit weights escape this. Binary matrix-product probes exhibit a logarithmic width threshold. [Address dictionary](../../branches/cyclic-coefficient-probes.md) · [Probe width](../../branches/binary-probe-width.md) |
| Mix the physical named-probe model by exact updates that omit a fixed fraction of the source sites. | Some bounded-degree, constant-gap examples have exponentially small phase flow from constant-warm starts under all such invariant moves. The same examples admit polynomial cluster mixing. General exact global heat-bath sampling recovers the hard valid-word sampling task. [Flow comparison and exact sampling](../../branches/selector-block-mixing.md) |
| Obtain a fine numerical estimator merely from a supplied satisfying word or transfer polynomial matching optimization to arbitrary field-valued weights. | Planted width-three formulas can approach either extremal density under the ordinary uniform binary query law. Exact rational primitive minimization does extend beyond quadratic signs, but positive real inputs already encode SAT with O(n) taps. [Density amplification](../../branches/planted-sign-amplification.md) · [Rational versus real profiles](../../branches/primitive-ratio-laplacian.md) |

## Iteration 27

| Attempted implication | Exact obstruction and surviving question |
|---|---|
| Estimate every minor of an estimable equality resource by transporting its affine density algorithm. | Even one fixed nondecomposable resource is universal with these maps. Uniform estimation on succinct minor programs would collapse NP with a parity-P oracle to P. The ordinary affine estimate uses the geometry before arbitrary contractions. [Universal resource](../../branches/universal-exterior-resource.md) |
| Recover the SAT indicator from a polynomial family of bounded-order root observations, using derivatives to resolve scalar collisions. | Extra unused Boolean sites kill all the indicated nonzero scalar jets simultaneously on the actual first-prime compiler. Order nine on a different conductor can retain full information across all literal flips, with efficient flip search still unknown. [Mask theorem](../../branches/cube-root-word-masks.md) |
| Descend a short proof by reading a fixed scalar component at every gate. | Even normalized nonzero field values have parity-hard coordinates. Product-linear descent may expose formal HC in a syntactically irredundant proof of a trivial contradiction. A different refutation is short in this example. [Readout](../../branches/cyclotomic-field-tests.md) · [Proof example](../../branches/field-coefficients-in-refutations.md) |

## Iteration 28

| Attempt | Outcome and remaining obligation |
|---|---|
| Obtain the named spin gap solely from a phase-conditioned sampler that resamples all selectors and all physical spins. | This sampler exists at fixed positive bounded weights. An explicit start and a padded source still have an exponential barrier when a fixed fraction of the necessary source changes are omitted each step. [Dynamics](../../branches/selector-dynamics-after-collapse.md) · [Positive sampler](../../branches/positive-selector-polymers.md) |
| Obtain fine positive-model density estimates from access to affine-section decision, witnesses and exact samples. | Width-three DNF supports all these operations directly and can be exponentially close to the full cube, yet its fine sign density can decide arbitrary SAT. [Complementary holes](../../branches/affine-section-density-hardness.md) |
| Find short negative quotient circuits by a fast search for the best circuit, or amass easy per-point field inverses. | Even P=NP gives output-sensitive construction without establishing the required size bound. Generic inversion from one field element can require order k/log k gates at almost every point. A negative-specific subgeneric scalar bound would suffice. [Synthesis](../../branches/quotient-synthesis-at-one-point.md) |
| Evaluate all genuine cube-root slopes by treating the reciprocity tournament as arbitrary data and finding an easy parity formula. | The arbitrary tournament variant already contains directed Hamiltonian parity. Genuine prime realizability has polynomial-length witnesses, while the rigid first-prime sequence could retain extra structure. [Path reduction](../../branches/tournament-slope-paths.md) |

## Iteration 29

| Approach | Outcome |
|---|---|
| Estimate the named probability by looking at any neighborhood of bounded radius or by querying a sublinear number of clause signs. | Two sparse parity-code cosets give identical small-view distributions and opposite named probabilities on the positive ring. A global algebraic algorithm solves the source promise. [Ring distinction](../../branches/locally-indistinguishable-spin-rings.md) |
| Use only bounded-degree Frobenius equations in the scalar violation output to explain short negative quotients. | A read-twice implication chain has minimum tagged Frobenius weight linear in its length. A short independence-polynomial circuit yields the ordinary quotient directly. [Exact degree and circuit](../../branches/frobenius-image-quotients.md) |
| Expect low cut rank or a fixed collection of binary product charts whenever a paired truth tensor stays far from unbiased. | Two quaternary charts on a family of ordinary CNFs give persistent bias, with unbounded cut rank and no fixed binary chart cover. On bounded-width CNFs the demonstrated border-rank certificate does descend. [Counterexample](../../branches/extension-chart-bias.md) · [Width condition](../../branches/grassmann-border-charts.md) |
| Remove cover hardness by restricting to high-distance, alternating hyperbolic topology or providing a minimal splitting of the closed cover. | An actual finite-action-preserving plat replacement supplies all these restrictions while retaining the five-sheet decision. [Geometric transfer](../../branches/high-distance-cover-transfer.md) |

## Iteration 30

| Tested implication | Obstruction or correction |
|---|---|
| Combine all strong clause occurrences into a weak latent unary without changing the connective-constant theorem's link cost. | Every single binary star for penalty λ and width r requires the exact coefficient b given by OS-CLAUSE, even with optimized visible fields and arbitrary hidden alphabet. It tends to one with strong penalty. [Optimal star](../../branches/optimal-positive-clause-stars.md) |
| Recover zero-temperature SAT from inverse-polynomial relative precision on moderate temperatures or from low-order temperature derivatives. | A single cycle coupled to an arbitrary nonlinear payload makes the exact difference divisible by the product of every check's temperature deviation. Positivity bounds the relative signal uniformly even under payload pinning. [Explicit pair and exact physical lift](../../branches/temperature-curve-hiding.md) |
| Compute the full determinant matching interpolant in unit binary weights whenever its support gives short quotient proofs. | Some unit signatures generate parity-hard contractions. Nonzero local reweighting over four elements plus local inversion yields ordinary proofs anyway. [Weighted prefix method](../../branches/pfaffian-prefix-quotients.md) |
| Repeating higher bare-minor equations and two-sided linear symmetries suffices to find all useful cubic source groupings. | A field multiplication padding hides all pure minor linearizations up to any fixed order and kills named block symmetries while the source remains parsimoniously hard. Coordinate-weighted consequences need separate study. [Padding](../../branches/rank-one-intertwiner-groups.md) |

## Iteration 31

| Tested implication | Obstruction or correction |
|---|---|
| Drop hidden variables by parity summation when an existential projection contains a high-density configuration. | Even fibers can cancel completely. Keep all hidden sites, split separated literal tags, or use private fresh columns. For bijunctive bodies a single common hidden assignment per subcube gives a further pin/fusion transfer. [Separated and private fibers](../../branches/separated-grassmann-fibers.md) · [Sections](../../branches/semantic-subcube-lifting.md) |
| Use an arbitrary succinct description of the exception to a full parity class inside one tractable matching group. | Disjoint three-bit equalities in one exception impose consistency of all variable occurrences of cubic monotone exact-one SAT, even on a star of visible groups. Covering the hard hub by terms of disjoint two-bit factors costs exponentially many terms. [Hard succinct hub](../../branches/signed-dnf-parity-quotients.md) |
| Extend the success of coordinate-weighted cubic extraction into a bounded-degree refutation of all headed negatives. | A graph-functional pigeonhole block attached to arbitrary parsimonious input forces polynomial-calculus degree linear in the padded side on every negative and survives coordinate scrambling and head fixing. [Degree obstruction](../../branches/weighted-minor-extraction.md) |

## Iteration 32

| Tested implication | Obstruction or correction |
|---|---|
| A single outside completion of a maximal signed cube must simultaneously force all its pins. | Clause witnesses may ask for conflicting free-bit values. Individual forcing probability suffices, combined with a common bounded chart span and intersection of all compatible prototypes. [Signed proof](../../branches/fixed-width-sign-inverse.md) |
| A polynomial decision tree for the identically false source is a short resolution proof from the printed CNF. | A negative leaf establishes the computed value; finding a falsified original clause on every word of that leaf is a distinct search relation. [Exact tree and limits](../../branches/cube-cover-synthesis.md) |
| Feasible nontrivial connected covers, an integer solution with one negative coordinate, or a packing one triple short identifies feasible cubic exact-cover instances. | NP-hardness survives all these promises even at logarithmic incidence girth. Every perfect packing can be required to discard all but $`N^{\delta}`$ of the supplied triples. [Reduction](../../branches/one-defect-exact-covers.md) · [Ring amplification](../../branches/three-hole-augmentations.md) |

## Iteration 33

| Tested implication | Obstruction or correction |
|---|---|
| Pinned feasibility automatically solves the search for one particular free coordinate of a maximal cube. | Even one selector can make that query NP-complete. A different positive/negative-leaf learning procedure bypasses it for the actual inverse task. [Selector boundary](../../branches/selector-cube-feasibility.md) · [Alternative constructor](../../branches/pin-only-cube-synthesis.md) |
| A canonical disjoint low-density violation partition suffices for all negative exact-cover sources. | Hitting-hard negatives force a saturated region in every such polynomially printed fixed-width partition; odd selectors can behave differently. [Search obstruction](../../branches/saturation-and-clause-search.md) |
| An exact affine solution, all positive graph lifts and high local moments resolve a prescribed one-third direction in the packing hull. | The one-third question is NP-complete with these witnesses, and actual first moments at that point survive nearly full SOS degree on negatives. Half-integral perfect endpoints already have an exact theta test. [Specified ray](../../branches/uniform-thirds-packing.md) |
| Padding can always be removed by constructing a small algebra supporting all compiler roots simultaneously. | The required dimension is at least the actual relative index; this can jump stretched-exponentially under constant-factor padding. A proof-specific route is still open. [Relative orders](../../branches/relative-quotient-padding.md) |

## Iteration 34

| Tested implication | Obstruction or replacement |
|---|---|
| A known perfect cover close to a second color class can be kept in a uniform three-decomposition. | On the one-overlap prism both supplied classes fail the polynomial fixed-class completion test, even on positive instances admitting three other classes. [Obstruction](../../branches/one-overlap-packing.md) |
| One extra field bit repairs the supplied near flow wherever the critical exponent is at most three. | The three zero slacks form a dependent triple; no single additional bit can make them all nonzero. Two extra bits suffice for that prescribed projection. [Critical exponent](../../branches/three-zero-flows.md) |
| An odd subcube selector necessarily bypasses the prior disjoint Hitting obstruction. | Formal completion converts every such certificate to PCR; mod-three contradictions retain exponential lower bounds over characteristic two after the uniform-third compiler. [Odd proofs](../../branches/odd-hitting-side-terms.md) |
| The hard near coloring can be fixed by a sequence of ordinary Kempe switches. | Even before imposing the defective edge every proper coloring can have only global palette permutations in its Kempe class. [Frozen prism](../../branches/square-homology-coloring.md) |

## Iteration 35

| Tested implication | Obstruction or replacement |
|---|---|
| A displayed positive mixture or a five-term signed mixture makes compressing its true perfect packings easy. | The Kneser lift requires logarithmically many positive atoms on negatives versus three on positives, even at fixed error. Pointwise rounding of the supplied masks fails on positives. [Support theorem](../../branches/sparse-uniform-packings.md) |
| The constant-error perfect-mixture obstruction extends to incomplete packings. | A random separating layer and a bounded local marginal LP give a deterministic fixed-error estimate. At high girth three local color classes suffice inside each shell. [Local patch](../../branches/localizing-incomplete-packings.md) |
| Tractable satisfiability and pinning of a physical implication body suffice to estimate its marginal. | Two nearby controlled edges implement a soft cut; every printed implication admits both uniform words, while fine marginal estimation is NP-hard. [Pair gadget](../../branches/short-implication-spin-blocks.md) |
| General affine factors can replace separated literal dictionaries without changing the proof-side synthesis cost. | Even one product of bounded shared-scope affine factors encodes IPS over the eight-element field. The separated case admits a prefix-space circuit. [Proof boundary](../../branches/local-dictionary-side-terms.md) |

## Iteration 36

| Tested implication | Obstruction or replacement |
|---|---|
| Positive uniform membership with a short rational certificate bounds its equal-weight realization by a small number. | A Walsh address circuit forces the sharp general scale $`2^{\Theta(N\log N)}`$ even with bounded source degree and well-distributed supplied atom masses. [Walsh construction](../../branches/walsh-packing-denominators.md) |
| Computing the eventual replication period decides a specified binary target, or vice versa with one query. | Arbitrary binary coin monoids occur at bounded pathwidth, where a constructive large-target threshold and gcd are in P but a specified target is NP-complete. [Period distinction](../../branches/packing-replication-semigroups.md) |
| Substitution of a canonical multilinear form is harmless on any one coefficient of an easy affine-product proof. | Boolean gradients can force that coefficient slice to encode Hamiltonian cycle after normalization, while the unrestricted certificate remains small. [Normalization obstruction](../../branches/affine-product-side-search.md) |
| A small precompiled table suffices to infer all periodic costs of arbitrary marginal constraints. | A single source can encode the costs of every NP-verifiable word, with exact minimum recovering an adaptive oracle transcript. [Witness-cost compiler](../../branches/witness-generated-replication.md) |

## Iteration 37

| Tested implication | Obstruction or replacement |
|---|---|
| Satisfying all high-order local quotient tests over small fields forces an ordinary polynomial quotient. | One circuit passes arbitrary finite jets over every field below the obstruction degree. The first obstructing field depends on the printed order; the least fixed substitution for all assignments costs another factor $2^n$. [Finite-ring calculation](../../branches/finite-ring-quotient-jets.md) |
| Cheap pointwise arithmetic with unlimited Frobenius shifts is an ordinary quotient certificate. | Inversion alone reaches the usual worst-case pointwise arithmetic scale with ordinary gates; a logarithmic tagged program can instead spend a linear total shift length. [Exact scales](../../branches/finite-field-quotient-complexity.md) |
| A known exact quotient becomes easy to update after the smallest possible raw coefficient perturbation. | Two flipped coefficients suffice for general source synthesis, even if two related queries share their easy certificate and all coordinate primes. [Proof transfer](../../branches/two-tap-quotient-updates.md) |
