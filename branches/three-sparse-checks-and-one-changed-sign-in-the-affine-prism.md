# Three checks per coordinate and one changed sign in an affine prism

**The full private disclosure problem retains its ordinary SAT equivalences with exactly three ones in every row and every column of the binary matrix, one nonzero offset bit and delay exactly one eighth of the file.** If either maximum degree is at most two, the required phase has a deterministic polynomial-time reader. In the column case a single graph search suffices for the marked bit.

## Operation and scope

Write \(M\) for the public binary check matrix with \(N\) columns. Mark column \(p\). A file of class \(h\) is
\[
                     w=M^\top x + h\,{\bf e}_p
\]
for an independent uniform row seed \(x\). Holding the seed fixed and changing class flips just one comparison sign. That sign alone is fair in the regular case. Put
\[
       d_p=\min\{|z|:Mz=0,\ z_p=1\}.
\]
Require a nonempty minimum with \(d_p>2t\). This protects one bit. Unmarked differences of weight two are possible in the construction.

As in the [private-circuit reduction](what-it-costs-to-switch-an-affine-prism-file-in-private.md), one common initialization and prefix answer up to \(t\) coherent XOR calls before an external classical \(h\) is supplied. Each continuation must agree with sampling the appropriate file once at the start. The lower direction needs only the continuation that reads the whole file in order, retaining the earlier caller state. Bound the half trace norm error of this entire interaction for each caller, including a reference, and each class. Use explicit uniform circuits with known descriptions, purifiable work and controlled inverses. Use the parent's exact gate convention for both the compiler and the ordinary quantum language. All generators and computations have polynomial clocks even outside their promised inputs. No distance certificate is provided.

For the indicated regular matrices, even at \(t=N/8\), we have the following equivalences.

| Uniform polynomial operation | Ordinary assertion |
|---|---|
| Given also \(s=Me,\ |e|\le t\), deterministically compute \(e_p\) | \(\mathsf P=\mathsf{NP}\) |
| Generate exact private circuits | \(\mathrm{SAT}\in\mathsf{EQP}\) |
| Generate private circuits at full error at most \(1/10\) | \(\mathrm{SAT}\in\mathsf{BQP}\) |

Sufficiency supplies arbitrary continuations. [A known caller that can be reversed](simulating-a-written-caller-of-interleaved-affine-prism-files.md) is a different input operation. So is access to an externally supplied irreversible channel. Under the **external premise** \(\mathsf P=\mathsf{BQP}\), producing the regular bounded-error circuits would give \(\mathsf P=\mathsf{NP}\). Existence of efficient circuits for this family is still open.

## What we grant

1. The [third-order construction](protecting-a-forced-prism-sign-with-three-tensor-indices.md), signed 07c55192, uses the compatible binary label blocks of 2a44aef7 and the finite-field encoder from [Kudria and Luo, arXiv:2611.09497v2, §§5–6, preprint](https://arxiv.org/pdf/2611.09497v2#page=19). We use its protected-offset estimate, not a promise of a unique satisfying assignment.
2. Check splitting, replication and pairing two graphs are established techniques. See [Jia, Peng, Liu, Wang and Yan, arXiv:2606.23161v3, Theorem 18, preprint](https://arxiv.org/pdf/2606.23161v3#page=15) for minimum distance on regular graphs, and [Battaglioni and Marinelli, arXiv:2611.22617v1, preprint](https://arxiv.org/abs/2611.22617v1) for covering radius, including a degree-two boundary. Here both the syndrome of a *real selection* and the marked differences in the *zero syndrome* must be controlled relative to the **final** length. Short unmarked words are harmless. A different syndrome quantifier or an adjustable weight cutoff would leave this comparison open.
3. The [common-prefix sign test](protecting-a-forced-prism-sign-with-three-tensor-indices.md#recovering-one-sign) extracts a single phase by reversing two disclosures. We account for it below. A deterministic phase reader is already sufficient to implement the exact switch.

## The two source bounds

Take a residual Boolean circuit and a designated input. The cubic construction gives an explicit \(H\) with \(B=Q^6\) columns, a syndrome \(\sigma\), and a linear functional \(y\). We choose \(Q\) the least power of **four** at least \(64L\) for \(L\) local labels. This changes the upper bound on \(Q\) to \(256L\). The encoder length is \(Q^2\), \(U=Q^2/2\), \(b=U^3=B/8\). Its nonzero word weights lie between \(\delta=63U/64\) and \(U\), since each nonroot polynomial evaluation activates exactly half of the binary linear forms. Neither the lower bound on the field size nor the proof of the cubic estimate changes.

The image of the constrained cubic tensor space is cut out by homogeneous checks. Append the total block-sum functional with right hand side one. Its two variable diagonal entries sum to that functional. The offset \(y\) reads the diagonal for input value one.

* A satisfying selection gives \(He=\sigma,\ |e|\le b\), with \(y\cdot e\) equal to its chosen bit.
* If the bit is forced, any \(Hz=0,\ y\cdot z=1\) decodes to a tensor active on an absent label. Its weight satisfies
  \[
              |z|\ge (9/4)(63/64)^3 b > (17/8)b.             \tag{1}
  \]
  The first inequality uses both the count of active contractions and the rank-two bound in each such contraction. The strict surplus over \(2b\) pays for every new coordinate.

The [independent activation check](why-an-absent-prism-label-stays-active-after-contraction.md) verifies the two-column alternatives in Lean. Its asymmetric example shows why the symmetry across the contracted slot is needed.

Both fibers lie in the image of the tensor encoder. A flexible bit gives two small words with opposite answers. Their difference violates the local promise. Either answer is safe then. If the linear system is inconsistent, no selection exists. Eliminate redundant rows, retaining the syndrome, so there are \(r\le B\) nonempty checks. If \(y\) belongs to the row space, elimination already answers on every reachable syndrome, and we may skip the circuit. The constructions below also apply to nonzero in-span offsets for testing.

## First make both degrees at most three

[Explicit compiler](../experiments/three_sparse_checks_for_affine_prism_disclosure.py), signed 67a07301. Append an output variable \(p\) and equation \(p+y\cdot e=0\). Use \(p\) as the sole offset in the new file. Split a check on \(j>3\) distinct coordinates into ternary checks by storing successive prefix parities. Use \(j-3\) new variables, attaching the old right hand side only to the last check. Given the old word all these variables are unique. Conversely the chain forces the original equation. Let \(A\) be one for the marker plus all these running parities, and let \(d\) be the largest occurrence count of an original coordinate including the offset equation.

Give every original coordinate
\[
                R=\max\{d,16+\lceil128 A/B\rceil\}
\]
copies. Route each incidence to a separate copy and equate consecutive copies by binary rows. Every variable occurs at most three times, and the first copy of each original has at least one spare incidence. The marker has degree one. The resulting **core** has \(n=RB+A\) columns and \(m=n-B+r\) rows. There are no zero rows. Projecting any solution recovers an old solution with the same offset value. A lift of a word of weight \(v\) has weight in \([Rv,Rv+A]\).

For the degree-at-most-three version pad by \(B+7A\) separate zero variables, each pinned by a unary check. The length is \(N_0=RB+8A+B\), allowing \(t_0=N_0/8=Rb+A+b\). Every real selection fits. Since \(RB\ge128(A+b)\), we have \(2(A+b)\le Rb/8\). By (1) every odd zero-syndrome lift costs strictly more than \(2t_0\). This version also preserves a syndrome with just one nonzero check when the last functional is independent.

## Exact degree three

### Filling missing incidences

Use two copies of the **unpadded** core. Give every short row a fresh zero coordinate at each vacancy. For every missing incidence at column \(j\), add a row on \(j\), its twin in the other core and one fresh zero coordinate. If \(E_0\) is the number of incidences of the core, these operations need
\[
             2(3m-E_0)+(3n-E_0)=3g,\qquad g=2m+n-E_0
\]
zero coordinates. For each three required zeros \(a,b,c\), add two more variables \(u,v\) and the four homogeneous ternary checks
\[
                a+u+v,\quad b+u+v,\quad c+u+v,\quad a+b+c .
\]
Each expression must vanish. They force \(a=b=c=0\), \(u=v\). Each of the five columns now has degree three. Choosing \(u=v=0\) costs nothing. A different choice only adds weight. In particular this construction need not preserve global distance.

Use the old syndrome in both cores, and zero in all new checks. Mark **only** \(p\) in the first copy. The two marker bits are equal by their missing-incidence checks. In the kernel the first marked bit being one already forces a protected difference in each copy.

There is a direct comparison for an arbitrary old system with (1), even without extra structure. This paired matrix has \(2n+5g\) columns. Write \(F\) for the original number of incidences in \(H\). Then \(E_0=2(R-1)B+F+|y|+1+2(A-1)\), so \(g=n+2r-F-|y|+1\le n+B\). Pad to length \(7N_0\) by a disjoint circulant, each row using its column and the next two cyclically. The padding size is at least \(2B+49A\), so all three entries are distinct. Both degrees are exactly three. With \(t=2t_0\) the delay fraction is \(1/28\). A lift uses two identical core words and zero elsewhere. The two protected differences together cost strictly more than \(2t\).

### Recovering the entire one-eighth delay

[Full-density implementation](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py), signed 59c6a574. The tensor code has public groups of three coordinates that add to zero **for both source fibers**. In the first encoder mode, fix a field evaluation and fix the other two encoded indices. On the binary linear forms in that mode use the order-three linear transformation
\[
                       (s,t)\longmapsto(t,s+t)
\]
on successive bit pairs. The bit dimension is even by our choice of \(Q\). Only the zero form is fixed. Every nonzero orbit consists of three forms summing to zero, so the same holds for the three encoded bits. The omitted zero forms vanish identically. Write \(u_0\) for the number of triples, with \(3u_0\le B\). This grouping is available without any solution or syndrome representative.

For a triple \(x,y',z\), use \(k\ge2\) layers of three new variables \(a_i,b_i,c_i\). Impose
\[
 \begin{array}{ll}
 a_i+b_i+c_i=0 & (0\le i<k),\\
 a_{i+1}+b_i+c_i=0,\quad a_i+b_{i+1}+c_i=0 & (0\le i<k-1).
 \end{array}
\]
Subtracting the first equation forces equality of successive \(a\)'s and \(b\)'s, then of successive \(c\)'s. Conversely any repeated zero-sum triple works. The free incidences are one at each end of \(a\) and \(b\), and two at \(c_{k-1}\). Every other incidence is filled. The use of an unbounded chain here preserves the weight of each original bit exactly \(k\) times inside an exactly regular matrix.

For each of the three signals replace one twin tie on its first core copy by **two** ties, one from each core to its prescribed endpoint. Each tie uses its own zero coordinate. The constant chain forces the previous twin relation. Each triple costs three extra zero coordinates, hence one more five-column group. The number of columns outside the long chains before final padding is
\[
                     D=2n+5(g+u_0).
\]
Choose \(k=\max(2,\lceil128D/B\rceil)\). Pad by a degree-three circulant of length \(k(B-3u_0)+7D\), so the final length and delay are
\[
                N=kB+8D,\qquad t=N/8=kb+D.
\]
All checks have degree three, each column occurs three times and the square matrix has exactly \(3N\) incidences. The two copied cores need \(2m\) rows. The ties take \(3n-E_0+3u_0\) rows, the zero groups \(4(g+u_0)\), and the chains \((3k-2)u_0\). This sums to \(D+3ku_0\) before the circulant. The marker remains a single coordinate.

For each old solution in either fiber, lift it into both cores, repeat every triple, and use zero on all spare and padding variables. Its chain weight is exactly \(k|e|\). Thus a real choice fits since the other positions cost at most \(D\). Conversely project a putative marked kernel word onto the original variables of the first core. This gives a word \(z\) with \(Hz=0\) and \(y\cdot z=1\). The chains are forced to be its triples. There is no weight hidden in omitted positions of \(z\), because the homogeneous image also uses the same code. At a forced bit the weight is at least
\[
                  k|z|>(17/8)kb\ \ge\ 2(kb+D)=2t.
\]
Here \(kb\ge16D\). This proves the promised strict distance after all changes of length.

In both constructions the marked coordinate belongs to the final row space as a unit functional exactly when \(y\) belonged to the original row space. Indeed projection preserves marked kernel values and every original kernel word lifts. The degree-three construction allows dependent rows, repeated columns, short cycles and disjoint padding. Neither connectedness nor generator rank is a promise. All constructions are polynomial. The original dense array has \(O(B^2)\) entries. The core, \(D\) and \(N\) are \(O(B^2)\). Generating a sparse list takes polynomial time, including the grouping and empty positions. Even a dense final table is \(O(B^4)\) bits.

## Rounding the delay on the final length

The one-eighth construction uses fixed simple constants. The same comparison allows **any fixed rational** \(0<\rho=a/d<9/64\). This is an arithmetic corollary about the permitted delay. No optimality of this endpoint is asserted.

Put \(u=\max(1,8\rho)\). Choose a fixed \(c\ge64\) with \(\lambda=(9/4)(1-1/c)^3>2u\), and choose the least power of four \(Q\ge cL\) before constructing the code. This replaces the lower bound in (1) by \(\lambda b\) by the same two contraction counts. After computing the actual core and \(D\), take
\[
 k=\max\left(2,1+\left\lfloor
 \frac{2uD+2a}{(\lambda-2u)b}
 \right\rfloor\right),\qquad
 j=\left\lceil\frac{u(kb+D)}a\right\rceil,\qquad N=dj,\qquad t=aj.
\]
Since \(N\ge8(kb+D)\), the final circulant has room. We have \(kb+D\le t<u(kb+D)+a\) and \(2t<\lambda kb\), giving both weight implications. In particular the total size is polynomial for every fixed rate. At \(9/64\) the required strict surplus over \(2u\) disappears even in the limit of the displayed constant. An [integer replay](../experiments/check_the_delay_fraction_on_regular_ternary_wires.py) checked 8,415 rate and dimension combinations, including all positive reduced fractions below the bound with denominator at most 256 at three dimensions. It tests the final index arithmetic, without asserting that every test pair of dimensions is realized by the tensor encoder.

## From the sparse interface back to ordinary SAT

Use the circuit-construction promise only at forced steps after the row-space bypass. In a mathematical comparison superpose the idle caller and the history for a small representative \(e'\) of the requested new syndrome \(s\). The identical prefix for either class produces vectors \(\phi_0,\phi_{e'}\). For each class \(h\), use the written disclosure \(V_h\), recompute a solving seed \(x'\) from \(M^\top x'=w+h{\bf e}_p\) by elimination and apply the phase \((-1)^{s\cdot x'}\). Undo the solving scratch and disclosure, giving \(U_h\). This phase is independent of seed choice on the range. Handle invalid labels by a fixed reversible default. Classical elimination and its reversible implementation cost polynomially many gates. Reading the ordered suffix costs \(N\) replies plus their address generation. There is no invocation of an unknown inverse.

The product of the caller's interference sign and the seed phase has ideal value \((-1)^{h e'_p}\). At error \(\epsilon\) the projection of each \((-1)^{h e'_p}U_h\phi_0\) on the same counterfactual vector \(\phi_{e'}\) has real part at least \(1-2\epsilon\). Their average has squared norm at least \((1-2\epsilon)^2\). Thus actually running **only the idle prefix** and interfering the two \(U_h\)'s returns the bit with probability at least \(0.64\) for \(\epsilon=1/10\). Exact circuits give certainty. The same reduction can use a deterministic promised phase reader directly.

On an arbitrary SAT formula fix variables successively and rebuild the residual circuit. Forced choices preserve extendibility except with the per-step error. Any answer preserves it at a flexible bit even when the two actual short lifts invalidate the promise. Run the clocked circuit also on such inputs, replacing malformed descriptions by fixed defaults. For \(v\) variables take \(O(\log(2+v))\) independent repetitions at each step and majority to make the union of first-error probabilities at most \(1/4\). Verify the final word against the original clauses. Unsatisfiable inputs always reject. Only the bounded-error computation needs amplification.

Conversely the predicate “there is a word of weight at most \(t\) with syndrome \(s\) and marked bit one” has a polynomial SAT instance. On the reached syndromes its answer is the promised phase. The private Fourier register accumulates the syndrome by adding the requested sparse column on each active call. A scan of the explicit table and address comparison takes polynomial time per call, and the final affine file can be computed in \(O(N)\) XORs in the regular case. Compute the phase bit, phase, and uncompute it. With an exact SAT circuit this is exact. With a BQP SAT circuit first reduce its error to \(1/400\) or below. The vector error is at most twice the square root of this number, also on superpositions by keeping the syndrome as an orthogonal control. The subsequent seed Walsh transform, disclosure and any continuation preserve the error bound.

## Why one smaller degree is different

With row weight at most two, equations on two coordinates fix their relative values along each component. Unary rows anchor components. Propagate a root value and choose the lighter orientation of every unanchored component. This computes a minimum-weight representative on every attainable syndrome, so any protected bit can be read, including linear functionals with many nonzeros.

With column weight at most two and **one marked coordinate**, make each two-entry column an edge between its checks. Give a one-entry column a second endpoint at an extra vertex whose syndrome is the XOR of all the others. Ignore empty columns. A marked empty column is invalid for \(t>0\). For \(t=0\) answer zero. The kernel consists of even subgraphs. Delete the marked edge. Its endpoints are now at distance at least \(2t\) or disconnected, since a shorter path would make a cycle of length at most \(2t\) containing it. Conversely such a short odd kernel word contains such a cycle.

Root a breadth-first search at one endpoint. Take the \(2t\) balls of radii \(0,\dots,2t-1\). The original marked edge crosses every cut, and each other edge crosses at most one. XOR of the syndromes inside a ball gives the parity on its cut. If the marked bit is zero, at most \(t\) cuts report one. If it is one, at most \(t-1\) other edges can disagree so at least \(t+1\) cuts report one. Return **strict majority**. This needs a single traversal and a prefix XOR on distance layers, linear in the explicit graph and \(t\) on a word RAM. After the public search the circuit uses fixed XOR lists and a counter. No matching computation is necessary for this observable. Both degree-two readers extend to the exact private circuit by the preceding phase construction.

## Reproducible checks

The Python replays below take no arguments. The last uses the same numbered-host dependencies as the private affine test, the other arithmetic controls use standard Python.

* [Graph cuts](../experiments/check_shell_votes_on_a_single_affine_prism_edge.py), 67a07301. Enumerating every ordered four-column matrix of column weight at most two on three checks, all marked positions and budgets one and two gave 8,640 protected parameter sets and rejected the other 10,568. All 63,936 short histories agreed, including 8,928 ties. The odd cycles of lengths \(2t+1\) for \(1\le t\le9\) gave another 349,524 histories. All 66,196 ties meant zero. All 59,279 instances at the least positive vote meant one. Each even cycle of length \(2t\) supplies two conflicting histories with equal syndrome.
* [Variable copies and regular ties](../experiments/check_uniform_repetition_and_ternary_prism_offsets.py), 5c142d46. With two binary blocks the equal-sum relation determines one label coordinate from the other three. Project to these three bits before applying all eight binary linear forms in each mode. The 15 nonempty pair relations gave six forced and nine flexible choices, checking 160 lifted words over the two layouts. At one forced target outside the row-space shortcut, the \(1/28\) layout had size 16,184 and \(t=578\). The two short words cost 550 and 544. The shortest nonzero lifted difference with unchanged marked bit cost 1,094, and the shortest marked difference cost 1,226. The extra zero groups also give unmarked differences of weight two. Both marked orientations passed independent full matrix rank checks.
* [Regular amplification](../experiments/check_marked_phases_after_regular_ternary_amplification.py), 59c6a574. All 37,440 assignments on chains of length two through five, the seven rank comparisons through length eight, all 32 local zero-group assignments and all 1,024 first-mode triples at \(Q=4\) passed. For three one-block cubic controls use all four binary forms in each mode. For two further controls the original syndrome has words of weights 8, 8 and 10 on disjoint supports, with only the last giving the opposite marked value. The first two words already give a short unmarked difference. The kernel contains a marked difference of weight 18, ruling out the row-space bypass. Zero-sum triples are supplied by placing each pair of active bits next to a zero. These are direct tests of the compiler's algebraic premises on small binary codes. The field-size theorem uses a larger encoder.

For these five controls the replay visits every check, counts each column, and passes every lifted source word through the printed rows. It also computes the two actual files from the same pseudorandom seed and checks their characters. Projection forces each core and each chain given the old word. Hence the minimum over the marked kernel is attained by setting every free zero-group pair and padding bit to zero and minimizing over the enumerated old kernel.

| Regular control | \(N\) | \(t=N/8\) | Answers within budget | Least marked kernel weight |
|---|---:|---:|---|---:|
| Cubic zero | 1,147,296 | 143,412 | 0 | none |
| Cubic one | 1,147,296 | 143,412 | 1 | none |
| Both labels | 1,141,176 | 142,647 | 0 and 1 | 235,454 |
| Forced zero, no elimination | 1,133,696 | 141,712 | 0 | 300,746 |
| Forced one, no elimination | 1,133,016 | 141,627 | 1 | 300,566 |

The first two are direct row-space cases. The third intentionally violates the promise. For the fourth the two true representative costs are both 133,664, and the other singleton costs 167,082. For the fifth the two true costs are both 133,586 and the opposite singleton costs 166,980.

[Lean 4.19.0](../lean/SparsePrismWeights.lean), b661f196 and c1c2d797, checks the five-variable zero group, the ternary chain equations and exact replicated weight, incidence balance, and the strict delay budget conditional on the cubic slice counts and the displayed lift inequalities. It also checks the shell decision on arbitrary lists of selected endpoints with adjacent capped distances, charging the marked endpoints at zero and \(2t\). The distance premise comes from the graph proof above. Neither matrix generation nor quantum circuit synthesis is formalized here. From lean/ use `lean --trust=0 -DwarningAsError=true SparsePrismWeights.lean`. For the 13 axiom reports in namespace SparsePrismWeights, `taps` and `same` use `propext`. The five declarations `chain`, `amplified`, `cubic_slack`, `marked_vote` and `start` use `propext` and `Quot.sound`. The six declarations `incidence`, `budget`, `once`, `toggle`, `cutTally` and `shell_read` also use `Classical.choice`.

## One physical comparison on each layout

[The numbered replay](../experiments/check_one_changed_comparison_on_a_regular_affine_prism.py), 2395ded9, uses a separate small promised regular instance. With low-order bit first the row masks are
\[
               37,\ 26,\ 21,\ 42,\ 208,\ 224,\ 73,\ 134 .
\]
All degrees are three. Mark bit zero. The nonzero kernel masks are 15, 197 and 202. Thus \(d_p=4\), \(N=8\) and \(t=1\). Masks 3 and 12 disagree at the next call. The [numbered prism](what-it-costs-to-switch-an-affine-prism-file-in-private.md#paying-for-the-original-numbered-signs) takes the XOR of the first four signs and echoes the rest. The probe therefore reads \(h\) because mask 15 belongs to the kernel.

On each layout the checker rebuilds all 128 files from the measured comparison fields at indices \(780+90i\), \(0\le i<8\), and verifies each against a direct clause program. All 256 seed inputs are retained, including aliases. At each of the nine legal syndromes, read a solving seed from the disclosed file and kick its character back through the inverse Walsh transform and the class phase. All 4,608 integer amplitude entries per layout agree with the required signed basis vectors. This tests the exact Fourier implementation on that instance.

Layout seeds 82300 and 82301, pin seed 1192, file seed 109 and draw seeds \(1246+h\) give masks 179 and 178. At fixed seed **only index 780** changes. The comparison is a measured input field shared by many microscopic clauses. Both probes and every sign and pin were checked on both the raw and the repaired words. There are 532 spins, repetition 1,095 and 2,040,486 pivots. The replay evaluates the short literal stream with [exact repeated-bank multiplicities](how-far-a-delayed-prism-reader-can-go-before-revealing-the-file.md#the-same-experiments-on-the-measured-signs). This gives the full clause price without allocating billions of rows.

| Layout | Clauses | Class | Raw loss | Repaired loss |
|---|---:|---:|---:|---:|
| Bare | 1,163,077,020 | 0 | 5,520,027 | 380,097 |
| Bare | 1,163,077,020 | 1 | 5,550,687 | 381,192 |
| Decorated | 1,530,364,500 | 0 | 5,758,685 | 339,530 |
| Decorated | 1,530,364,500 | 1 | 5,745,545 | 340,625 |

Against the strict threshold 5,738,866.875 the two raw bare words and all four repaired words pass. The two raw decorated words fail. Repair preserves the program and changes the output law. The finite replay illustrates observation of the marked sign and does not supply a general private compiler.
