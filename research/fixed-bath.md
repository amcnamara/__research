# A verifier at one temperature

Give a satisfied local check weight 1 and a failed check weight 1/2. Keep these weights fixed for every verifier and input. A square-lattice apparatus with those microscopic weights can encode the entire number of accepting certificates in the probability that one boundary spin is on. Two instances whose answers an ordinary machine distinguishes in one transition can require billions of independent observations of that spin. [Apparatus and meter](../PhysicalPnp/FixedBathApparatus.lean) · [One-transition control](../PhysicalPnp/FirstSymbolControl.lean)

## How chain length replaces a temperature setting

An equality bond charges one unit when its endpoints disagree. Put $n$ internal spins on a path with two fixed endpoints. Let $A$ and $B$ be the sums of the microscopic weights with agreeing and disagreeing endpoints, respectively. Summing over the spins gives $A+B=(3/2)^{n+1}$ and $A-B=(1/2)^{n+1}$. The ratio is therefore

$$
\frac BA=\frac{3^{n+1}-1}{3^{n+1}+1}=\frac{q-1}{q},
\qquad q=\frac{3^{n+1}+1}{2}.
$$

For one internal spin the two weights are $5/4$ and $1$. For any logical check, connect one end of a private path to the Boolean value “this check failed” and fix the other end to zero. Summing over all its interior bits contributes a common factor $A$ and leaves a factor $(q-1)/q$ precisely on a failure. Multiplication over independent paths gives the same common factor in both positions of the readout spin. It cancels when the population is normalized. [Exact endpoint weights](../PhysicalPnp/FixedBathWire.lean) · [Sum over all auxiliary configurations](../PhysicalPnp/ChainDecoration.lean)

The logical verifier has exactly one zero-energy configuration when the readout spin is off and one per accepting certificate when it is on. For $C$ logical checks, multiply each logical sector sum by $q^C$. Each excited configuration contributes a multiple of $q-1$, while a zero-energy configuration contributes one modulo $q-1$. In particular the off-sector sum is invertible modulo $q-1$. Reduce the measured odds $u/(1-u)$ to a fraction, multiply its numerator by the modular inverse of its denominator, and take the remainder. This recovers the witness count if $q-1$ is sufficiently large. With witnesses of length at most $w$, the construction uses $n=\max(w+1,\lceil\log_2(2C)\rceil)$, taking the ceiling logarithm of zero to be zero. This also gives $q\ge 2C$. [Fixed-temperature readout and calibration](../PhysicalPnp/FixedBathVerifier.lean) · [Modular arithmetic after fraction reduction](../PhysicalPnp/ReferenceReadout.lean)

## The physical rectangle and the reading

The grid grows horizontally by a factor of $n+1$. On horizontal wires the auxiliary spins lie between the original endpoints. Vertical wires share a column with the first bit of a private path. Their remaining bits run horizontally on separate tracks. A local gate can compare a Boolean function of three inputs with the first auxiliary bit, which uses four spins. Every elementary penalty takes the value zero or one and depends on spins within one square or two neighboring squares. The observed boundary spin touches a single ordinary two-spin bond. All configurations, including those with broken wires, participate in the energy-preserving bijection. [Layout, bond supports and reference-spin degree](../PhysicalPnp/DecoratedLayout.lean)

A site holds at most twelve Boolean spins. With the public layout fixed, the number of possible records in any finite three-dimensional surrounding region $R$ obeys $\log N(R)\le |\partial R|a/(4\ell_P^2)$ as soon as the face area $a$ is at least $2\ell_P^2\log 4096$. The plane intersects each occupied column in at most one variable site. Every such column accounts for two exposed faces of $R$. This is a lattice model with an assumed entropy budget. The theorem covers disconnected regions as well. [Entropy bound for actual microscopic records](../PhysicalPnp/FixedBathApparatus.lean) · [The two-face count](../PhysicalPnp/PlanarCapacity.lean)

Let $L$ count the microscopic spin bits plus the elementary checks. At the nominal bath setting the population’s reduced denominator is at most $2^L$. An integer reading with $h=2L+3$ fractional binary places and error at most $2^{-h}$ recovers the exact count by continued fractions followed by modular arithmetic. Both $L$ and the rectangle area obey explicit polynomial bounds in the original verifier input length. The construction supplies a computable layout. Its running time as a native single-tape transducer is a separate open bound. [Denominator and polynomial resource bounds](../PhysicalPnp/FixedBathVerifier.lean) · [Physical meter theorem](../PhysicalPnp/FixedBathApparatus.lean) · [Continued-fraction decoder](rational-reconstruction.md)

## Preparing a configuration

There is an exact sampler that uses the structure of the paths. First draw the logical spins with their effective weights. At this calibration a uniform proposal of logical spins accepts with probability at least one half. Given those spins, draw each private path separately. At each link two of three equally likely tickets keep the spin fixed and one flips it. Condition on the prescribed final spin. The chance of reaching it lies between one third and two thirds for any path length and endpoints. The resulting microscopic configuration has exactly the joint Gibbs distribution. [Ternary walk](../PhysicalPnp/FixedBathSampler.lean) · [Composition and retry bounds](../PhysicalPnp/DecoratedSampling.lean)

The expected number of proposal stages is bounded by $2+3C$, with each path proposal taking $n+1$ elementary moves. Proposing the entire microscopic configuration uniformly and accepting it with probability $2^{-E}$ has acceptance at most $(3/4)^{nC}$. A direct check on always-satisfied logical factors with two internal spins gives exactly $(7/16)^C$. These costs describe explicit sampling algorithms with known settings. Equilibration time for a material would require a model of its dynamics. [Flat proposals and conditional proposals](../PhysicalPnp/DecoratedSampling.lean)

The tickets can be generated from fair binary digits. Draw a binary block long enough to represent $M-1$, and redraw it if its value is at least $M$. The conditional output is uniform, and each block succeeds with probability at least one half. A logical ticket has $M=q^C$ and costs at most $4(n+1)C$ fair bits in expectation. A three-way ticket takes exactly $8/3$ bits on average, so one path proposal costs $8(n+1)/3$ expected bits. [Binary sampler, retry law and bit bounds](../PhysicalPnp/FixedBathTickets.lean)

## What independent observations can tell us

Cut the single logical equality bond at the edge. If the adjacent spin in the remaining grid has population $p$, the readout spin has population

$$
u=\frac12+\frac{p-1/2}{3^{n+1}}.
$$

Every possible grid therefore has $|u-1/2|\le 1/(2\cdot 3^{n+1})$. The constant answer $1/2$ already approximates the physical population to that accuracy without looking at the input. For any two compiled formulas at the same witness-length bound $w$, a common test which sees only independent outcomes of the one spin and succeeds with probability at least $2/3$ on each case needs at least $9^{w+1}$ outcomes. A related theorem covers a joint projective measurement on independent qubits prepared with amplitudes $\sqrt{1-u}$ and $\sqrt u$. [Leaf identity and sampling bounds](../PhysicalPnp/PlanarLeafNoise.lean)

A one-state verifier gives a control on actual raw inputs. It accepts exactly when the first bit is one and ignores the certificate. Choose two words of the same positive length $w$, with the same zero suffix and different first bits. One accepts every certificate through length $w$, giving $2^{w+1}-1$ of them. The other accepts none. Both compiled arrays have the same exterior dimensions and wire length, and their boundary probabilities differ. At $w=10$, any such common spin-only test needs at least **31,381,059,609** independent outcomes. The ordinary verifier decides the same words on its first transition. [Raw control, matching dimensions and distinct rates](../PhysicalPnp/FirstSymbolControl.lean)

The remaining complexity question gives an algorithm the public binary input, with the verifier and its polynomial bounds fixed. A deterministic polynomial-time algorithm deciding whether the decoded count is positive for every such verifier exists exactly if P = NP. It may inspect or transform the entire input. The sampling theorem charges an observer for obtaining its answer exclusively from the one-bit readings. [Uniform decision equivalence](../PhysicalPnp/FixedBathVerifier.lean)

## Coherent access to the same probability

A stronger measuring instrument could supply a reversible operation whose first column has amplitudes $\sqrt{1-u}$ and $\sqrt u$. The model gives the observer an arbitrary finite quantum workspace. On each call it can coherently choose the forward rotation, its inverse or an idle step, and interleave these calls with arbitrary common isometries. One final projective measurement supplies the verdict. The only input-dependent operation is the rotation determined by the boundary probability. Reversible access of this kind is also the resource used in quantum amplitude estimation. [Rotation model](../PhysicalPnp/LeafRotation.lean) · [Brassard, Høyer, Mosca and Tapp](https://arxiv.org/abs/quant-ph/0005055)

One call can change the distance between the candidate states by at most $2|u-v|$ on a unit vector, where $u$ and $v$ are the two possible probabilities in the proved range. After $t$ calls the distance grows at most linearly in $t$. Combining this with the planar leaf bound gives $6t\ge 3^{w+2}$ for any common test that achieves error at most one third on both cases. On the same ten-bit words this requires at least **88,574 coherent calls**. The optimal query cost on a general verifier word remains open. [Query bound](../PhysicalPnp/LeafRotation.lean) · [Ten-bit comparison](../PhysicalPnp/FirstSymbolControl.lean)

## How accurately the checks must be set

The arithmetic decoder uses the nominal defect weight 1/2. Suppose individual elementary checks have actual rational defect weights $z_j\ge 1/4$. Changing one such weight by $\delta$ changes any Boolean observable’s equilibrium probability by at most $|\delta|$. The proof groups all other weights according to two bits, the observed spin and the affected check. Its occupation is a ratio of two linear functions of that check’s weight. Changing every setting in sequence therefore moves the boundary population by at most $\sum_j |z_j-1/2|$. This estimate is independent of how many microscopic configurations exist. [Single-check identity and finite perturbation bound](../PhysicalPnp/BathCalibration.lean)

Add that sum to the error of the detector relative to the actual population. If the total is at most $2^{-h}$, the nominal digital decoder still returns the correct accepting-certificate count. This is a sufficient tolerance. The theorem allows a different error at each check and leaves open how precisely an optimized apparatus actually needs to be calibrated. [Meter theorem with calibration drift](../PhysicalPnp/BathCalibration.lean)

## Relation to earlier work

Fisher developed the decoration transformation for spin systems. Sinclair and Srivastava established counting hardness for exact thermal averages including mean magnetization under their Ising-model hypotheses. Galanis, Štefankovič and Vigoda studied approximate counting through local observables in several spin-system regimes. The present result specifies an explicit finite-alphabet verifier, a fixed bath, a distinguished degree-one spin, a finite digital readout and a matching control on raw inputs. [Fisher, *Transformations of Ising Models*](https://journals.aps.org/pr/abstract/10.1103/PhysRev.113.969) · [Sinclair and Srivastava](https://arxiv.org/abs/1211.2376) · [Galanis, Štefankovič and Vigoda](https://arxiv.org/abs/2206.11606)
