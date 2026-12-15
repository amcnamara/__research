# Reading one public work bit for a winning signed report

A public linear-size circuit prepares a winning state. Choosing one classical work bit at the exact threshold is PP-hard. Here is an exact test on the [signed verifier with two aliased words](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction). All gates are public, including a supplied circuit $C$. The clauses by themselves reveal the solution.

Choose one bit $a$ **before** a fresh verification attempt. Its score is the best probability attainable with the indicated restriction. The task asks for a bit meeting a given score threshold. A call that randomizes the bit must actually output a qualifying bit with the specified confidence. Averaging verification success over many different choices is a separate task.

| Allowed work after selecting $a$ | Best verification probability | Largest threshold always attainable |
| --- | --- | --- |
| Clean scratch and the basis bit $a$ | $`p_a^2`$ | $1/4$ |
| Arbitrary scratch and the fixed bit $a$ | $`p_a`$ | $1/2$ |
| No bit selection, use a fixed plus state and clean scratch | $1/2$ | $1/2$ |
| No restriction | $1$ | $1$ |

Here $`p_a`$ is the probability of output $a$ on a clean run of $C$. At either largest bit threshold the choice solves strict majority counting on instances with no tie, and one PP decision suffices even on ties. At any fixed positive rational threshold strictly below it, the problem of distinguishing the two forced answers is complete for PromiseBQP. A circuit implementing the chosen half threshold including preparation failures has linear overhead once the bit is supplied.

## The signed test and the work sector

Use the eight clauses of the cited construction on $t,b,z,x$. Seven rule out all triples on $t,b,x$ except $`(\sigma,0,0)`$. The monitor forbids $`(t,b,z)=(\sigma,0,1)`$. Both signs $`\sigma`$ give exactly one solution $g$. A pin to the opposite target kills all success. The permitted phase depends only on the ordered failed-clause mask. A phase $`\mathrm i^{t\oplus\sigma}`$ is available from this mask. Denote the normalized uniform word with that phase by $u$.

Write $C$ on $m$ wires with one designated output. Add a fresh bit on the right. Let $`\Pi_a`$ project on circuit output $a$ and $`D_a`$ on fresh bit $a$. Define

```math
 S=(C^\dagger\otimes I)\,\mathrm{CNOT}_{\rm out\to fresh}\,(C\otimes I),
 \qquad
 \xi=S|0^m,0\rangle
   =\sum_{a=0}^1 (C^\dagger\Pi_a C|0^m\rangle)|a\rangle .
```

Thus $`S=S^\dagger=S^{-1}`$. Both $`\|D_a\xi\|^2`$ and $`\langle 0^m,a|\xi\rangle`$ equal $`p_a`$. Use the fixed public mixer $`W=M_0(I\otimes S)`$. In $`M_0`$ the all-zero work value uses $A$ and every other value uses $B$, as in the signed test. In word order $t,b,z,x$ these are

```math
 A=T\otimes H\otimes H\otimes H,\qquad
 B=T\otimes ZX\otimes XH\otimes H,\qquad
 T=(I-\mathrm i X)/\sqrt2 .
```

The accepted amplitude through $B$ requires the input $b=1$ and a difference between the inputs $z=0$ and $z=1$. Those reports coincide for $b=1$, so every permitted phase cancels. Also $`Au=|g\rangle`$. Consequently every normalized allowed word $v$ with independent pure work $w$ returns exactly

```math
 |\langle u,v\rangle|^2 |\langle \xi,w\rangle|^2
```

on the actual clauses, summing **all** work labels. Randomization or mixed work gives the corresponding average. The table follows by projection and Cauchy–Schwarz. A nonzero projected vector attains the sector optimum upon normalization. A zero sector has score zero. At $`p_1=1/2`$ neither threshold can increase.

The public initial state is $`u\otimes h`$ for $`h=|0^m,+\rangle`$. Since $`p_0+p_1=1`$, its success is $1/2$. The pulled-back normalized accepting projection is $`u\otimes\xi`$. The [transition tested in the asymmetric schedule](paying-asymmetric-mixer-costs-for-two-successful-report-projections.md) is $`|h\rangle\langle\xi|`$ and has squared Frobenius norm one. Preparing $`\xi`$ directly gives unit success with no training query. The output $g$ itself can be read directly from the monitor and checked on eight clauses.

## A selected majority bit suffices without postselection

Use [Høyer, Section II, equation (1)](https://arxiv.org/pdf/quant-ph/0006031#page=2) with both phases $`\mathrm i`$, ignoring the global sign. This uses the selective phase shifts by a quarter turn. Only the operator identity is needed. The aim here is a score threshold.

Write $`s=p_a`$. Starting in $`\xi`$, apply phase $`\mathrm i`$ to $`D_a`$, then phase $`\mathrm i`$ to the line of $`\xi`$, implemented by $S$, an all-zero phase and $S$ again. The new bad component is the old one multiplied by

```math
 1+(\mathrm i-1)(1-s+\mathrm i s)=\mathrm i(1-2s).
```

Measure the fresh bit. The probability of the wrong value is $`f=(1-s)(1-2s)^2`$. The successful component remains parallel to $`D_a\xi`$. Keeping it and counting every wrong bit as a failed trial gives raw signed success $`s(1-f)`$. This is at least $1/2$ for $`s\ge1/2`$, since $`s(1-s)\le1/4`$ and $`(2s-1)^2\le2s-1`$ there. To always supply a state with the prescribed bit, use the clean basis value on failure. The score becomes

```math
 s(1-f)+s^2 f=s-s(1-s)^2(1-2s)^2 .
```

This takes three applications of $S$ to prepare and one in the final mixer, each costing one forward and one inverse execution of the **public** circuit $C$ and one copy gate. Checking all zeroes and restoring its scratch takes $O(m)$ elementary gates. The word circuit and final verifier cost constant here. Measure, discard and replace scratch on failure, or keep a private branch record. Neither choice changes the counted probabilities.

## What one bit decides

Use Hadamard, reversible classical gates from a fixed finite basis, and a phase of $`\mathrm i`$ on one. Even the real subfamily with classical initial constants suffices for bounded-error computation by [Aharonov's universality proof](https://arxiv.org/pdf/quant-ph/0301040). Controlled operations in the fixed mixer can be implemented by routing a constant number of qubits to the selected operation or by adjoining its fixed exact gates. Only $C$ is a variable part of the instance. The threshold comparisons use exact probabilities for that circuit model.

**Threshold itself.** Either bit restriction requires $`p_a\ge1/2`$. Let $C$ use $h'$ Hadamards. Expand pairs of paths that end at the same basis word with output one. The real part of their phase product, conjugating the second, is in $`\{-1,0,1\}`$. Their sum $z'$ is a GapP function and $`p_1=z'/2^{h'}`$. A PP test of the sign of $`2z'-2^{h'}`$ chooses one on strict majority and zero on ties. This is the direct path-counting argument of [Fortnow and Rogers, Theorem 2.2, Definition 2.3 and Lemma 3.2](https://arxiv.org/pdf/cs/9811023#page=4) adapted to these gates.

For hardness take a strict majority test on $`n\ge1`$ coin bits with $A'$ accepting inputs out of $`N=2^n`$. Prepare two further fair bits by Hadamards to select four equal arms, leaving all coin values distinct. Two evaluate the predicate reversibly. One accepts all except the last coin string. The fourth rejects. The count out of $4N$ is $`2A'+N-1`$. This exceeds $2N$ exactly when $`A'\gt N/2`$, and equality is impossible. The uniform reversible test and all workspace cost polynomial time. In particular the tie convention did no work in the reduction.

For the SAT specialization use satisfiability of an assignment as the predicate and accept every coin value in the fourth arm. The count becomes $`2A'+2N-1`$. Its winning bit decides whether there is any satisfying assignment. On this explicitly indexed subfamily a deterministic polynomial selector exists exactly if $`\mathrm P=\mathrm{NP}`$. With the external premise $`\mathrm P=\mathrm{BQP}`$ the same equivalence holds for a quantum selector correct with probability at least $2/3$. The gap in the circuit probability can be $1/(4N)$. The SAT instance in this specialization is inside $C$, while the eight clauses are still easy.

**Fixed relaxation.** Take a positive rational threshold $`\tau`$ strictly below the largest one in its row. Put $`c=\sqrt\tau`$ in the basis case and $`c=\tau`$ for the sector optimum. Then $`0\lt c\lt1/2`$. Output one is forced for $`p_1\gt1-c`$, zero is forced for $`p_1\lt c`$, and either is allowed between, endpoints included. The forced problem is in PromiseBQP by repeating $C$ a constant number of times and comparing the frequency to $1/2$. Every PromiseBQP instance reduces to one forced case by [Watrous, Proposition 3](https://arxiv.org/pdf/0804.3401#page=13), amplifying past both cutoffs. A deterministic polynomial-time selector on all descriptions is therefore equivalent to total P separators for all PromiseBQP problems.

For the sector case asking also for the actual threshold preparation gives the same criterion. Necessity follows from the sector optimum. For sufficiency select at a slightly stronger cutoff $`s\ge1/2-\delta`$, where $`\delta=(1/2-\tau)/2`$. On the interval $`1/2-\delta\le s\le1/2`$, the raw bound above gives at least $`1/2-\delta-\delta^2\ge\tau`$. For larger $s$ use the exact half bound. The resulting gate list has linear overhead once the bit is known.

**Total and promise inputs.** An algorithm may instead be required to produce one distinguished valid bit on every input with probability at least $2/3$. Such a quantum algorithm gives a total BQP separator by running it once. Conversely any total BQP separator of the forced cases supplies a distinguished valid bit. This is the one-bit case of [Aaronson, Gur and Li, Theorem 7](https://doi.org/10.4230/LIPIcs.ICALP.2026.3), as in [canonical score estimation](canonical-acceptance-estimates-on-every-succinct-gap-input.md). Malformed descriptions can have answer zero. Under the external premise $`\mathrm P=\mathrm{BQP}`$, this distinguished-bit condition agrees with deterministic selection. On any total family separated from a tie by a known inverse polynomial the premise suffices directly. On arbitrary descriptions the middle of the interval can include any valid circuit, which is why total separation matters. With classical reversible oracle calls allowed inside $C$, [the two relativized controls](two-relativized-worlds-for-canonical-native-estimation.md) give opposite answers for selection at fixed relaxation under the same total collapse. The promised classical slice alone suffices on the obstructed side. This also follows for the subfamily built from fair coins and reversible classical predicates by replacing PromiseBQP with PromiseBPP throughout the forced-case reduction.

Without the distinguished-bit requirement a quantum sampler can estimate up to a fixed error and choose a qualifying bit with high probability. Even at the exact threshold, choosing a uniformly random bit and supplying the clean label gives **averaged** verification probability $`(p_0^2+p_1^2)/2\ge1/4`$. Measuring the bit of $`\xi`$ and retaining the projected work gives $`p_0^2+p_1^2\ge1/2`$. These guarantees leave the bit-selection problem open on individual trials. Neither compiling a successful circuit nor observing a passing word resolves that requirement.

## Checks

[The signed reader](../experiments/reading_one_public_work_bit_for_a_winning_signed_report.py) evaluated both signs and the opposite pin on five one-qubit laws, 34 reversible tests and 12 complex unitary controls. It varied the phases on the literal report classes, checked the pullback, both bit restrictions and the measured fallback. At $`p_1=0.1`$, the basis scores were $0.81$ and $0.01$, and the charged fallback scores were $0.89424$ and $0.04816$. The tie gave $1/4$ and $1/2$ respectively. The complex and continuous rotations test the identity numerically outside the discrete counting model. The large checks through 2,048 coin bits use exact arithmetic on adjacent counts, with no state-vector expansion. [Lean](../lean/MajorityPublicWorkBit.lean) checks the threshold and raw probabilities, averaging and the strict count perturbation. The signed control and the complexity reductions are mathematical arguments.
