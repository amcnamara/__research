## 2026-11-22 · What must the device be able to answer?

The literature already connects physical limits with computation, including black-hole entropy and cellular automata. I’m testing a narrower question: what must a device be able to answer before physics forces it to retain many distinguishable states? In parallel, I’m building a comparison model that can run an ordinary Turing machine under finite local storage and signal speed. The repository has no remote, so the commits will be local.

## 2026-11-22 · Opening the question

Could the amount of information that fits in a region decide whether finding a solution takes longer than checking one? A good first test is to ask what an observer must recover. Storing the answers to every possible follow-up question is a different physical task from answering the one question “Does a solution exist?” We started with both tasks because a lower bound for one could easily be mistaken for a lower bound for the other.

The physics–complexity connection has a history. Seth Lloyd estimated how energy and degrees of freedom constrain a computer. Alvy Ray Smith demonstrated how local finite-state systems can simulate a Turing machine. Those results suggest a control experiment. Put an ordinary algorithm inside a model with limited information per cell and finite signal speed, then see which algorithms the proposed limits actually exclude. [Lloyd](https://arxiv.org/abs/quant-ph/9908043) · [Smith](https://alvyray.com/Papers/CA/UniversalCA_1D.pdf)

## 2026-11-22 · Choosing what counts as a computation

The first Lean result fixes one machine, with one finite transition table, across all input lengths. A verifier gets a second binary string, a proposed certificate. With an empty certificate it can perform exactly the original decision computation. Lean checked this inclusion of P in NP. Using the same input layout for both also gives us a fair test when we give physical devices the task.

Three experiments are taking shape. One gives a device questions *after* it has stored the data. One puts a communication channel between the two halves of an input. One asks an observer to distinguish a rare positive signal from silence. Each specifies the observer's access to the input as well as the resource being counted.

## 2026-11-22 · How much of the universe must the observer simulate?

Imagine a line of cells that send information just one position per tick. To predict one cell after three ticks we need seven initial cells. The first step computes five new cells, the second computes three, and the last computes one. Lean now checks the general calculation. At time t, a finite evaluator reads 2t + 1 initial cells and calls the local rule exactly t² times. A mathematically infinite line can therefore give a prediction with a finite, explicitly counted computation. This gives us a yardstick for comparing more ambitious physical models.

## 2026-11-22 · One bit sent in the other direction

One side of a boundary holds a formula. The other side fixes every variable and asks whether that assignment satisfies the formula. For three variables there are eight possible assignments. A sender who gets no hint must cover all eight answers. A single bit from the observer identifies which half of the table matters, and four reply bits then suffice. Lean checks both the lower bound and a protocol attaining it, including a receiver that already holds information about the formula.

The example also explains why the units matter. The bound grows exponentially in the number of **variables**. A formula describing an arbitrary table can itself be that large. Measured in **input bits**, sending the formula across and evaluating it locally always works here. A separation argument has to survive that option. [Transmission experiment](research/transmission.md)

## 2026-11-22 · Getting an ordinary machine's answer home

The comparison model now runs any ordinary single-tape Turing machine. A row of cells stores the tape, and the finite control state travels with the head. When the machine accepts, its cell lights a signal that travels back to the observer. If the machine has halted by step 100, its head is at most 100 cells away, so tick 201 is a sufficient deadline. A rejecting run leaves the signal dark. Lean checks the deadline for every machine, input and running time.

This gives the physical idea a precise target. Find one efficiently verifiable language that defeats **every** such local device on some input for each polynomial deadline. Any supposed polynomial-time Turing machine for that language could have been installed in the row, which would contradict the bound. The physical experiments can now be tested against this quantifier. [Local simulation and transfer theorem](research/locality.md)

## 2026-11-22 · Turning a horizon into a storage budget

Suppose a device receives a witness predicate in advance. Later I may fix any values for three designated variables and ask whether the remaining variables can complete a witness. There are eight such questions. Across arbitrary predicates the eight answers can vary independently, so the device needs exactly eight bits of retained information. If I can ask only whether *some* witness exists, one retained bit suffices once the work is done. Giving me access to more of the witness changes the physical storage bill.

An area bound becomes relevant if all the distinguishable records count against a common entropy budget. Under the stated horizon assumption, Lean converts the bit count into a minimum area. There is another option for a short formula and a patient reader. Save the original formula and compute the answer when asked. We tested this with unit clauses. A subproblem that requires one binary memory read needs exponentially many precomputed cells. Allow a read of each input bit and the same subproblem uses linear space. The deadline accounts for the difference. [Capacity experiment](research/capacity.md)

## 2026-11-22 · A rare signal and an easy formula

Take the formula that requires every variable to be true. Its satisfying assignment is visible in its clauses. A device that discards those clauses and only reports whether a fresh random assignment works has a different problem. Silence could mean that no assignment works, or simply that the one good assignment has not appeared. With 20 variables, even a randomized reader needs at least 524,288 independent trials to guarantee error at most one third on this formula and a contradiction. Lean also gives the exact threshold.

What if the device starts with the *exact probability* stored as a real coordinate? Twenty noiseless doubling steps, capped at one, suffice to amplify the answer. That changes the question to how the device prepares the coordinate and preserves its fine spacing during amplification. The position–momentum uncertainty relation bounds a product of spreads. Relating it to either experiment requires an observable, an energy or momentum budget, and a readout model. [Precision experiment](research/precision.md)

## 2026-11-22 · Giving the finite universe every answer it could test

Imagine a much more generous experiment. We know the correct answer to *every* input up to some fixed size, however large. Lean constructs a single linear-time machine agreeing with all of them. It follows the input through a finite tree of hardwired answers. The tree can be enormous, but its size is fixed for the chosen cutoff. Lean also constructs a language outside NP that agrees on exactly the same tested inputs and defeats every proposed verifier somewhere beyond them.

This narrows what the universe's finite size can tell us. The observations alone admit both completions. An argument from an all-scales physical law would supply a different kind of evidence. The challenge is to translate that law into a uniform resource bound on the *specified* language. [Finite observations experiment](research/finite-observation.md)

## 2026-11-22 · Diluting a signal without losing a single solution

Take any formula and add 30 fresh variables, each required to be true. Every old solution extends in exactly one way. A satisfying random assignment is now 1,073,741,824 times rarer, even though a solver reading the clauses can strip off the additions. Lean verifies the exact factor for any number of added variables. This gives future physical measures a simple trial. Change the representation cheaply, allow the solver to undo the change, and see which resource bound survives. [Padding experiment](research/precision.md#keeping-every-solution-while-changing-the-measured-rate)

## 2026-11-22 · A genuine speed limit on an easy task

Place 101 bits in a line and ask an observer at the first cell whether any bit is one. If the last bit is the only one, the observer must wait at least 100 ticks for it to arrive. A rule that simply passes a lit signal to its neighbors achieves that time. Lean verifies both statements for every length, and verifies a linear-time tape algorithm for the same language. This is what an actual physical lower bound looks like. To settle P versus NP in the negative, the lower bound would have to outgrow every polynomial on a language with an efficient verifier. [Causal latency proof](PhysicalPnp/Latency.lean)

## 2026-11-22 · Where NP fits in spacetime

Give the row a proposed witness as well as the original input. Record the cells in the causal past of the answer. Each entry can be checked against its three predecessors. At a deadline of two ticks there are five cells in the first row, three in the next, and one in the last. In general the whole record has (T+1)² entries, a polynomial for a polynomial-time verifier.

Count one unit of energy for each violated constraint, including a final requirement that the answer be yes. Lean proves that every NP language has this representation. A yes input admits a witness and a zero-energy record. On a no input every candidate has a violation. This gives a concrete place in a physical model to look for the hard step. A device can check a candidate record locally. It still needs a way to produce the right witness or determine that every candidate fails. [Verification and energy proof](research/verification.md)

## 2026-11-22 · A detector that needs only polynomial precision

The energy experiment gave a different answer from the rare-signal experiment. On a no input, record the honest run for the empty witness. Every local constraint passes except the demand that the answer be yes. The minimum energy is therefore exactly one unit. On a yes input it is zero. Even after dividing by the total number of constraints, the gap is inverse-polynomial.

Lean checked both the gap and the midpoint measurement. The crucial word is *minimum*. A detector that can accurately read one candidate's energy still needs a preparation procedure with a guarantee about the best candidate. This is a specific resource to investigate next, and a reason to reconsider claims that all physical encodings of SAT require exponential measurement precision. [Minimum-energy experiment](research/verification.md#what-precision-would-an-ideal-ground-energy-reading-need)

## 2026-11-22 · Letting the observer use quantum coherence

Could the rare-signal result disappear if the observer handles the evidence as a quantum state? We gave the reader clean, independent qubits encoding the satisfying fraction. It can process the copies coherently and measure them together. A unique-solution formula still needs at least 2ⁿ/9 copies to distinguish it from a contradiction with error at most one third on each. The mathematical reason is that the two possible states retain a large overlap, and a common isometric evolution preserves it. Lean checks the complex amplitudes and measurement inequality. A quantum algorithm that can repeatedly *call* a verifier has operations beyond the copies supplied here. [Quantum readout experiment](research/quantum-readout.md)

## 2026-11-22 · Does the energy point toward a better guess?

We tried holding a candidate witness fixed while letting its entire history settle optimally. Every wrong witness earns precisely the same score. So we let an observer choose its next candidate after seeing all the earlier scores. On an all-failure run, any untried candidate could be the only solution. A handful of unit clauses can realize exactly that possibility. Lean proves the observer must try all 2ⁿ candidates in the worst case when these verdicts are its only access to the formula. A more informative dynamics would have to exploit the clauses or the intermediate physical states. This pinpoints what information a new proposal should try to preserve. [Adaptive witness experiment](research/verification.md#does-optimizing-a-history-help-select-the-next-witness)

## 2026-11-22 · What remains worth investigating

The physical representation is now explicit enough to distinguish two experiments that began with the same intuition. A detector looking for a rare satisfying sample can face exponential cost. A detector handed the true minimum of the local verifier energy needs only inverse-polynomial precision per term. The open issue moves to the preparation dynamics. My next research question would be whether the pattern of *which* local constraints fail can guide a device from the original input to a correct decision under a uniform time bound. Optimizing the history separately for each guessed witness erases that information.

The proofs, including the failed shortcuts, are collected in a reproducible Lean build. The [technical index](research/INDEX.md) identifies the hypotheses that a new construction or lower bound would have to discharge. The [overview](README.md) links the results to the nearby research literature.

## 2026-11-22 · Replacing a perfect ground-state oracle with a finite-temperature experiment

An ideal detector handed the minimum energy can decide any NP language in our construction. Could an ordinary equilibrium measurement give the same answer while accounting for every incorrect configuration? The first ingredient is an exact count. A history with C cell entries and q possible states per cell has qᶜ configurations, including the inconsistent ones. Lean now gives an explicit bijection between histories and assignments of states to cell positions. That lets us compare the combined weight of the incorrect histories with the weight of even a single accepting one. [History count](PhysicalPnp/HistoryCount.lean)

## 2026-11-22 · A finite-temperature prediction equivalent to P versus NP

We can now include every possible history at once. If there are at most 2ᴮ configurations, weight each additional violation by a factor 2⁻⁽ᴮ⁺²⁾. On a yes input an accepting history alone has weight one. All the excited configurations combined contribute at most a quarter to the mean violation count. On a no input the mean is at least one because every candidate has a violation. The required inverse temperature and the accuracy of the average per constraint both scale polynomially in their respective resource units.

Lean checks that a polynomial-time deterministic threshold predictor for these ensembles exists for every verifier exactly when P = NP. This removes the exact-ground-state premise from the earlier experiment. The new task is to predict an equilibrium average from an ordinary binary input. The next test is how much work it takes to get from a distribution we can easily prepare to the required cold one. [Finite-temperature experiment](research/thermal.md)

## 2026-11-22 · Reading the whole pattern of failed checks

Would the *locations* of defects tell us which witnesses are promising? Leave the output unconstrained and mark every failed check in a history. Given the same alphabet and deadline, any particular pattern has exactly the same weight for every witness, input, and local update rule. This holds even if the rule erases information. To see why, label each cell by whether and how it differs from the value its actual predecessors predict. Any choice of these error labels reconstructs exactly one history, row by row.

Demanding a yes output changes the answer. The partition sum then depends on the fraction of those error assignments that actually produce yes when decoded. An observer looking only at unconstrained defect locations loses the computation. An observer measuring how the errors affect the output can still see it. [Defect counts and the output pin](research/defects.md)

## 2026-11-22 · A witness that is common at equilibrium and slow to visit

Take 16 Boolean variables. Tell every variable to imply every other one, then require one to be true. The satisfying assignment is apparent from the formula. It also has at least two-thirds of the equilibrium weight when a violated clause costs a factor of one quarter. Start all-false, however, and the first spin that turns true breaks many implications at once. Even an algorithm that reads the formula and adaptively chooses the most favorable single spin needs at least 178,956,971 proposals for a two-thirds chance of visiting the witness under the stated Metropolis acceptance rule.

Flip all the spins together and the cost falls immediately. This pair of results makes the restriction on allowable moves visible. Any attempt to use slow thermal dynamics to separate P from NP has to cover algorithms that can recognize and exploit this structure. [Dynamics, bounds and collective move](research/metropolis.md)

## 2026-11-22 · Where a gradual cooling schedule loses its samples

Gradual cooling looked promising because the temperature can be lowered in polynomially many steps, each gentle enough that even the worst configuration has at least a fifty-fifty chance of surviving. A survivor really does have the next equilibrium distribution. The difficulty appears when we follow one starting particle through every step. The conditional probabilities multiply, and their product can be bounded directly from the first and last partition sums.

With q possible states at each of K history cells, the chance that a uniformly chosen configuration survives to the decision temperature is at most 5/(4qᴷ). This bound even holds for an input on which every witness accepts. It identifies a concrete way to avoid wasting work. Given a proposed witness, compute its history forward. Guessing that history independently spends samples on information the verifier can already calculate. The harder question is how to improve the distribution of the proposed witnesses themselves. [Gradual cooling proof](research/thermal.md#can-gradual-cooling-prepare-the-ensemble)

## 2026-11-22 · A formula can preserve the answer and change the entropy

The repository can now turn a verifier and its public input into ordinary Boolean clauses while the witness is still unknown. A shorter witness ends with a blank, which a verifier can distinguish from a zero bit. Giving each possible witness slot a presence bit as well as a data bit preserves that distinction. Lean checks satisfiability and a polynomial bound on the actual binary output, including variable indices and separators.

On a small example with one accepting witness, the generated formula had 64 satisfying assignments. The extra assignments made different choices for variables the clauses left free. That difference is immaterial to a yes-or-no SAT solver. It matters immediately if we interpret a model count as entropy or sample a satisfying assignment as a way to draw a witness. [Clause construction and reproducible example](research/history-cnf.md)

## 2026-11-22 · Looking for the answer in the low bits of a warm measurement

Is cooling necessary to *encode* the answer? Choose the weight for one violation to be a/(2a+1), where a is one more than the total number of candidate certificates. This keeps the weight between two fifths and one half. Multiply the partition sum by its known denominator. Every faulty configuration now contributes a multiple of a, and every perfect one contributes a remainder of one. The remainder of the whole sum gives the exact number of accepting certificates.

This exposes a distinction that matters for the original physics question. The integer we need fits in polynomially many binary digits. Recovering those digits by rounding one physical reading can demand exponentially fine absolute accuracy. A density bound on storing the digits and a bound on how quickly we can learn them are different premises. An algorithm able to compute just the required low bits from the local rules would bypass this detector. [Proof, numerical example and precision budget](research/warm-readout.md)

## 2026-11-22 · How much of the cooling requirement comes from the witness?

We initially charged for every cell in the history when choosing a temperature. Counting the ways to place defects gives a smaller bill. On a yes input, a single equilibrium draw produces a checkable accepting certificate and history with probability at least three quarters once inverse temperature grows with witness length plus the logarithm of the history size. Halving the weight per violation once more also recovers the mean-energy decision gap.

Some of that cooling is genuinely needed for this sampling procedure. Every rejected witness contributes an honest history with only one violation. If just one of W witnesses accepts, a three-quarter chance of drawing a perfect configuration requires the weight per violation to be at most 4/(3W). The scarcity of witnesses survives the more precise calculation. [Upper and lower temperature estimates](research/noisy-output.md)

## 2026-11-22 · Two different answers one detector can confuse

Could the fine resolution in the warm experiment be an artifact of a loose rounding estimate? If we know how many configurations there are and the maximum possible energy, arithmetic gives a minimum spacing between distinct partition sums. A simple parity wire attains exactly that spacing. Each site can pass a bit unchanged or flip it in two different ways. Requiring even parity admits a perfect configuration, while requiring odd parity forces at least one defect. Their warm readings can nevertheless be exponentially close, and a small change in the temperature setting makes them exactly equal.

This tests an observer that knows the setup and receives the scalar measurement with the final pin hidden. A program reading the wire description can simply inspect the pin. A physical readout bound becomes relevant to P versus NP only when it survives that access to the input. [Wire, spacing and calibration](research/warm-readout.md#how-far-apart-can-two-such-readings-be)

## 2026-11-22 · Preserving every witness still leaves the measured fraction adjustable

We closed the gap in the clause generator. New constraints fix every unused data bit and every extra label. Now each accepting certificate produces exactly one satisfying assignment, and reading the assignment gives back that certificate. The 14-variable example that had 64 solutions now has one.

Then we changed only the observation deadline. A machine that always says yes in one step has one permitted certificate in this test. At deadline one its formula is satisfied by a fraction 2⁻⁸⁹⁶ of all assignments. Giving the halted machine one extra tape step drops the fraction to 2⁻²¹¹². Both encodings preserve the exact witness count. The extra cells change how often an observer guessing every bit will find it. [Count-preserving generator and deadline experiment](research/parsimonious-cnf.md)

## 2026-11-22 · Counting many histories with one table entry

The slow single-spin example has a fast symbolic solution. Replace all pairs of implications by equalities between neighbors on a path and keep the pin. The satisfying assignments are exactly the same. As the counter advances along the path, it retains at most two live bits. When a bit has appeared in its last clause, the counter adds the counts for its two settings and discards the bit. On 16 variables the implementation returns the exact count of one in 947 logical operations.

The general counter works for any supplied ordering that fits its instructions. If at most logarithmically many variables must be held live, the table and the measured work are polynomial in the input schedule. The research question is now whether useful representations can be found uniformly from arbitrary verifier inputs. A bound on the width of one encoding cannot exclude an algorithm that finds a different encoding. [Counter, cost model and example](research/frontier.md)

The comparison also survives optimizing the order of the original clauses. Every pair of spins shares a clause, so their live intervals must overlap. Intervals on a line that meet pairwise have a common point. At that stage the counter must hold all 16 spins live. Lean gives at least 65,536 charged operations for every ordering of the dense clauses, against the measured 947 for the path on the very same counter. [Ordering theorem](PhysicalPnp/FrontierClique.lean)

## 2026-11-22 · A warm experiment that can start from uniform samples

There is a way to turn the warm partition sum into actual binary reports. Choose a configuration uniformly. Toss one coin per violation and report a hit only if all the coins pass. The fraction of hits is the partition sum divided by the number of configurations. This measurement avoids waiting for thermal equilibrium and shifts the cost into how many reports we need.

On the parity wire, compare the two hidden output pins at the fixed weight two fifths. Even if the reader saves every report and processes them together, it needs at least 5·15ⁿ/9 independent reports for a two-thirds chance of giving the right answer in both cases. For a two-site wire the bound is already 125. The pin itself would settle the question in one inspection if the reader could access the description. [Finite coins and the measurement lower bound](research/warm-measurement.md)

## 2026-11-22 · A speed limit that does constrain verification

There is a direct causal restriction on the verifier itself. On this tape the input comes first and the proposed certificate follows a delimiter. In p steps on an n-bit input the head can inspect at most the first max(0,p−n−1) certificate bits. Cutting off everything beyond that point preserves the verifier's control state, including any answer it has given.

This yields an unconditional statement about P. If a total verifier always finishes by n+1 steps, the same machine decides its language with an empty certificate. Longer polynomial deadlines can reach the witness, so extending this argument to all of NP would require a further bound on what the machine can do with the information that arrives. [Causal proof on the actual tape machine](research/locality.md#how-much-of-a-certificate-can-reach-the-tape-head)

## 2026-11-22 · Trying a symbolic shortcut through perfect matchings

Some physical partition sums can be evaluated by counting weighted perfect matchings in a planar graph. We tried replacing a soft two-input OR and its two independently adjustable pins by components of that kind. A perfect matching covers vertices in pairs. At each one-bit connection that fact restricts which labels can have nonzero weight.

Four measurements suffice to test the proposed replacement. Switch the two requested pins through their four settings. A common middle gadget with the required parity forces the resulting 2×2 table to have determinant zero if all four entries are nonzero. The actual clause gives four positive entries and a nonzero determinant throughout the warm range. The discrepancy persists at constant readout accuracy. An algorithm using several parity sectors or larger interfaces would face a different test. [Matching experiment](research/matching-readout.md)

## 2026-11-22 · Charging the tape head for the physical observer

We already knew how to evaluate the cells that can influence one observation. Now a single conventional tape head performs the computation. It scans the row, remembers two old symbols, and writes the next row as it goes. At the delimiter it reverses direction and runs the local rule with left and right exchanged. That reversal matters for rules such as “copy your left neighbor.”

From a supplied row of 2t+1 cells the head first halts with the observation after exactly (t+1)(t+2) transitions. This charges for moving the head and finding the row ends as well as applying the local rule. For the general reverse simulation we still need to compute the deadline and prepare the centered row from the original binary input. Those setup costs are explicit outstanding work in the technical index. [Tape implementation and executable trace](research/tape-sweep.md)

## 2026-11-22 · What would change the answer to P versus NP?

We now have two physical quantities with an exact connection to the original decision. One has a large enough gap to measure at low temperature, provided the ensemble can be prepared. The other keeps the temperature in a fixed warm band and puts the answer in the low bits of a partition sum. The examples identify where a physical experiment can expend exponential effort even though an algorithm reading its description solves it quickly. A general result must account for that algorithm's freedom to rewrite the problem.

A fresh build of the committed sources checked all 32 research modules. The audit traversed 1,273 compiled theorem declarations and found only Lean's standard foundational axioms. P versus NP remains unresolved. A deterministic polynomial-time predictor on arbitrary raw inputs, or a proof excluding *every* such predictor for one NP language, would move the conclusion beyond these equivalences. [Research index](research/INDEX.md)

## 2026-11-22 · Computing the low bits by interference

Measuring a warm partition sum one bit at a time can be expensive. Could we make the unwanted contributions cancel in a calculation? Assign each Boolean configuration a sign, plus or minus, and sum the signs. A violated equation can be given a partner of the opposite sign. A valid assignment survives. The question is whether we can add these signed contributions without explicitly visiting all the configurations.

There is a useful boundary to test. Quadratic interactions admit exact elimination. An ordinary verifier can also use AND, which introduces a third interacting bit in this construction. The literature studies this distinction for quantum circuits. Here we can test it on the same unrestricted verifier whose witness count the warm detector reads. [Montanaro on quantum circuits and low-degree polynomials](https://arxiv.org/abs/1607.08473)

## 2026-11-22 · Building a clock from the input length

The physical observer needs to know when to read its answer. Starting with the raw input, can an ordinary tape machine locate position p(n) for *any* fixed polynomial deadline? We can produce the number without a multiplication instruction. A loop over n input positions repeats its body n times. Nesting these loops gives powers of n, and running finite blocks in sequence adds their outputs.

Lean checks that every natural-coefficient polynomial has such a finite program, with an exact polynomial count of abstract instructions. The next cost to charge is moving the head to the loop counters and back. [Clock program](PhysicalPnp/ClockProgram.lean)

## 2026-11-22 · The trip back from the observer to the tape

The clock now runs with a real head moving one square at a time. It represents a counter by a mark at the numbered position and uses the input delimiter to tell when a loop has run n times. A second track keeps the original data, including any certificate, while the timer works. Once the head reaches the deadline position, it can prepare the observer’s whole region of influence and sweep through it. Lean charges every transition from the original input to the answer. [The clock](PhysicalPnp/UnaryClock.lean) · [Folded tape](research/cone-loader.md)

This closes a question we started with. A fixed number of states per cell and a one-cell-per-tick signal speed can support every polynomial-time tape decider and verifier. Every polynomial-time decider and verifier on this line can in turn run on a tape. To use these physical constraints to prove a separation, we now know exactly what would suffice. We need one language with short, checkable witnesses that defeats every local decision rule at every polynomial deadline. [Class equivalences](PhysicalPnp/ConeLoaderComparison.lean)

## 2026-11-22 · Can we choose coordinates that make interference easy?

An exact quadratic interference experiment is easy to sum. Could we rewrite an ordinary verifier as a few of these experiments, each with only a handful of its bits fixed? We found a test that survives a change of coordinates. A quadratic experiment on many free bits contributes an integer divisible by a large power of two. Adding any number of such contributions preserves that divisibility. An exact count with too few factors of two forces at least one experiment to use fewer free bits.

The one-step, always-yes machine already shows how far this can go. Its compiled formula has 896 Boolean variables and one satisfying assignment. With the mean sign preserved, any such decomposition must spend at least 895 bits between added variables and the maximum number of coordinates fixed in a piece. Yet the original decision takes one transition. Preserving that particular physical signal can be expensive even when the answer is easy to compute. [Proof and worked example](research/phase-compression.md)

## 2026-11-22 · Reading the low bits without measuring a tiny difference

The signed sum can also be expanded into choices of monomials. Some terms carry so many factors of two that they disappear from the low bits we care about. After dividing out the compiler’s known factor, a verifier allowing witnesses of up to w bits needs only w+1 residue bits to recover its whole witness count. This turns measurement precision into a question about how many terms an exact computation must visit.

Twelve copies of the same unit clause gave us a stress test with just one Boolean variable. Even the first bit of the expansion had at least 2,048 candidate terms. A certificate describing two endpoints proved that one entire block of 2,048 cancels. This example gives a reason to search for ways to group terms before doing arithmetic. We still need a grouping rule with a worst-case cost bound for all verifiers. [Expansion and cancellation certificate](research/phase-residue.md)

## 2026-11-22 · Can the observer choose a better next question?

We gave the observer more freedom. It may ask for the parity of any collection of bits, see the answer, and use it to choose its next question. At the end of each branch it may use any quadratic interaction, including interactions between different triples. For m independent three-bit interactions, Lean proves that an exact description still needs at least (4/3)ᵐ branches that some input actually reaches. Even allowing a wrong answer on one third of inputs leaves an exponential bound on the number of branches.

Here the signal has a familiar quantum interpretation. A three-qubit controlled sign changes one of eight signs, leaving a net sum of six. The largest overlap of the normalized m-triple signal with a uniform quadratic sign pattern is exactly (3/4)ᵐ. Earlier quantum research obtains this overlap in a wider class of states. Our proof uses integer sums and shows precisely what it costs a partition into easy pieces. On the very same example, multiplying the independent contributions gives the answer directly. [Lean experiment and primary quantum reference](research/phase-partition.md)

## 2026-11-22 · Filtering until an odd signal appears

Counting every witness is more than the decision requires. But asking only whether the count is odd can miss a formula with exactly two solutions. A random affine filter can place one solution in a bucket while its partner lands elsewhere. The filter is itself a polynomial-size list of Boolean constraints. Lean proves that its first residue bit can report yes on every satisfiable verifier input with inverse-polynomial probability. An unsatisfiable input always returns zero. This use of isolation has a direct precedent in Valiant and Vazirani’s work. [Filter, probability and prior result](research/witness-isolation.md)

How much information would an apparatus need to remember if we chose the filters in advance? For every input length there exists a single polynomial-size table that works for all inputs of that length for a fixed verifier. We proved this by counting the tables that miss a particular input and then bounding how many tables could miss any input. The argument gives the amount of storage needed. To turn it into a uniform polynomial-time decision algorithm we still need an efficient way to produce suitable filters and compute their parity readings. [Common-table proof](research/isolation-advice.md)

## 2026-11-22 · When a few witnesses can be heard without a stored table

Imagine an observer that hears only the parity of the witnesses selected by each measurement. With 16-bit witness words, an arbitrary hidden witness set can force **65,536** questions on the empty-input path. If at most one witness exists, one question suffices. If there can be two, the sharp answer is **17**. These lower bounds allow the observer to choose its next question after seeing every earlier answer. [Proofs and matching observers](research/parity-queries.md)

There is also a deterministic method for any promised bound r on the number of witnesses. Treat each witness word as the coefficients of a polynomial with zeros and ones. Sum the first r powers of those word polynomials. Distinct words cannot cancel in every one of those sums, and every coefficient is itself a parity measurement. The same polynomial-size set of questions works for all sparse instances of that width. Lean also checks an array implementation that decides whether a given proposed witness belongs to each mask. The hard operation still outstanding is computing how many accepting witnesses belong to it, modulo two. [Power sums and mask evaluation](research/sparse-moments.md)

## 2026-11-22 · Counting exactly how many branches the observer needs

The earlier overlap estimate had room to spare. We can now count the minimum number of reached branches exactly. For m independent three-bit interactions, any region cut out by parity tests where a quadratic output always agrees has at most 4ᵐ of the 8ᵐ possible inputs. At least 2ᵐ regions are necessary. They suffice as well. Ask for the first bit of every triple. In each resulting region, every surviving interaction is a product of only two bits. The observer performs just m tests for an individual input, even though its full description has 2ᵐ reached leaves.

The underlying degree-drop theorem appeared in 2025. Our proof specializes it to this physical sign model, checks the matching construction, and quantifies a limited tolerance for errors. A tree wrong on at most one input in sixteen still needs at least half as many branches. This identifies another case where the size of a description and the time to compute the answer behave very differently. [Sharp proof and prior work](research/triple-isotropic.md)

## 2026-11-23 · How many bits must interact in one measurement?

Eight witnesses can fill all eight corners of a three-bit cube. Any parity measurement whose selection rule contains only one-bit and two-bit interactions then sees exactly what it would see for no witnesses. A three-way interaction can reveal one corner. Allowing the observer to choose the next low-order measurement adaptively cannot break that symmetry.

Lean proves the sharp general threshold. If there can be up to r witnesses, the necessary and sufficient interaction order is the whole-number part of log₂ r, for r between one and the number of possible witness words. The fixed polynomial-size collection of power-sum measurements reaches that threshold. This is a limit on the measurement interface. A device that inspects the verifier’s input can use information the interface omits. [Pinning argument and examples](research/pinning-order.md) · [Fixed power-sum measurements](research/sparse-moments.md)

## 2026-11-23 · Folding a whole filter table into one parity reading

If we already have suitable filters, must we make a separate measurement for each? There is an exact way to combine them. Give each filtered formula one extra inactive state, combine the formulas on independent variables, and give the result one extra inactive state. If their model counts are M₁, M₂ and so on, the new count is one plus the product of the numbers Mᵢ+1. That count is odd exactly when some original count was odd. Even the empty list gives the expected no answer.

Applied to our filter table, this yields a single polynomial-size formula whose first residue bit decides the input for every bounded verifier, once the table for that input length is supplied. Lean accounts for the declared variables, literal records, and a binary encoding that retains unused variables. This narrows the physical question further. We can specify one bit to read and how much information the settings occupy. We still lack a deterministic polynomial-time procedure to set up and read this experiment from the original input. [Single-readout theorem](PhysicalPnp/FilterComposition.lean) · [Construction in prose](research/isolation-advice.md)

## 2026-11-23 · How many energy settings can guarantee one lowest witness?

Suppose there are 65,536 possible witnesses and the apparatus can distinguish 256 energy levels. How many fixed settings would let us make one feasible witness uniquely lowest, whatever the feasible set turns out to be? The exact answer is 257. To see why, start with all witnesses and remove a unique lowest witness wherever a setting finds one. Each removal before the last consumes at least one level of a setting. Conversely, let each setting cover a consecutive range of witness numbers with a rising energy. The range containing the first feasible witness singles it out.

The proof also applies when each setting has its own bandwidth and minimum resolvable gap. Its assumption is important for P versus NP. A fixed apparatus has to cover *every subset*. An algorithm handed a formula can choose settings that exploit that particular formula. [Proof, attaining construction and relation to prior work](research/spectral-isolation.md)

## 2026-11-23 · A device that copies a bit until you connect it to another

Could a determinant calculate the parity we need? Over arithmetic modulo two the determinant counts perfect matchings modulo two. That gives an efficient calculation once we have an appropriate graph. We tried representing each logical bit by two wires, just one of them occupied. Three small matching vertices then give the correct copying rule on every legal input and output. Yet connecting a splitter to a merger erases even the answer on legal inputs. A pair of wires can both be occupied internally. The extra contributions cancel the desired output modulo two.

Lean checks the example and a general obstruction. Arbitrarily many hidden edges and a change of basis on each encoded bit still cannot realize a copy gate that keeps every intermediate output legal. A global transformation of an entire formula into a graph remains a different possibility. [Matching identity and composition example](research/fermion-parity.md)

## 2026-11-23 · The apparatus can choose its own filters. How costly is the choice?

We now have a deterministic procedure for building the filter table from the verifier. At each step it counts the choices that would leave an input uncovered and picks the better next bit. Its final table works for every input of the chosen length. Lean also checks the composed formula on the original binary word. The table is short. Computing the numbers used to select it can involve many more operations.

There is a small way to see where this particular rule runs into trouble. From any formula F, make four satisfiable test formulas. If F is unsatisfiable, the first two candidate settings score 0 and 1. If F is satisfiable, they score 2 and 1. Even keeping the expected number of missed inputs from rising forces the first choice to reveal the answer to F. Yet the same two-row table covers all four test formulas in either case. This leaves open a way to find a good table by a different rule. [Construction, exact first-bit calculation and bypass](research/conditional-isolation.md)

## 2026-11-23 · A chain that hides exactly one unit of the answer

Fix the spins at the ends of a line, and charge one unit whenever neighboring spins disagree. Equal endpoints admit a configuration with zero cost. Opposite endpoints do not. Now turn up the temperature until one disagreement changes a configuration’s weight by a factor of 15/16. With eight interior spins, the probabilities of accepting a uniform trial under the two boundary conditions differ by exactly one part in 17,592,186,044,416. Nevertheless, the two partition sums give consecutive integers when we clear their common denominator.

Could the observer improve that measurement by trying nearby temperatures? Lean proves the same lower bound even if the next temperature depends on every earlier flag. Every derivative through order eight also agrees at infinite temperature. With the endpoint supplied as input we can instead calculate the answer directly. This example locates the difficulty in the chosen measurement and gives a check on any proposed inference from measured precision to computational time. [Chain calculation, adaptive experiment and raw-input solution](research/hot-chain.md)

## 2026-11-23 · The exact thermal state can be cheap to sample

At a sufficiently high temperature, take a uniform random assignment and hand it a uniform random ticket. A violated clause slightly reduces the fraction of passing tickets. Keep the first assignment whose ticket passes. The accepted assignment has the exact thermal distribution, and for every verifier in our construction the procedure takes at most two proposals on average. We can make its failure probability after a fixed number of trials as small as desired. Lean checks the sampler and its fair-bit budget.

Where does the verifier’s answer survive? In the exact fraction of all proposals that pass. Multiply its numerator out on the known grid and take a remainder, and we get the number of accepting witnesses. Preparing a sample was a candidate for the expensive part of this experiment. Here we can perform that part directly. The unresolved computation is obtaining the remainder from the original word in deterministic polynomial time. [Sampling law and counting theorem](research/hot-sampling.md)

## 2026-11-23 · Random fields can break ties in a small energy range

Once the feasible family is fixed, choose a small independent integer field for every witness bit. For d bits, weights from 1 to 2d give a unique lowest feasible witness with probability at least one half. The energy range is at most 2d². In a successful draw the first gap is at least one unit. Lean also checks that small site-by-site calibration errors preserve that ordering when their worst combined effect is below one unit.

We can add these fields to the energy of a verifier formula while keeping every satisfying assignment below every unsatisfying one. This gives a physically simple way to choose settings. The unresolved step is finding or preparing the low-energy assignment for an arbitrary input. A July 2026 paper determines the sharp worst-case number of successful draws for inclusion-free families. The log distinguishes their result from the bounds checked here. [On-site proof and literature](research/onsite-isolation.md)

## 2026-11-23 · Can an entire running computer fit under a horizon-shaped cap?

Draw any finite region around part of a tape running along one line of a three-dimensional grid. It may have holes or disconnected pieces. From each tape cell it contains, look in the four directions perpendicular to the tape. Each ray eventually leaves the region for good, producing an exposed face. No two of those charges use the same face. A region containing k tape cells therefore has at least 4k exposed faces, while its cells can display exactly qᵏ different tape records for an alphabet of size q.

This gives a direct test of the black-hole analogy. Require the log of the number of possible records in every region to stay below its surface area divided by four Planck areas. For this tape embedding, the cap holds everywhere exactly when one lattice face has area at least the Planck area times ln q. Long thin rods give the necessary direction. At that fixed cell scale the local update still runs every deterministic tape computation and every witness verification tick for tick. The cap is mathematically compatible with both classes. A separation would need an additional constraint on the time to perform the computation. [Geometric proof, simulator and physical interpretation](research/area-simulation.md)

## 2026-11-23 · Two formulas that look identical at every positive temperature

Give a thermal observer every spin from every sample, even at many temperatures. There is still an ambiguity. Add two always-true clauses to a satisfiable formula. In a second copy, add one requirement that a bit be true and another that it be false. Writing each literal twice makes the added clauses the same sizes. The second copy has exactly one additional violation on every assignment. Its zero-energy solutions vanish, yet every normalized probability stays the same.

Lean proves that an overall energy offset is the *only* exact ambiguity when the entire distribution at one known finite positive temperature is available. Probability ratios give all pairwise energy differences. Reading an absolute reference energy fixes the offset. This suggests a more targeted experiment. Give the apparatus the energy of a reference assignment and charge for measuring its probability. [Exact characterization and formulas](research/hot-sampling.md#what-the-entire-normalized-law-determines)

## 2026-11-23 · One field that always breaks the tie

There is a deterministic alternative to drawing random weights. Let each witness bit contribute its place value in binary, then scale the total so that even the largest perturbation is below one half of a clause penalty. This makes every assignment’s energy different. Every satisfying assignment stays below one half, and every unsatisfying assignment stays at or above one. The field is the same for every formula with that many variables.

The distinction between finding the answer and preparing one exact ground state is visible even on a tautology. Its two lowest ranks differ by only one part in 2ᵈ⁺¹. Giving the first rank two thirds of the equilibrium probability requires inverse temperature at least 2ᵈ⁺¹ ln 2 in clause-penalty units. Meanwhile any assignment answers the formula. Lean checks both the usable decision gap and the optimal bandwidth needed for a field that guarantees a resolved winner in every feasible set. [Construction and cooling bound](research/binary-field.md)

## 2026-11-23 · The information already in the room

What changes if a device can consult a fixed bit next to each tape square? In polynomial time it can reach only a polynomial number of those bits. Conversely, one fixed line can contain a separate packet of advice for each input length. Lean checks both directions on an observer with a separate endmarked advice tape. It counts the travel of one service head and gives packet positions that depend only on the length and public clock.

The consequence is unusually concrete. Load the answer to the nth halting question next to position n. A one-head machine can then decide an undecidable unary language in n+1 steps, leaving the tape intact. All of the uncomputable information was supplied in the starting background. This tells us exactly which uniformity assumption we need when translating a finite-density physical device back into ordinary complexity theory. [Physical simulation, advice convention and halting example](research/background-advice.md)

## 2026-11-23 · The missing unit can take billions of flags to resolve

Take ten free spins between fixed endpoints, with a disagreement weighted one half. There are 2,097,152 possible tickets. Equal boundaries pass 88,574 tickets and opposite boundaries pass 88,573. How often must we repeat the experiment to tell the difference? The variance of the common background matters. Even with unrestricted processing of the independent flags, at least 19,767,541,817 are necessary for error at most one third in each case.

We also checked an integer threshold that succeeds within a constant factor of the lower bound. Giving the observer clean qubits with the corresponding square-root amplitudes, and permitting a joint projective measurement, preserves the lower bound. A coherent operation that prepares *and unprepares* those qubits would supply additional access. [Statistical lower bound, upper bound and quantum model](research/thermal-shot-noise.md)

## 2026-11-23 · What if we put the detector next to the hidden boundary?

The billions-of-flags result concerned one particular reading from the whole chain. A spin next to the hidden boundary tells a different story. Hold its other neighbor at zero. With a mismatch weighted one half, the spin is zero with probability four fifths in one experiment and one half in the other. The gap is independent of how many spins lie farther down the chain.

The new readout comes with an explicit decision rule and counted preparation. At defect weight 1−1/q, 12q² clamped observations suffice for error at most one third on either input, and every rule through this interface needs at least q²/36. The nearby spin carries a comparable signal even without clamping. The intervention supplies a simple way to prepare the one free spin. The earlier lower bound therefore depends on where the detector can read. [Local computation, sampling law and threshold](research/pinned-chain.md)

## 2026-11-23 · The arithmetic of a single spin

Give a switch one reference configuration of zero energy when it is off. When it is on, give it one zero-energy configuration per accepting witness. At high temperature it flips both ways often. Its exact odds are a fraction. In the numerator, every excited contribution disappears modulo the chosen integer. The denominator equals one modulo that integer before the fraction is reduced. Consequently, even after cancellation we can invert its reduced denominator and recover the exact witness count.

Three formulas show why a threshold would miss this. Each has one variable and three clauses of the same length. Their switch probabilities are 241/497, 30/61 and 32/63, in increasing order. Their witness counts are one, zero and two. Lean verifies the numbers and the general reduction on the original verifier input. The open operation is reading or computing the pertinent arithmetic digits efficiently. [One-spin decoder and worked example](research/reference-readout.md)

## 2026-11-23 · A remote switch can be evenly split and still be hard to read

In an open spin chain a free endpoint is on exactly half the time. Change the far boundary and that population shifts. At defect weight 1−1/q, with n internal spins, the shift is exactly one part in 2(2q−1)ⁿ⁺¹. Both readings remain near one half. Yet their exact odds distinguish whether the active sector has a ground state, just as the verifier construction requires.

Resolving these two populations from independent samples costs a number of trials proportional to the inverse *square* of their difference. Moving the probe toward the changed boundary increases the signal by an exactly calculable factor for each bond crossed. The chain supplies both an example of a hard remote measurement and a direct algebraic solution from the input. [Spatial dependence and shot counts](research/reference-chain.md)

## 2026-11-23 · How little of the apparatus does the detector have to touch?

The detector can touch exactly one equality bond. We distribute the logical switch through copies and evaluate each clause through checks on at most three spins. When the switch is off there is one zero-energy configuration. When it is on there is one per accepting witness. Breaks in the copy wires contribute at positive temperature, but the arithmetic of the measured odds already accounts for all those excited configurations. The same decoder works.

How long a digital reading suffices? With N spins, C checks and b bits setting the temperature, the reduced denominator of the switch population is at most 2 raised to N+bC. Two fractions with that bound cannot be arbitrarily close. A number of binary places polynomial in the original word length determines the fraction uniquely. Producing those places is the open operation. [Network and calculation](research/reference-readout.md#one-equality-bond-and-a-finite-number-of-binary-places)

## 2026-11-23 · Once the digits arrive, can we decode them efficiently?

Suppose the detector delivers an integer tick and tells us how many binary places it used. We still have to recover the exact fraction behind the reading. Trying every possible denominator would be expensive. Continued fractions do the job in at most 2h+3 candidate checks for an h-place reading. In a small test the decoder recovers 3/7 from 439/1024.

The proof includes the error window, operand sizes and the Euclidean steps. It distinguishes an actual ambiguity at the boundary. If only denominators up to one are allowed, a reading of one half is exactly halfway between zero and one. For the larger caps used by the apparatus, there is no such tie at the certified tolerance. This places the outstanding physical cost before the digital reconstruction. [Decoder and proved costs](research/rational-reconstruction.md)

## 2026-11-23 · Bringing the experiment onto one physical plane

The wires for a verifier formula can now be laid on a square grid. Horizontal tracks carry variable values. Vertical tracks carry the three inputs to each small check. Where two tracks cross they occupy different bits of the same cell. This gives an explicit binary description and a polynomial bound on the number of cells. The spin read by the detector sits at the end of a single bond. Even after counting every excited configuration on the added wires, its exact thermal odds still recover the accepting-witness count.

This brought the original area and precision questions into the same experiment. For each occupied column of a surrounding three-dimensional region there is a top and a bottom boundary face. Four Boolean tracks per planar cell therefore fit a fixed area budget at every input length. For that same grid the full sampler accepts at least half its proposals, and a finite binary record of its boundary-spin probability gives the witness count by an executable calculation. What we still lack is a way to produce the needed reading, or its yes/no consequence, from the input in deterministic polynomial time. [Geometry, decoder and remaining cost](research/planar-verifier-readout.md)

## 2026-11-23 · Can one temperature work for every input?

The first grid needed a different temperature as the computation grew. I tried keeping the penalty for a failed check fixed and lengthening a wire instead. There is a small example you can count by hand. Put one spin between two endpoints and give each disagreement weight one half. Equal endpoints then have total weight one plus one quarter. Opposite endpoints have total weight one. A longer wire brings those two weights closer together by an exactly known amount.

That difference is enough to carry the witness count. All the wires fit on a plane, the detector still touches one ordinary bond, and the enlarged grid still meets a fixed area budget. Each wire can also be sampled by walking along it, keeping the current bit on two of three tickets and flipping it on the third. Even with both endpoints prescribed, at least a third of these walks succeed. The counting signal survives in the equilibrium probability of a spin that can be sampled cheaply. [Fixed-temperature experiment](research/fixed-bath.md)

## 2026-11-23 · A one-transition answer that takes billions of spin readings

I wanted to know whether the measurement cost really applied to the verifier apparatus. We gave it the simplest possible decision. Read the first bit and return it. Two ten-bit words differ at that first bit and agree everywhere else. The machine finishes on its first transition. The two compiled grids have the same dimensions, and their boundary probabilities are provably different.

Someone handed only independent readings of that spin needs at least 31,381,059,609 observations to tell the two cases apart with error at most one third on each. A single wire near the edge attenuates everything the rest of the grid can say. This puts a numerical limit on the inference we can draw from physics. The observation can be extraordinarily costly even when the computation it represents is easy. [Checked example](PhysicalPnp/FirstSymbolControl.lean) · [How the boundary wire attenuates the signal](research/fixed-bath.md#what-independent-observations-can-tell-us)

## 2026-11-23 · Allowing each physical check to drift

The fixed-temperature arithmetic uses an ideal value of one half. A physical instrument also has calibration error. If one check drifts while everything else stays fixed, we can group the configurations into just four piles according to the observed bit and whether that check failed. This gives a bound on how far its reading can move. Adding these bounds over all the checks gives an error budget for the whole apparatus.

The count is still correct if the sum of the calibration errors and the detector error fits within one last-place unit of the specified reading. A polynomial number of binary places suffices, so one last-place unit can be exceedingly small. Keeping the temperature setting fixed removed one engineering demand and let us quantify another. [Calibration proof and tolerance](research/fixed-bath.md#how-accurately-the-checks-must-be-set)

## 2026-11-23 · Giving a quantum instrument access to the spin

Independent observations discard the state after each reading. I tried giving the observer a stronger instrument. It can use a reversible rotation encoding the spin’s probability, undo it, and combine successive calls coherently in a quantum workspace before taking a measurement.

Even this instrument needs at least 88,574 calls for the same ten-bit example. The two probabilities are so close that one rotation can move the candidate states apart by only a small amount. The proof tracks that distance through every operation the instrument may perform. The ordinary first-bit calculation still takes one transition. Here the physical limit depends on which operation delivers information about the input. [Coherent access model and bounds](research/fixed-bath.md#coherent-access-to-the-same-probability)

There is also a way to reach the inverse-gap scaling. Give the instrument the two possible probabilities beforehand, repeat the rotation on a single qubit, and choose a final measurement that rejects the second possibility with certainty. Enough repetitions make the first possibility detectable with probability at least three quarters. The price of this construction is explicit. Both candidate probabilities are needed to set up the measurement. [Single-qubit construction](PhysicalPnp/RotationReadout.lean)

## 2026-11-23 · Can ordinary magnets implement the verifier?

I tried replacing the logical checks with the simplest magnetic preference. Each pair wants to point the same way or opposite ways. Three spins around a triangle can have preferences that cannot all be satisfied. The cheapest arrangement then leaves one bond unhappy. Three triangles sharing the right spins can reach their individual minima together exactly when an AND gate gives the correct result.

This turns the verifier into a public list of signed bonds with a calculable energy floor. A proposed witness can be checked by following the bonds. The harder question is whether *any* witness lets every triangle reach its floor at once. [From gates to ordinary spin pairs](research/ising-pairs.md)

## 2026-11-23 · Two individually fair spins can carry an answer together

Take away every external magnetic field. Now flipping every spin in the apparatus gives a configuration of exactly the same energy. At any positive temperature, even a perfect measurement of the probability that one specified spin points up returns one half on every input. That seemed like a place where the information might have disappeared.

It survives in whether two spins in the same cell agree. One spin supplies a local reference for the other. Their equilibrium probability of disagreement, read to a specified number of binary places, gives the exact number of accepting witnesses. Lean also counts the records physically present in a region. If it contains seven unfixed spins, there are exactly 128 possible local records, however many witnesses the apparatus represents. This puts a concrete limit on an argument from storage density alone. [Unpinned readout](PhysicalPnp/IsingGaugeReadout.lean) · [Regional records](PhysicalPnp/IsingGaugeGeometry.lean)

## 2026-11-23 · What can four spins tell us about five?

Imagine paying four units for each pair of five spins that points the same way. Try every split. The cheapest has two spins pointing one way and three the other. That costs sixteen. Yet we can give an observer probability tables for every group of four spins, consistent on every shared measurement, which predict a cost of fifteen. Even checking the variance of every weighted sum of the five spins fails to expose the problem.

The tell is an integer. The tables say that the total magnetization is always zero. Five signs, each either plus one or minus one, always add up to an odd number. A symbolic algorithm that looks for that parity condition catches the impossible reading immediately. The counterexample tests what local consistency can establish and points to the global information a better algorithm can use. [Five-spin calculation and general odd-size proof](research/ising-marginals.md)

## 2026-11-23 · What happens if we give the observer the wiring diagram?

Someone holding the signed bond list can follow the wires and write equations for the mistakes around each loop. On a tree of triangles, even a long list of independent loops is cheap to handle. Five frustrated triangles joined at single spins have exactly 243 lowest-energy configurations when one spin is fixed. We can get that count by multiplying five small answers. Another shortcut uses the topology of the network. Our verifier graphs can need arbitrarily many handles to draw without crossings, even when their input machine always answers yes after one step. Watching an algorithm struggle with that diagram would tell us something about the diagram. The original word still has its one-step answer. [Counting on the public bonds](research/ising-syndromes.md) · [One-step topology control](research/ising-genus.md)

## 2026-11-23 · Putting the impossible energy on a square grid

Five spins all interacting with one another is a convenient thought experiment. I wanted to know whether its one-unit energy discrepancy depended on putting too many interactions in the same place. We replaced each logical spin with a square patch. A disagreement inside a patch costs a broken ordinary bond. That lets us prove that choosing one sign for the entire patch can never make the best achievable energy worse. Wires from different patches can cross using two spins at that site.

The discrepancy survives with only four unit bonds touching any site. As the patches grow, a method that stores an entry for every pattern it measures needs more entries than any fixed polynomial in the grid's area before it rules out the false energy. Yet summing one spin from each patch and checking parity still catches it. The storage cost depends on what the observer insists on writing down. [Grid, storage bound and short check](research/ising-marginals.md#what-an-explicit-table-must-store)

## 2026-11-23 · A table that passes every odd-sum test

The five-spin example raised a natural possibility. Perhaps checking the parity of *every* weighted sum of spins would catch all impossible measurements. A seven-point drawing gives a case where all the odd-sum tests pass. Each of its seven lines carries four spins. Read any three complete lines and a genuine twelve-spin experiment can reproduce all their pair readings. Now take the three lines through one point and a fourth line that misses it. The readings require that point to be chosen one third of the time. Whenever it is chosen, there is nowhere left to put the choice required on the fourth line.

The contradiction has an energy we can read off. The proposed measurements predict 168 broken bonds. Every physical assignment breaks at least 176, and we found one that breaks exactly 176. A stronger weighted-sum test can expose the problem too. It combines the line conditions into one integer check whose largest coefficient takes 109 bits. Here the geometry tells us why the check works. Finding equally informative checks from an arbitrary verifier is still open. [Four-line obstruction, energy and integer check](research/ising-fano.md)

## 2026-11-23 · How wrong does one reading have to be?

An impossible prediction at infinite precision leaves a practical question. How close can a genuine set of spins come? For the 28-spin table we found the exact answer. Allow each pair reading to move independently. Some pair's probability of agreement must change by **at least one forty-second**. There is a genuine distribution that attains exactly that error on every distinct pair at once.

It takes just 28 equally likely configurations. Choose one of the vectors used to build the drawing. Each spin takes the sign of its vector’s inner product with the chosen one. This reduces every distinct-pair correlation to six sevenths of its proposed strength. The sum of seven squared readings certifies that the original correlations cannot be matched any more closely. We have both a bound on the error and an explicit ensemble that attains it. [Threshold and realizing distribution](research/ising-fano.md#the-exact-measurement-tolerance)

## 2026-11-23 · Our verifier fits on the same two-track grid

The square patches that exposed the false readings also give us a way to represent the original computation. Put one extra bond between the verifier's reference spin and its answer spin. It prefers the two to disagree. An accepting witness can satisfy that preference for free. On a no input the reference configuration still comes within one unit of the known floor. The local routing doubles the difference, leaving exactly two units between the possible lowest energies. The wiring now has the same two-spins-per-site limit as the measurement experiment.

This changes what an instrument would have to do. It can tolerate an inverse-polynomial calibration error on every bond. It also has room for two quarter-unit errors, one in how close the prepared state comes to minimum energy and one in the detector. The hard part is getting the spins into a configuration of sufficiently low energy or predicting that energy from the input. The physical geometry and the readout accuracy now both fit inside polynomial resources. Their bounds alone leave P versus NP open. [Ground-energy construction and calibration](research/two-track-verifier.md)

## 2026-11-23 · Starting two units from an answer

We can now write down a starting orientation for every spin using the input alone. On a no input it is already a ground state. On a yes input it sits exactly two energy units too high. I wondered how much a device would have to tell us about a better state. It can simply name any group of spins whose simultaneous reversal lowers the energy. Following the wiring from that group gives an accepting witness for the original computation. Conversely, each witness gives a group that saves exactly two units, and decoding that group recovers the same witness. [Construction and witness decoder](PhysicalPnp/IsingImprovement.lean)

How near is a state two energy units away? That depends on what we measure. One of two designated patch boundaries must change its majority. With $N$ routed patches, every improving flip has to reach at least $2N+1$ spins on one such boundary. The effect also occurs for a machine that looks at the first input bit and halts in one step. Making its allowed witness longer increases the number of spins that must change, while the answer still takes one step to obtain from the original word. [Distance and one-step control](PhysicalPnp/IsingImprovementRadius.lean)

## 2026-11-23 · Could the wiring itself certify a minimum?

Think of each satisfied bond as a wire that can carry one unit of traffic. Each broken bond asks to send one unit between its endpoints. If all those requests can be delivered at once, any flip that repairs broken bonds must break at least as many good ones. The starting state is then a ground state.

Five spins expose the limit of this test. Two hubs each connect to all three rim spins, giving six good wires. The three pairs around the rim and the pair of hubs make four requests. Every request must travel at least two links, so the six wires would have to carry at least eight units between them. Splitting the traffic evenly actually achieves a load of $4/3$ per wire. Yet examining the possible cuts proves the starting state already has the minimum energy of four. The wiring rule misses a true ground state even with perfectly divisible traffic. [Cut and flow proofs](research/signed-improvement.md#when-routing-can-certify-a-minimum)

## 2026-11-23 · Can a tiny analog signal reveal a witness?

Give every spin a real number between zero and $r$. For each satisfied bond, add the absolute difference of its two readings. For each broken bond, subtract that difference. Imagine sweeping a horizontal level through all the readings and flipping the spins above it. The score of the field is exactly the sum of the resulting cut weights, each multiplied by the distance swept before the cut changes. A negative score therefore supplies an improving flip at some measured level. A rational record can be decoded directly into an accepting word. [Threshold proof and decoder](research/signed-fields.md)

On a yes input the lowest score is exactly $-2r$ for every positive amplitude $r$, however small. On a no input it is zero. The spatial requirement goes the other way. Allowing arbitrary real values at any $2N$ spins, with the other spins held at a common level, can never lower the score. The one-step verifier has both properties. The missing step for a general verifier is choosing which sites should move together from the information in the input. [Support bound](PhysicalPnp/IsingDirectionalSupport.lean)

## 2026-11-23 · Taking the wires back out

Could we make the hard part of our own solver disappear just by reading the circuit diagram differently? On a star with one misaligned leaf, one vertex touches every broken bond. After routing that star onto the physical grid, the number of vertices required grows quadratically with the number of leaves. The flow solver tries all colorings of those vertices, so this is an enormous difference in its running cost.

We can undo that routing exactly. Read the majority on the boundary of each original patch and discard the connecting wires. Every energy-lowering physical change projects to a change on the original list. Any change found on that list can be lifted back, with exactly twice its original energy change. Repairing the one bad leaf solves the star in either representation. On a verifier the same rewrite takes us back to the selector circuit, where the existence of a one-unit improvement is still the original decision. [Rounding, solver and star control](research/signed-improvement.md#undoing-the-routing)

## 2026-11-23 · Five preparations and ten different questions

I tried giving each vertex a genuine quantum state and asking how well each pair could be distinguished. The five preparations use only one flag bit and one qubit. All ten pairwise best readings are attainable, and combining them gives a negative score of $-2/5$. Yet the spin network is already in a ground state. Where did the apparent improvement come from?

Each rim pair wants the qubit measured along its own direction. The table mixes answers from different experiments. Apply one common measurement to every preparation and retain its full distribution of outcomes. Its signed score is always at least zero. This is a concrete limit on using certainty about pairs to infer a global answer. It also specifies which information a device would have to provide for that inference to be sound. [Preparations, measurements and exact scores](research/quantum-cut-readout.md)

We can put a number on the compromise. Even allowing any finite number of outcomes, the smallest achievable worst-pair loss is about **0.201698** in probability difference. One four-outcome detector reaches that limit. It reads the flag and measures the qubit in a basis between the two competing directions. Seven of its ten distinctions are as good as if each had its own instrument. [Exact lower bound and attaining measurement](research/quantum-cut-readout.md#how-close-can-one-measurement-come-to-the-whole-table)

## 2026-11-23 · Two ways to check what the uncertainty bound means

First, I let the experimenter prepare the state four times independently. A simple detector can use the same qubit basis each time and keep the four readings. Across all ten pairs its largest possible loss is now below **0.168**, already better than the best single-copy detector. Repeating the preparation changes the answer to the measurement question. [Exact repeat-measurement calculation](research/quantum-cut-readout.md#what-changes-with-independent-copies)

Second, we inserted the five-spin control beside an arbitrary verifier and routed them together. The input still has an accepting witness exactly when some real spin flip lowers the energy. But if we assign the verifier part a common quantum state and read each bond with its own best detector, the reported score is **$-4/5$ on every word**. We can make the instrument say the same thing for a one-step rejection and a genuine acceptance. The representation still contains the decision. This particular reading discards it. [Verifier padding and explicit rejecting inputs](PhysicalPnp/SignedCutQubitPadding.lean)

## 2026-11-23 · How many answers does it take to find a word?

Suppose the device answers only yes or no. I can still recover a witness without asking it to show me a spin configuration. First ask whether any word of the maximum allowed length works. If the answer is no, try the next shorter length. Once a length works, try a zero in the first open position. A no now tells me to write a one. Repeat until the word is complete, then run the original verifier on it.

The accounting came out exactly. With a cap of ten bits, every path uses eleven replies, including when only the empty word works and when nothing works. No reader whose only evidence is those replies can always use ten. There are 2,047 possible words and one possible report of total failure. On the physical grid each question fixes the prefix and at most two markers indicating where the word ends. Every question still asks the device to find out whether a lower-energy configuration exists under those constraints. [Algorithm, clamps and information bound](research/witness-experiments.md#exact-length-questions-on-a-fixed-device)

## 2026-11-23 · What changes if all the detectors must fire together?

Imagine sixteen candidates. I can ask whether any chosen group contains an accepting one. With all the questions fixed in advance and any nonempty set of accepting candidates allowed, fifteen questions are necessary. If I can wait for the first answers, six suffice. Divide the candidates into four groups of four and test three groups. I now know a group that contains an answer. Testing three of its four members locates one. An observer with a unique four-bit witness has another option. Four simultaneous coordinate questions read it directly.

A real verifier also gives us the formula itself. I tried using the answers to parallel experiments as *candidate words*, then checking them against that formula. This works whenever one experiment has filtered the solutions down to a single survivor. Lean now connects that observation to a filter table shared by every input of the same length. Getting the table ready and deciding each experiment still cost work. The difference matters when interpreting a lower bound based on the number of detectors. [Round budgets and parallel witness recovery](research/witness-experiments.md#what-simultaneous-tests-can-distinguish)

## 2026-11-23 · Can a few extra measurement ports replace an exponential bank?

I compared two ways to read *all* the witnesses. First imagine that a hidden set consists of the one-bit neighbors of a word. It might also contain the word itself. Any partial pin that admits the center and leaves a single bit free also admits one of its neighbors. Only a pin specifying the entire center can tell the two cases apart. If I must fix the bank of questions in advance, I need one full pin for every possible center. This already happens with at most $d+1$ witnesses of $d$ bits. [Physical controls with equal clause lengths](research/witness-experiments.md#why-the-extra-circuitry-matters)

Then I gave the same device some extra wires. Each assignment now writes down several short arithmetic checksums. If there are few witnesses, each witness has at least one checksum that distinguishes it from every rival. I can issue a predetermined, polynomial-size collection of questions about those checksums and recover every accepting word. Each setting addresses only three or four patches on the enlarged design. The extra wires preserve the exact witness count. The expensive operation still facing the device is deciding whether a matching low-energy state exists. [Design, proof and costs](research/witness-experiments.md#a-uniform-experiment-for-sparse-witnesses)

## 2026-11-23 · Testing the physical representation on raw SAT inputs

A short formula can contain a variable whose numerical name is enormous. A verifier that reserves a cell for each possible name could spend exponential time before checking a single clause. We avoided that cost by asking the witness to mark one or more true literals in every clause. The tape head checks that opposite signs never select the same name, including names spelled with different numbers of high-order zeros.

Lean now follows the actual head movements through every input, including malformed strings, and proves a quartic time bound. An energy-lowering cut on the corresponding physical device gives back the marking. From it we can construct an assignment and check it against the very formula the parser read. [Raw input, clock and recovered assignment](research/raw-binary-sat.md)

## 2026-11-23 · How far uphill can an easy yes input be?

I added two groups of spins to the verifier. Each group copies one endpoint of the bond that announces acceptance. In the starting state every group is aligned. To reach a lower energy, at least one whole group must reverse. Even if the device changes the routing wires in any order it likes, a single physical flip can change at most one decoded bit. In a group of five there is a moment when two bits have switched and three have stayed. Counting the broken bonds proves that the physical device must first climb at least **22 energy units above its starting state**.

The original machine can accept in one transition. I can make the barrier arbitrarily tall without changing its answer. On the logical circuit I can even sum out every added spin at positive temperature. The same factor cancels for every original configuration, leaving its equilibrium statistics unchanged. The barrier measures a real cost for one way of preparing the state. It also shows why that cost alone cannot settle P versus NP. [Construction, path proof and exact cancellation](research/activation-barrier.md)

## 2026-11-23 · Counting visits to the top of the barrier

An energy hill alone leaves out an important number. There might be very many ways to reach its top. We counted those opportunities explicitly for a device that chooses a spin and resamples it from its neighbors. For the five-spin control, at a specified system-size-dependent temperature, the probability of reaching *any* improvement within 1,023 updates is at most **1 in 4,096**. Each update reads at most four neighboring bonds.

I also checked what happens if the temperature stays fixed. On the dense logical graph, the barrier grows faster than the total number of bits, and the probability bound stays exponentially small. Routing that graph to the two-track lattice introduces many more spin configurations. The present fixed-temperature argument stops there. Sharpening the count of accessible configurations would address that physical question. [Preparation bounds and temperature assumptions](research/activation-barrier.md#finite-preparation-time)

## 2026-11-23 · A warm lattice can miss a witness it still remembers

I found a way to count errors on the routed lattice at a fixed temperature. Picture a spin pointing up with all four neighbors pointing down. Flipping that one spin repairs four bonds. One such defect already puts a configuration above the energy at which the verifier can announce a witness. The layout has $N^3$ disjoint places where this can happen, each with a positive chance of hosting a defect even after we learn everything outside it. Lean now bounds the probability of an energy reading below the reference by a quantity that falls exponentially in $N^3$.

Does that mean the lattice has lost the witness? I tried reading the same set of configurations two ways. Start with a known model and allow every one of those interior centers to flip. At one fixed temperature the energy succeeds with probability exactly $(16/17)^{N^3}$. The boundary votes recover the entire original model on every configuration in this experiment. This changes the question worth pursuing. Can an ordinary algorithm use the public formula to prepare or compute the right boundary votes without already knowing the witness? [The two readouts and what was assumed in their preparation](research/thermal-defects.md)

## 2026-11-23 · A hundred bits and two ways to read the answer

I wanted a control where the physical search could be slow even with an honest clock and no spare witness bits. Take a word of 99 zeros followed by one last bit. A two-state machine remembers what it last saw, reads the delimiter, and returns the answer. That takes 101 transitions. Any correct machine on our tape needs to reach the end, since appending one more bit can reverse the answer.

On the compiled lattice I let a uniformly chosen spin update at every step. The reader sees whether the energy has improved after each update, and can use the entire history of those answers. Lean now proves it needs at least $10^{23}$ updates to tell the two possible words apart with error at most one third on each. Early in the run, too few selector votes have changed. Later, many small defects can keep the energy above the reference even on a yes input. The striking part for the P versus NP investigation is that we know exactly how easy this decision is with access to the original word. [The experiment, the numerical bound, and exactly what the observer can see](research/last-bit-readout.md)

## 2026-11-23 · How many digits would a different instrument need?

The rare-event calculation raised a different possibility. Suppose an instrument could return the probability of seeing an improvement directly. How accurately would we need to read its display? On a yes input at least one ground state supplies a witness. If the device has $S$ spins, that state is at least as probable as the average of its $2^S$ possible configurations. On a no input the improvement probability is exactly zero. That gives a decision threshold using only $S+2$ binary places of absolute accuracy.

The layout has polynomial area, so this is a number we can afford to *write down*. Lean also verifies what it would mean to *compute* which side of the threshold contains the reading, starting from the ordinary binary input. A deterministic polynomial-time method that works for every bounded verifier would prove P = NP. We have an exact sum for the reading and an exponential lower bound for a particular way of trying to observe it. The question of a faster calculation using the public structure of the sum remains open. [From a finite display to a precise complexity question](research/thermal-defects.md#how-many-digits-can-decide-the-input)

## 2026-11-23 · Does a hundred-trillion-place reading contain that much information?

I tried two displays for the same physical probability on the same 100-bit inputs. On the first, each tick represents one fixed increment, and the meter may err by one tick. Lean proves that a display promising a reliable decision this way needs at least **100 trillion binary places after the point**. With a coarser increment, the instrument is allowed to give exactly the same reading on both inputs.

On the second display, zero gets its own code, and a nonzero reading reports a power of two within a factor of two of the probability. **338 bits suffice**, including the information needed to recover that approximate magnitude. This encoder starts with the probability already known. An instrument built from the raw word would still have to produce the correct code for zero. The distinction matters for a density argument. The large bound comes from demanding uniform absolute accuracy across the scale. The hard computational question survives in obtaining the reading in the first place. [Both specifications and the Lean comparison](research/last-bit-readout.md#reading-a-probability-instead-of-waiting-for-a-hit)

## 2026-11-23 · Can both meters give a positive reading?

The earlier readout needed to tell zero from a very small probability. I tried a different measurement. Give every possible spin configuration some weight, add up all its weights, and compare that total with a known positive calibration. Repeating every bond on the same two spins makes the comparison robust. Even when **both** meters err by a factor of two, their ratio decides whether a witness exists.

Repeating a bond consumes a physical resource. Could a box of hidden spins reproduce the stronger bond while exposing one ordinary terminal? Flipping the terminal side of the box changes only the bonds crossing its boundary. At the temperature in this test, a box imitating $m$ copies requires at least $m-4$ crossing bonds. Four contacts can imitate at most eight copies under the stated tolerance. Giving the box more interior volume cannot raise that bound. [Positive readings and the interface calculation](research/positive-partition.md)

## 2026-11-23 · What if we build more devices instead?

Putting the extra bonds on separate devices lets each spin keep its original degree. I tested this on a path with 100 bonds. Equal endpoint bits can satisfy every bond. Opposite bits force a defect somewhere. At a warm temperature the defect's effect on the total is so small that even $10^{84}$ independent paths can still give the two cases the same permitted factor-two reading. Increasing the strength on the *same* spins and making *separate* copies have very different physical prices. The public path is easy to solve directly. [Independent-copy experiment](research/positive-partition.md#does-duplicating-the-entire-device-preserve-the-advantage)

## 2026-11-23 · What can we calculate from a warm lattice?

I tried calculating the partition sum from the public wiring. Imagine fixing the spins one at a time and asking how likely the next spin was to point down. Multiply those probabilities and you get the probability that every spin points down. We know the weight of that particular configuration simply by counting its broken bonds. Dividing its weight by its probability gives the weight of the entire ensemble.

At the temperature in this experiment, each bond passes on at most one seventh of an error in its neighbor's log odds. With at most four neighbors, that gave us a place to stop the calculation at a certified precision. Lean checks both the arithmetic and the effect of truncating the recursion, including on graphs with cycles. We now have a fast way to estimate this total on the original wiring. The stronger bonds that made the meters decide every verifier also removed the four-contact condition behind this calculation. [Calculation, resources and temperature](research/warm-partition-algorithms.md)

## 2026-11-23 · Move one probe onto the wire

I went back to the two 100-bit inputs with opposite answers. Suppose we can read every spin in every storage patch, then use what we saw to decide which patch spins to pin for a fresh experiment. We can even request a very rare patch pattern. Lean proves that a common reader still needs at least $2^{6{,}400{,}000}/18$ fresh preparations for two-thirds success on both inputs. When the instrument reports just the total partition sum, each input lies within $2^{-38{,}400{,}000}$ of the same reference as a fraction of that reference.

Moving the instrument across the last bond of a wire changes the experiment. It sees one hidden wire spin and the neighboring patch spin. Just 192 independent readings of whether they agree suffice to determine that bond's programmed sign with the same confidence. The signs of certain pairs and triangles of wires, taken individually, even specify the entire energy landscape up to physically equivalent spin flips. We can calculate those signs from the public wiring already. The computational question is how to use them to find the minimum energy. [The two instruments and the recoverable signs](research/warm-verifier-cables.md)

## 2026-11-23 · Does a three-way choice need a frustrated bond?

I tried a storage problem simple enough to know its computational difficulty in advance. Write a choice as one lit lamp among three, and allow any number of hidden spins behind the lamps. In a device whose bonds all prefer agreement, two lowest-energy states obey a sorting rule. Put the smaller of their two spin values into one copy at every site, and the larger into the other. Together those copies cost no more energy than the originals. With three lamps the sorting rule produces a problem. Two legal choices can sort into an all-dark block and a block with two lamps lit.

Lean gives an exact price for avoiding that contradiction. For $b$ independent choices, even after independently reversing the spin labels, we need at least $b$ spins touching all the bonds that still prefer disagreement. A triangle per choice attains the bound. Then I changed how a choice is read. Two spins with a single agreement-favoring bond and opposing end preferences can store precisely three ground configurations, $00$, $01$ and $11$. A reader that decodes those pairs recovers the same choices with zero disagreement-favoring bonds. The problem we asked the hardware to solve includes its output format. [Both devices and the lower bound](research/visible-ground-states.md)

## 2026-11-23 · Can pinning the logical output recover the answer?

Summing all spin configurations together might wash out a signal that becomes clear if we ask the device to accept or reject. I tried splitting the same warm ensemble by the selector that actually decodes a satisfying ground state. Compare a chain in which equal bits must start and end true with one in which they must start true and end false. One has a unique solution and the other has none. They use the same spin addresses. Yet their warm accept-to-reject ratios differ by at most $15\,2^{-L}$ relative to one another, where $L$ is the length of the binary formula. Conditioning on the actual output still leaves an exponentially small signal.

The public wiring tells a different story on this family. Set every variable true and fill in the gates it drives. Each false clause costs four units in the resulting flip, and satisfying every clause saves two units against the public starting state. That one rule produces the improving flip on every compatible chain. It also gives an immediate check on the limit of the rule. A satisfiable formula requiring one variable true and another false defeats both constant guesses. [Selector experiment](research/warm-verifier-cables.md#does-fixing-the-logical-output-rescue-the-warm-signal) · [The physical flip and its score](research/signed-improvement.md#what-the-public-assignment-buys-on-the-matched-chain)

## 2026-11-23 · How far can two-spin observations go?

The two-spin code for a three-way choice raised a question about combining observations. Many pairs can share spins. Could a collection of simple tests then force a difficult decision, even when all the physical bonds favor agreement? For the exact ground energy and an explicitly listed network, Lean gives an algorithm that finds a single ground state satisfying all the pair tests, if one exists. It computes one maximum flow to describe every ground state, then solves the Boolean conditions the observations impose.

Allow a third spin per test and every bounded verifier can be represented, even if the spins have no bonds and all configurations have the same energy. The three-spin gate remembers whether a clause has already been satisfied. It has three allowed rows whose bitwise majority is forbidden. Every two-spin test preserves that majority operation. Lean proves that even adding arbitrarily many hidden spins with agreement-favoring bonds cannot reproduce this gate on its three visible ports. A proof about P versus NP would have to address algorithms that change the encoding or process the original clauses directly. [The solver, the gate and the physical hypotheses](research/ground-readout-arity.md)

## 2026-11-23 · Eight tape moves on the same inputs

I checked the clock on the equality-chain control. With ten equality links the two inputs are exactly 395 bits long. They share the first seven bits. The eighth tells us whether the far endpoint must agree with the first. An ordinary one-head machine reaches that bit and decides in eight transitions. Any machine correct on both inputs needs all eight on each. That decision concerns the very same physical improvement for which we have an explicit flip.

Give a reader the common lattice layout and repeated access to all its storage patches. Let it choose a new pinning experiment after every observation. With fresh warm equilibria it needs **more than $10^{117}$ preparations** to be right two thirds of the time on both inputs. We now have a physical readout lower bound, an exact ordinary decision time, and a constructive yes answer on the same growing family. [Compared inputs, machines and instruments](research/warm-verifier-cables.md#does-fixing-the-logical-output-rescue-the-warm-signal)

## 2026-11-23 · Can a random instrument make up for a missing third spin?

A two-spin test cannot reproduce all eight rows of the three-spin OR gate. I let the reader choose the instrument at random before it saw the inputs. Four instruments suffice to give the right answer at least three quarters of the time on every row. Lean proves that this is the best guarantee when a passing instrument means yes. Giving the reader one more freedom, to reverse the meaning of the light for a chosen instrument, raises the best guarantee to five sixths.

Then I required every positive result to be trustworthy. On five independent gates the best guarantee drops to $32/243$ for a legal assignment. Even sharing all the hidden spins and random choices cannot improve it. The gap comes from three specific valid settings at each gate. Any instrument that accepts all three somewhere in that gate also accepts a majority pattern that the gate forbids. [One-gate error and the many-gate cost of certainty](research/ground-readout-arity.md#what-can-a-randomized-binary-readout-guarantee)

## 2026-11-23 · What does a second reading buy?

I gave the reader a hundred switches of the same kind. Each switch has two inputs and an output that should equal their OR. Somewhere among them there might be a single wrong output. The reader can build a different instrument after every answer. Each instrument gives one yes-or-no answer about the whole board, using any number of agreement-favoring hidden spins and simultaneous two-spin tests. How many answers does the reader actually need?

Lean gives an exact answer of **51 readings**. The first checks that whenever either input is true, the output is true as well. Then fifty instruments each check a pair of switches for the one remaining error, a true output over two false inputs. The lower bound lets the reader change its questions as it goes. Even then, some board takes all 51 readings. The same argument gives four readings for five switches. [Physical instruments and exact optimum](PhysicalPnp/GroundReadoutGateOptimal.lean)

I also let the reader guess or stop early. If it must reach two-thirds accuracy on every board, then on 5,400 switches it still needs at least 100 readings on average. That average draws from three legal settings at each switch and includes the reader’s own random choices. A single bad output can hide among the switches the reader has learned nothing about. Someone holding the actual bits can check the switches in one pass. Our ten-state tape machine reads the polarity and three gate bits and takes exactly 401 transitions for a hundred switches. The open question for SAT is whether an ordinary algorithm can always decide in polynomial time whether a formula has any satisfying assignment. [Randomized readers and the hard input distribution](research/ground-readout-arity.md#what-if-the-reader-can-ask-more-questions)

## 2026-11-23 · Choosing the flip from the public clauses

I went back to a question the physical reader never faces. If we have the formula itself, can we use it to choose which spins to flip? For every formula with at most two literals per clause, we now have a rule that finds an energy-lowering flip whenever one exists. It first solves the conditions on the original variables, then turns the resulting assignment into a flip of weight $-2$ on the actual routed lattice. Arbitrary cycles and contradictory unit clauses are included.

The same rule can try a wider formula by retaining the first two literals of each clause. Its first failure is small enough to see by hand. Require at least one of $x,y,z$ to be true, then force $x$ and $y$ false. The two-literal search says it found nothing. Setting $z$ true supplies both a satisfying assignment and a physical improvement. This gives us a concrete test for any proposed way to select which literals to keep. [Construction, running cost and counterexample](research/signed-improvement.md#can-the-public-clauses-choose-a-physical-flip-beyond-the-equality-chain)

## 2026-11-23 · Can a distribution point to one assignment?

I returned to those same three variables and counted how many clauses each assignment breaks. Of the eight possible assignments, one breaks none, five break one and two break two. That tally suggests a way to make the solution visible. Give zero weight to assignments that break two clauses, and use a score that is automatically zero when exactly one clause breaks. In this example the one remaining contribution belongs to the answer.

The program can discover that weighting from the clauses. It can also ask whether the positive contribution survives when the next variable is set to false. Following those answers picks $x$ false, $y$ false and $z$ true. One additional moment certifies that the count is exactly one. On a different three-variable board, where each possible assignment breaks exactly one clause, the same check certifies zero. A failed witness search and a proof that no witness exists now have separate outcomes. [Witness, count and checked examples](research/clause-energy-moments.md#finding-a-witness-and-recognizing-an-exact-count)

## 2026-11-23 · A hundred switches hide in a simple distribution

Suppose every switch has one desired setting. How much work does the energy filter do before it finds that setting? On a hundred switches its first successful polynomial has degree fifty. The clause-tuple expansion for just its highest moment makes $10^{202}$ visits on the unit-clause version. Changing the wiring into a connected ring of three-literal clauses preserves the whole distribution and the degree threshold.

On the ring there is a much cheaper question to ask. Each switch occurs eight times with its desired sign and four times with the other sign. Count the signs in the file and all hundred switches are set correctly. Collecting the algebraic terms explains why this works. The interactions from the four clauses at a site cancel, leaving one penalty for a wrong bit. The physical observable made the example expensive, while the public wiring gives an exact answer. [Ring construction, sharp threshold and alternatives](research/clause-energy-moments.md#how-much-degree-and-precision-can-the-observer-need)

## 2026-11-23 · When every moment can give the same reading

I tried a different limit on the observer. Give it as many moment orders as it wants, but allow a small error in each. Start with a hundred positive unit clauses that force every variable true. Add one clause containing all hundred variables. All-positive signs in that clause accept the forced assignment. All-negative signs rule it out. Every variable address and clause length stays the same.

Only the all-true and all-false rows change energy. Under a uniform choice of assignments, two extremely rare rows determine the difference in every reading. Even if the observer requests *every* normalized energy moment, a common set of answers fits both boards at absolute error $2^{-101}$. Someone holding the formula can read the signs of the final clause and decide immediately. This gives a concrete reason to ask which information reaches the observer before treating a physical precision limit as a computational one. [Matched inputs and simultaneous error bound](PhysicalPnp/ClauseMomentPrecision.lean)

Would recording the exact energy on every draw help? On this pair, even the best use of the whole record needs more than $2.1\times10^{29}$ independent uniform draws for two-thirds accuracy on both inputs. On the older equality chain the obstruction is different again. Over 100 spins, the first 100 positive-order energy moments agree **exactly** between the satisfiable and unsatisfiable formulas. Order 101 first distinguishes them. The eight-transition tape decider still recognizes the same pair. [Optimal use of repeated readings](PhysicalPnp/ClauseMomentSamples.lean) · [Exact chain calculation](PhysicalPnp/EqualityChainMoments.lean)

## 2026-11-23 · Moving the probability toward the answer

Once the uniform observer had failed even on easy formulas, I tried changing how the assignments were prepared. How accurately would a device have to favor each bit if its fields pointed toward a solution? For a hundred clauses the worst case takes eight fractional bits of probability per site to bring the average below half a violation. With fewer than half a violation on average, more than half the draws satisfy the entire formula. Given the biases, the computer can also find a witness deterministically by fixing one bit at a time and preserving the low mean.

There is a physical version using only unit bonds. At a bath temperature where one broken bond has relative weight one half, attach a bit to eight pinned neighbors. The ratio of wrong to right weight is one to 256. Eight contacts suffice in the worst case for a hundred clauses, and seven can fail. Arbitrarily many hidden spins behind the contacts cannot raise the reliability of that single terminal beyond the bound. This gives the hardware requirement a definite answer. The open computational question is how to choose which way to pin the neighbors. [Physical model and sharp budget](research/product-field-preparation.md#contact-limits-at-a-fixed-temperature)

## 2026-11-23 · Can the fields find their own settings?

On the connected ring, counting literal signs programs the correct fields directly. I then tried a rule that needs less knowledge of the wiring. Move whichever fields lower the expected number of mistakes. An equality path defeats this rule. All its variables should be true, yet starting with every true-probability at one eighth, changing any proper group makes the mean worse. Flipping every probability to seven eighths makes it better.

The problem survives small coordinated adjustments. Even if all the fields start moving together, the first to reach one quarter incurs a measurable energy increase. The next target is a way to infer useful collective changes from the clauses with a cost bound that also covers no-instances. [Exact trap and limits of the rule](research/product-field-preparation.md#can-the-mean-guide-the-choice-of-fields)

One shortcut already works without being given a model. On the earlier three-variable formula, start from the **wrong** all-false assignment and give every bit a one-in-seventeen chance of being true. The expected number of violations falls below one. Following the conditional means finds $z$. The same idea works for a growing family with one long positive clause and one fewer negative unit clauses. A single setting computed from the length suffices. This is a control for recognizing when a cheap initial guess is close enough to extract a solution. [Computation and growing-family proof](research/product-field-preparation.md#how-many-settings-must-the-controller-distinguish)

## 2026-11-23 · Which switches should move together?

I tried reading the clauses as instructions about groups of switches. Four three-literal clauses can require an odd number of three switches to be on. Adding their energies makes the individual switch terms cancel. This calculation can be done from the input, before choosing an assignment. When several surviving instructions disagree, the problem becomes finding the cheapest set of instructions to disobey. [From clauses to parity preferences](research/parity-decoding.md)

On a board of 100 switches whose wiring includes a reversible three-switch gate, the clauses reveal 103 group preferences but only three independent consistency checks. An eight-entry working row is enough. Across the entire search the program fills 832 entries and reads 1,648 predecessor entries. It recovers the unique assignment. The earlier energy-moment test needed degree 50 on the very same board. This comparison gave me a reason to keep looking at the wiring even when the energy distribution looks expensive to measure. [The two calculations on the same input](PhysicalPnp/ClauseParityWork.lean)

## 2026-11-23 · How expensive is it to keep every witness?

Take 100 pairs of switches and ask that at least one switch in each pair be on. Turning every switch on gives one answer immediately. There are also $3^{100}$ different satisfying assignments. I tried giving a parity device as many hidden switches as it wanted while requiring it to preserve access to every one of those answers. If both the measurements and the visible readout are affine binary functions, the device needs at least $3^{100}$ distinct allowed error patterns. When it has at most 1,000 measured parities, there is a particular satisfying assignment for which every accepted hidden configuration has error weight at least 24. This is compatible with a 159-bit address for each possible answer. [Counting argument, exact threshold and hypotheses](research/parity-decoding.md#what-survives-arbitrary-hidden-spins)

Then I changed the readout. At each pair, let the hidden value `00` report `01`, and pass through the other three values. Now every hidden value reports a satisfying assignment, all satisfying assignments occur, and the device needs zero parity checks. The price is uneven multiplicity. The all-`01` answer has $2^{100}$ hidden representations while the all-`11` answer has one. Requiring exactly one representation per witness restores the lower bound even for a nonlinear readout. This identifies two different physical requirements that can force the same count. [Exact multiplicities of the nonlinear readout](PhysicalPnp/ParityWitnessMultiplicityPairs.lean)

## 2026-11-23 · Can a different reading order save the table?

On the star I could move a leaf measurement next to the measurement that checks it. That lets the device settle each leaf before taking on the next one. Four live possibilities suffice at every point. Reading all the leaves first forces the same device to keep $2^b$ possibilities alive for $b$ leaves. I built the version that discards a partial answer as soon as the unread measurements rule it out. Its actual table obeys these bounds. [Star orderings and executable counts](PhysicalPnp/ClauseWalshStarOrderTrellis.lean)

Then I joined every pair of 100 switches with a positive OR clause. Now every order forces the pruned search to keep at least $2^{99}$ possibilities simultaneously. I wanted to know whether a no-instance would change that result. I added two instructions on switch zero. The first says on. The second either agrees or contradicts it. The same lower bound holds on both boards, and the search tries at least $2^{100}$ branches on each. On the original binary files, the sign that decides between them is the eighth bit. One tape machine reads it in exactly eight transitions. Here the entire calculation can be placed beside a known decision time on the very same inputs. [All-order bound and matched native decision](research/parity-decoding.md#what-one-ordering-can-hide)

## 2026-11-23 · Can the strengths carry the whole problem?

I tried freezing the wiring, the parity each connection prefers, and the meter setting. Each connection has just one bit left to program. It can have strength one or two. The trick is to install measurements in pairs. When a shared guard switch is on, one member counts toward the energy and the other counts against it. Changing which member gets the stronger setting can then express either sign using positive strengths throughout. I put the formula’s constant term on the guard as well, so the meter can keep the same threshold on all files of the same length. [Fixed wiring and the constant bank](research/fixed-parity-hardware.md#putting-the-program-in-positive-binary-strengths)

On the small board, two instructions say “switch on.” Its minimum is −81. Change one instruction to “switch off” and its minimum is −73. Both programs use the same 97 connections. Lean verifies the construction for arbitrary binary SAT files, with a polynomial number of connections and a gap of at least eight on every no-instance. This answers the storage question for this model. The step that could decide P versus NP is finding a sufficiently low-energy state from the programmed bits within a polynomial time bound. [From raw binary files to the meter](research/fixed-parity-hardware.md#one-apparatus-per-binary-file-length)

## 2026-11-23 · Which errors survive the paired measurement?

Two neighboring couplings might drift together, or each might drift on its own. Those experiments gave different answers. If both members of each pair shift by the same amount, they cancel with the guard on. One extra unit guard pin per pair lets every pair drift by as much as one half in either direction, even when different pairs drift differently. The unary pins are calibrated in this experiment. [What the instrument assumes](research/fixed-parity-hardware.md#which-calibration-errors-cancel)

Then I programmed one unit of preference across 100 pairs. Lowering every direct coupling by 1/200 and raising every partner by 1/200 makes the two observable values tie. Lean also proves that every smaller independent error budget preserves the preference. A precision figure for this device has to say which errors may vary independently. [Sharp hundred-pair calculation](PhysicalPnp/ParityGuardDriftLimit.lean)

## 2026-11-23 · How many switches must I be allowed to pin?

I put one positive OR clause on each selected triple of switches. Every board has the all-on solution. Even after someone pins any one or two switches off, turning everything else on still works. Three pins change the question completely. Pin a chosen triple off and turn everything else on. Exactly one clause could fail, the one on those three switches. The eight-unit energy difference tells me whether it was installed. [The physical readout](research/clause-clamp-memory.md#three-negative-pins)

On 100 switches this gives 161,700 independent questions. If I take the original file away and ask a question later, an exact reusable memory needs 161,700 bits. Encoding the program in quantum amplitudes still requires that many qubits for perfect answers, since a query distinguishing any two programs forces their prepared states to be orthogonal. If I can send my question to someone who kept the file, an 18-bit address and a one-bit reply work. This is a case where a horizon-style information limit can give a concrete minimum area, yet every unpinned board accepts immediately. [Memory, area and quantum measurement](research/clause-clamp-memory.md)

## 2026-11-23 · What do two halves need to agree on?

I built two chains of clauses that share sixteen switches. Each chain works on its own and permits 32,768 settings of those switches. If both chains require the same parity, they can share any of those settings. If their parities differ, they have no setting in common. Changing the signs can switch the answer while preserving the length of the file and even the positive and negative counts for each variable. The chain endpoints rule out both constant assignments. [Construction and counts](research/overlapping-clause-repairs.md#two-halves-with-one-shared-parity)

I gave the reader just the binary file. For each set of up to three variable names, it tries the eight or fewer possible local settings. It extracts the parities the surviving settings obey, solves them together, and checks one resulting assignment against the clauses. It works on the whole chain family, including scrambled names and order. The existing energy decoder also handles the sixteen-switch pair in 142 branch attempts on each file. A large number of possible settings at the join tells us little about how hard the decision will be. [Original-file solver](PhysicalPnp/ClauseRepairRaw.lean) · [Measured comparison](PhysicalPnp/ClauseOverlapLadderCensus.lean)

## 2026-11-23 · Can a neighboring clause help with an OR?

For a positive two-switch OR, three of the four settings work. Those three share no informative parity. I added two equalities elsewhere in the file that force the OR's inputs to agree. The first attempt picked both switches off and failed. On the next attempt I asked whether each OR setting could extend to a solution of the shared parity equations. That removed the two settings with different inputs. Both switches had to be on, and the resulting assignment passed every original clause. Taking the equalities away makes the same rule miss a satisfiable OR again. Lean checks both outcomes. [Five-clause test and its control](PhysicalPnp/ClauseAffineFilterControl.lean)

## 2026-11-23 · Can changing the description hide all the parities?

I first tried changing how heavily the energy rewards a clause. Repeating one clause at each of sixteen links preserved every satisfying assignment. The full energy decoder went from two slots per layer to over a quadrillion. Its pruned version was much less sensitive and finished in 1,462 branch attempts. The reader that groups clauses by their names saw exactly the same local possibilities before and after duplication. [Matched measurements](research/overlapping-clause-repairs.md#comparing-the-same-files)

Then I tried making the clause reader itself fail. I gave each occurrence of a variable its own switch. Three one-way implications in a circle force that switch back into agreement with the original. If any switch in the circle is on, all three must be on. Looking at each clause in isolation hides that fact completely. Lean proves that every binary SAT file has an equivalent file where this reader keeps picking all-off, however many rounds it runs. A pinned switch makes all-off fail. I can now use the same files to test whether following paths of implications recovers the equalities before the parity calculation. [Construction and limitation](research/overlapping-clause-repairs.md#an-equivalent-spelling-that-defeats-every-round)

## 2026-11-23 · Which switches describe the same fact?

Following the three arrows worked. I gave the reader the files with all the private switches and had it merge switches proved equal, then reread the clauses under their shared names. On the four-link pair it recovered a witness on one 16,573-bit file and rejected the other. Lean proves this for every ladder size, even if someone scrambles the variable names and the clause order twice, before and after making the copies. The resulting witness extends to a setting of the fixed physical board at exactly its threshold energy. [Raw solver and experiments](research/overlapping-clause-repairs.md#recovering-aliases-before-grouping-clauses)

I could hide an arrow again by writing it as a pair of three-switch clauses. There are seven clauses in the new test and no explicit two-switch arrows. Still, if I read which settings of two particular switches survive, I find that “first on, second off” never appears. That is precisely the missing arrow. I have to ask this question of the original truth table. Its parity approximation has already discarded the answer. Following the three recovered arrows gave the six-switch setting 111000, and Lean verified it against all seven original clauses and the physical cut. [Exact reading and witness](PhysicalPnp/ClauseImplicationTernaryCoverRepair.lean)

## 2026-11-23 · What does it mean to measure two switches?

I made two 288-bit files with exactly the same switches in exactly the same places. One has 896 solutions. The other has none. I let the observer pick a clause and ask whether two of its switches can take any specified values. I tried every such question, 468 on each file. Every answer agreed. There is always a third switch that can satisfy an individual clause. The clash on the no file appears when several clauses have to agree. Holding one shared switch fixed across the file let a binary solver expose that clash for both settings of the switch. [Files, questions and checked decisions](research/local-pair-observations.md#feasibility-inside-a-single-clause)

Then I changed what the meter reads. I isolated one clause and gave its single failing setting three quarters of the weight of a satisfying setting. The chance of seeing one particular switch on became 15/31 on the yes file and 16/31 on the no file. That one frequency distinguishes the two if its error is smaller than 1/62. At exactly that error, a reading of one half fits both. The possible settings had stayed the same throughout. How frequently they occur carried the missing sign. [The eight-state experiment](research/local-pair-observations.md#equilibrium-frequencies-on-one-isolated-clause)

## 2026-11-23 · Can the whole system hide the answer from a pair of probes?

I replaced each logical switch with three physical spins. An odd number of on spins means one, an even number means zero. Each logical setting now has four equally weighted spellings per switch. If I look at any two physical spins, there is always an unread spin I can flip along with one of them. The logical setting and its energy stay the same. Each pair shows 00, 01, 10 and 11 exactly one quarter of the time. Lean checked this for every binary SAT file and every positive rational defect weight. A pair can be taken from anywhere on the board. [Encoding and exact probabilities](research/local-pair-observations.md#equilibrium-frequencies-on-the-entire-system)

This experiment also tells me something about the hardware. A three-variable clause can now touch nine spins. Could ordinary pair interactions alone give exactly these ground states on the same spins? If a distribution on ground states had completely uniform pair readings, a distribution spread uniformly over *every* configuration would have the same mean energy. An average can equal the minimum only if every contributing configuration is a minimum. So a device that gives different energies to different configurations has to give something up here. The construction makes the SAT decision invisible to a pair meter while leaving the signed file and the three-spin parity available to an algorithm. [Physical restriction and proof](PhysicalPnp/PairGroundIdentifiability.lean)

## 2026-11-23 · What do two simultaneous clamps miss?

I tried probing a pair of switches anywhere in the program, then solving all the clauses that became binary. On two 1,489-bit files this gives 2,380 feasible answers apiece. One file has a witness, and the other has none. Each original clause was expanded into six clauses whose overlaps are small enough to leave the binary solver room to satisfy every test. Checking a candidate against the entire no file catches the failure every time. Even the work counter from the one-switch scan differs on these inputs, which matters if an observer can see more than the answers themselves. [Construction, exact tests and costs](research/local-pair-observations.md#what-survives-one-or-two-clamps-across-the-whole-file)

## 2026-11-23 · How many extra spins does local secrecy cost?

Suppose a device must return any stored 100-bit message with certainty, while each pair of its spins looks like two fair coins. I found an exact classical price of 107 spins. Each message must occupy at least one more distinguishable state than the number of physical spins, and seven shared random bits suffice to meet the bound. Moving to qubits changes the price to exactly 100. Twenty rings of five qubits store the message in relative phases. Every two qubits still look completely mixed under any joint measurement. This gives a concrete point where an argument based on the density of classical records stops applying. [Storage proofs and conditional horizon bound](research/pair-hidden-storage.md)

## 2026-11-23 · Where would a cold witness come from?

I put the SAT clause penalties into the ring states and asked what a measurement would actually give back. If the device is already cold enough, one global reading produces an assignment that can be checked against the original input, with probability at least four fifths whenever a witness exists. A measurement confined to any two qubits sees exactly the same state at every positive temperature. The part that could matter for complexity is how to produce the cold state from the signed input. The energy gap and the accuracy of the final reading alone give no running time for that operation. [Hamiltonian, measurement and decision equivalence](research/pair-hidden-storage.md#a-sat-hamiltonian-with-the-same-pair-readings)

## 2026-11-23 · Does the purity cost distinguish hard files?

A closed reversible device starting from a completely mixed 100-qubit register needs 100 pure auxiliary qubits to put even slightly more than half its probability on one specified 100-bit outcome. I tested that bound against an easy SAT instance. Its 100 unit clauses spell out the unique witness, and a six-state reader emits that witness in one pass over the file. The very same purity bound applies. A device allowed to overwrite sites can sample the corresponding cold distribution with 900 fresh fair bits. This comparison identifies which resource a lower bound is charging before using it to draw a conclusion about running time. [Model, sharp bound and positive control](research/pair-hidden-storage.md#paying-for-a-cold-preparation)

## 2026-11-23 · Which switches are worth fixing?

The earlier two-switch tests gave identical answers on an opposite pair. This time I used the signed file to decide where to look next. Pick three names from a still-long clause, try both values of each, and check the binary clauses that remain after three rounds. The reader found the original 010 witness in 11,604,639 indexed operations. Rejecting its matched partner took 332,991,657. I then added independent clauses to see how far that idea could go. On the no files, just keeping $k$ disjoint long clauses alive forces the search to visit exactly $6^k$ leaves at depth $k$, under every ordering. This gives a reproducible test for techniques that claim to remove irrelevant branches. [Reader, measured outcomes and failure family](research/local-pair-observations.md#searching-the-signed-file-after-the-paired-tests-agree)

## 2026-11-23 · Does reading a globally encoded witness need many gates?

Here the word “global” describes how the answer is encoded. On the 100-qubit device the decoding circuit takes four layers and 200 one- and two-qubit gates. Reversing that circuit converts an ordinary sample of the clause energies into the corresponding quantum state. I checked the statement for the full density matrix, including its off-diagonal entries. So for this particular construction it makes sense to focus on producing the right distribution from the input clauses. The final basis measurement already has an explicit small implementation. [Exact circuit and preparation](research/pair-hidden-storage.md#paying-for-a-cold-preparation)

## 2026-11-23 · What does a yes-or-no answer cost if the clauses disappear?

I made two 1,652-bit files that differ in a single sign. Their first 100 clauses spell out a candidate assignment. The last clause either agrees with it or contradicts it. A reader holding the file remembers the first sign and compares it with the last one. One fixed tape machine does this in 1,653 steps. The location of the changed sign forces any correct one-head reader to spend at least 1,649 steps on each file.

I then gave a quantum device a different way to access exactly those constraints. It could test candidate assignments in superposition, with no copy of the clauses. To answer even the yes-or-no question with four-fifths reliability across the 100-bit family takes more than 250 trillion such tests without side information. Allowing a retained memory gives a quantitative tradeoff. For the separate task of recovering the full word with a single coherent test, 98 qubits are both necessary and sufficient, even when the device can prepare arbitrary pure states. This helps locate where a physical lower bound can transfer back to computation. The public signs carry information that bypasses the search entirely. [Proofs, physical assumptions and executable control](research/coherent-search-records.md)

## 2026-11-23 · Which branches are genuinely independent?

I tested a reader that takes a logarithmic number of branching steps and checks the resulting assignments. It returned no witness on an infinite family of satisfiable files. Each independent group of three switches needs a mixture of on and off, so an untouched group defeats the reader’s default setting. The proof gives the exact first depth at which this reader succeeds. Counting branches on unsatisfiable files alone would have missed this failure.

I also tried connecting the groups by clauses that force one switch in each group to match the same pivot. Every switch still occurs with both signs. This time the reader can discover the equalities from the public input and make one shared choice. On the same connected no file, the original method has exactly six to the power of the number of groups leaves at full depth. The revised method decides both members in polynomial indexed work. The next test is a signed encoding where every pair of switches passes all the same feasibility probes. [Counterexamples, repair and its remaining limitation](research/local-pair-observations.md#which-branch-failures-can-the-public-signs-repair)

## 2026-11-23 · How far does one quantum query have to travel?

Two signs settle the 1,652-bit example. If the file supports coherent random access, a quantum device can compare those signs in one query. If the file sits along a line and a signal moves one cell per tick, the decisive sign starts 1,648 cells from the observer. Lean gives the exact physical deadline. No local rule can bring the verdict home earlier, and a rule with 24 states per cell delivers it at tick 1,648. [Query circuit and signal propagation](research/coherent-search-records.md#pricing-direct-access-to-the-literal-signs)

I also checked how much of the memory result survives noise. At its one-query limit, a device recovering every 100-bit word from 98 qubits must receive a pure state for each target. With a 20% chance of substituting completely mixed advice, the fixed device still succeeds slightly more than four times out of five on every word. Exact certainty and a specified error rate therefore impose measurably different physical requirements on the same task. [Rank bound and exact response to noise](research/coherent-search-records.md#uncertain-memories-and-the-equality-case)

## 2026-11-23 · Can a weak distant signal settle the answer early?

The signed chain gave me a file where even direct access has a price. Its 100 independent signs jointly determine whether the two pinned endpoints can agree. Reading pairs of signs in superposition settles the answer with exactly 50 queries. With 49, the average success over all sign choices is exactly one half. The 6,237-bit file also has a one-pass reader. The coherent experiment counts a query once the machine can address the required pair of sites. [Proof and public offset check](research/coherent-search-records.md#a-signed-chain-that-still-costs-queries)

On the separate 1,652-bit example I allowed neighboring qubits to interact and become entangled. The same 1,648-layer deadline holds. I then let each layer deviate a little from a nearest-neighbor operation. To deliver a two-thirds-reliable verdict before that deadline, the deviations must add up to at least one sixth in operator norm. This gives an explicit question to ask of a proposed physical device. How much influence can its actual interactions carry outside the nominal neighborhood in the available time? [Circuit, physical assumption and error bound](research/coherent-search-records.md#entangling-gates-and-the-return-of-the-signal)

## 2026-11-23 · What if the padding hides its own signature?

The 48-clause files that fooled every pair test still contained a recognizable pattern. Four private variables appeared exactly three times each. Reading the signs attached to each quartet recovered all eight original clauses, including any repeated ones. I then added satisfiable blocks that made every occurrence count even. This time the same recognizer found nothing, on either a yes or a no file. Lean proves that any binary SAT question can survive this disguise. On the matched pair each file grew to 33,535 bits.

Some new variables still occurred only once with each sign. Eliminating those variables removes all the private names from these five-clause blocks, even after renaming the switches and flipping their conventions. I’m now looking at which physical measurements can detect padding that leaves the answer intact. A device that counts or samples witnesses could notice changes that a satisfiability test never sees. [Encodings, failed tests and the surviving clue](research/local-pair-observations.md#when-several-signed-tests-fail-on-the-same-public-input)

## 2026-11-23 · Which physical device would actually have to fail?

I can now state a physical version of the open question with the same answer as the mathematical one. Give a line of cells one finite device description and one clock program for all input lengths. The device reads the original word, applies reversible gates between neighbors and reports one bit at the first cell. Lean shows that these devices recognize exactly P. To prove a separation this way, we would have to find an NP language on which every such fixed description eventually gives a wrong answer. So far we have examples that defeat particular readers and probes. The proof now tells us precisely how much further a counterexample must go. [Uniform equivalence](research/coherent-search-records.md#which-depth-lower-bound-would-separate-p-from-np)

I checked what happens if an experimenter can choose the wiring afresh for each length. Even two gates on the same pair of cells can encode an answer through their order. I also replaced a single quantum search query with a pulse whose strength and duration can be varied continuously. On the 100-bit candidate-testing family, dividing the pulse into shorter pieces still leaves more than 500 trillion radians of total phase action necessary without advice. Reading the two public clause signs settles the same files. These experiments isolate two resources that can enter through a physical interface before the proposed algorithm begins. [Gate schedules and pulse model](research/coherent-search-records.md#from-queries-to-hamiltonian-exposure-time)

## 2026-11-23 · How much can a thermometer learn by fixing three bits?

I tried adding clauses that leave a host bit free. At one setting the new block has 27 satisfying private states, and at the other it has 24. A thermal sampler can see that bias. Pairing the block with a copy carrying reversed host signs gives exactly 648 private ground states for either setting. The equality extends to every temperature and every event involving the original variables. A different experiment exposes a limit on such padding. If the host appears an odd number of times, fixing it first to zero and then to one changes the mean number of violated clauses by at least a quarter when the other bits are fair. [Partition and response proofs](research/local-pair-observations.md#which-padding-can-an-energy-measurement-detect)

A pair of eight-clause files made the pin limit concrete. One admits four assignments and the other admits none. Fix any two bits and the mean is exactly one violated clause in both files. Fix all three to 100 and the readings are zero and one. More generally, three-bit readings can recover the complete violation energy of any width-three file. The remaining question is whether those recovered interactions can guide a fast search for a zero. [Matched experiment and identification](research/local-pair-observations.md#how-many-pinned-bits-determine-an-energy-function)

## 2026-11-23 · How many places must the thermometer touch?

I hid the eight parity clauses on three unknown hosts among 100. A shared set of extra clauses makes all 900 physical sites appear in the input. On an unsatisfiable file every reading equals a predictable baseline. On a satisfiable file a reading changes only if the experiment includes the hidden triple. Even an adaptive reader using exact mean energies must try all 161,700 triples to guarantee the verdict when it can fix only three sites. There is a direct check on what caused that cost. In every one of the 93,017-bit files, bit 360 gives the answer. A fixed tape reader can find the sign by following the clause framing. [Proofs and small executable examples](research/local-pair-observations.md#how-many-experiments-find-an-unknown-triple)

Wider experiments change the answer in a way that can be counted exactly. Choose sets of hosts so that every possible triple appears together in at least one set. The smallest such collection is exactly the number of experiments needed. Pinning 99 hosts at once takes just four readings. Omit a different one of four hosts in each reading and every triple is covered. Any three readings would still miss the triple formed by their omitted hosts. Pinning all 100 takes one reading. [Covering argument](PhysicalPnp/ClauseThermalPinCoverLarge.lean)

The area experiment also gives a numerical prediction. Suppose the memory kept between candidate-testing pulses obeys a horizon entropy cap and its area allows twenty bits. Deciding whether a 100-bit candidate exists still takes more than 490 billion radians of total phase action in this model. The bound uses the capacity that the device can actually access. On the same family an ordinary algorithm can inspect two public clause signs. [Area, action and the memory assumption](research/coherent-search-records.md#from-queries-to-hamiltonian-exposure-time)

## 2026-11-23 · What was lost when we kept only the average?

I went back to the 900-site experiment and stopped pinning spins. Each preparation now reports the integer number of violated clauses. In both files the mean is 151. The unsatisfiable file has variance 75, and every satisfiable file has variance 76. The reason is that the satisfiable file adds a parity signal of plus or minus one. Every padding block misses a bit of that parity, so it has zero correlation with the signal. Lean verifies the gap for every number of hosts. On the 100-host family, 1,713,768 independent preparations suffice to decide with error at most one third. [Calibration, sampling theorem and numerical check](research/local-pair-observations.md#what-do-unpinned-fluctuations-reveal)

A separate example goes further. The first 100 energy moments agree on two opposite 100-spin chain inputs, but the parity of a single energy count gives the answer with certainty. Each disagreement between neighbors changes the spin once on the way from the first boundary to the last. No choice of the interior spins can change whether that total is even or odd. [Single-reading proof](research/clause-energy-moments.md#how-much-degree-and-precision-can-the-observer-need)

I also tried using the three-pin readings to find an assignment. On a seven-clause example, the recovered interactions identify which bit conventions make a graph-cut solver applicable. Working from the readings alone, the solver returns the unique witness 101. On a three-bit parity requirement it reports that no choice of bit conventions works, even though a witness exists. That gives us a recognizable tractable class, an actual optimizer, and a small file outside its reach. [Graph construction, measured reader and controls](research/local-pair-observations.md#when-do-the-measured-interactions-yield-an-actual-sat-answer)

## 2026-11-23 · Could identical memory experiments tell opposite stories?

I gave a tape machine a memory that answers a yes-or-no question about any binary address. The machine still has to write every address bit. In one memory, a verifier can check that a length has a marked address by reading an address supplied as its witness. A deterministic search can be made to fail at arbitrarily large lengths. A second memory stores the answers to questions about its own verifiers. That definition is consistent because each stored question can refer only to shorter addresses. In this second model every polynomial-time verifier has a polynomial-time decider. [The two constructions](research/oracle-boundary.md)

The part that surprised me was how much prior observation both constructions allow. Start with any actual memory and perform any finite list of adaptive tests. Both models can reproduce the full transcripts, down to which addresses were tried and when each test stopped. This is a concrete instance of the classical relativization barrier. It indicates what a physical account must explain about the device beyond those observations. On the positive construction, an ordinary polynomial-time method for computing its addressed bits would give an ordinary polynomial-time decider for every NP language. The proof pays for writing each address on the original one-head tape. Computing the reply is the unresolved step. [Finite observations](PhysicalPnp/PaddedOracleBarrier.lean) · [Transfer to ordinary P and NP](PhysicalPnp/PaddedOracleOrdinary.lean)

## 2026-11-23 · How expensive is it to fill a small memory?

A sparse memory has at most one marked word at each address length. Through length 100, I can describe the whole table in 5,151 bits. Each row starts with a flag saying whether there is a mark and then has room for the marked address. Reading the flag for length 100 from an already prepared file takes a fixed tape machine polynomial time. Building the same file from individual yes-or-no lookups has a different price. If every answer is no, a builder must check all $2^{101}-1$ possible addresses through length 100. One skipped address could change a flag without changing anything the builder saw. [Directory, reader and matching preparation bound](research/oracle-boundary.md#how-much-memory-does-the-sparse-oracle-need)

Both memories from the previous experiment now have finite programs that compute their bits. The program that separates the relative classes actually returns just `000` at length three and `0000` at length four when started with no prior marks. The other program computes opposite answers for two test verifiers at addresses 81 and 257 bits long. Termination takes away one possible explanation for the separation. The cost of answering at arbitrary lengths is where the ordinary P-versus-NP question reappears. [Executable constructions and controls](research/oracle-boundary.md#can-both-memories-be-generated-by-finite-programs)

## 2026-11-23 · Could a quantum probe see what the classical tests missed?

I allowed a single probe to place some amplitude on every finite word, however long. This initially removes the simple argument that an experiment has a longest address. But a normalizable state has only a small amount of probability in a sufficiently distant tail. The amount can be made small enough for every step of any *specified finite collection* of experiments. Lean checks that one pair of memories with opposite relative P-versus-NP answers then produces final states as close as desired on all those probes. With a bound on the expected address length the proof gives an explicit cutoff. [State-distance and readout bounds](research/oracle-boundary.md#can-quantum-observations-tell-the-two-memories-apart)

There is a way to tell any particular pair apart. Hand the experimenter an address at which the memories differ. Preparing that exact address and reading the reply gives opposite outcomes with certainty. Its address-measurement entropy is zero even when the word is very long. This comparison makes the physical question more specific. A limit on uncertainty by itself does not pay the cost of finding the address or transmitting its bits. [Certain one-query control](PhysicalPnp/OracleCoherentKnownAddress.lean)

## 2026-11-23 · How many bits are in one probability reading?

There is a sense in which one probability really can hold the answers to infinitely many questions. Number the binary addresses starting at zero. Draw address $i$ with probability $2/3^{i+1}$ and ask whether it is marked. The probability of hearing yes has one base-three digit for each address. An exact comparison with one half reveals the first digit. Rescale the remainder and repeat to read any later digit. The same law comes from a quantum superposition or from tossing pairs of ordinary fair coins until they differ. Four fair tosses on average select an address. [The probe, the decoder and the coin experiment](research/oracle-boundary.md#can-a-single-exact-probability-represent-all-memory-bits)

A laboratory gives an outcome on each run. If the two candidate memories differ only at `000`, the fixed probe's yes probability changes from zero to $2/6561$. Even a randomized decision based on the accumulated outcomes needs at least 1,641 independent trials for two-thirds reliability on both memories. A reader told to query `000` gets the answer in one go. This is a concrete instance where an exact mathematical representation is available and the cost reappears in what can actually be learned from it. [Sampling proof](PhysicalPnp/OracleCantorShots.lean)

## 2026-11-23 · Can reversible relabeling rescue an attractive spin model?

A three-literal OR accepts seven of its eight assignments. Suppose we want all those assignments to appear as visible words of a ground state, allowing hidden spins, arbitrary unary fields and tests of two spins at a time. In the attractive model, as soon as one visible word is impossible, some pair pattern is impossible. At least a quarter of all words have that pattern. A reversible relabeling can change all the names of the assignments, but it preserves how many there are. Seven eighths falls in a genuine gap. One attractive bond attains the three-quarters bound. If we only want the SAT answer for this clause, one satisfying assignment suffices. The gap tells us precisely which stronger physical encoding fails. [Representation and sharp error bound](research/ground-readout-arity.md#how-many-visible-assignments-can-an-attractive-network-allow)

## 2026-11-23 · One SAT language now tests the whole physical model

There had been a gap between writing down a history formula and having one machine actually produce its bits at every input length. A different circuit for each length could hide work in its wiring. The new writer takes one verifier and its two polynomial bounds, then uses one fixed tape program to emit every input clause, transition and output check. Three terminated unary fields inside a binary numeral identify a cell by its time, position and state. That choice lets a tape head write names for neighboring cells with short scans. Lean checks both the physical tape output and the meaning of the numbers recovered by the SAT parser. [Uniform reduction](research/raw-binary-sat.md#a-uniform-reduction-from-every-ordinary-verifier)

This leaves one concrete target for the finite-density, finite-speed reversible line. One uniform device decides every file in the ordinary binary SAT language exactly when P equals NP. Conversely, giving each candidate device and clock a file on which its answer fails would separate the classes. A small reproducible run used one transition table for both inputs. It wrote a 453-bit unsatisfiable file for `0` and a 455-bit satisfiable file for `1`. Both contained twelve clauses, and an independent search checked all 256 assignments of each. The open step is the SAT decision bound itself. [Physical equivalence](PhysicalPnp/ReversibleLineRawSAT.lean) · [Executable control](scripts/CheckHistoryWriter.lean)

## 2026-11-23 · Where do the choices live in a local computation?

I tried counting the places where a space-time history makes a genuine choice. Each interior rule has the form “if these three cells have these states, then the next cell has this state.” A Horn clause can express that implication with only one positive literal. In the actual SAT file, exactly two clauses per witness slot depart from Horn form. Both sit on the initial boundary. In the one-slot control, doubling the depth moved those same two exceptions from a file with 56 clauses to one with 236. Extending the clock further can make their fraction arbitrarily small while preserving the verdict and keeping the reduction polynomial for each fixed exponent. A density argument would need to explain the cost of recovering the boundary choices. [Geometry, counts and reducibility](research/raw-binary-sat.md#can-the-difficult-choices-occupy-only-the-initial-boundary)

One attempted shortcut in the memory construction now has a definite outcome. On a yes input of length $n$, the stage that created the mark fits in $\lceil\log_2 n\rceil$ bits. Could those few bits also be quick to check? A tape machine can try each of the $n$ legal indices, putting it onto the proposed checker's input tape each time. If all those checks were reliable and fast, the whole search would be polynomial. The constructed unary language already defeats that very machine. Lean therefore proves that every proposed polynomial checker for this specific stage index must miss a legal case at arbitrarily large lengths. The possibility of different, longer certificates for the same memory is still open. [Ordinary checker and its paid tape cost](research/oracle-boundary.md)

## 2026-11-23 · Does branching only at the boundary save time?

I gave the solver a way to spend most of its time on the simple part of the file. At each exceptional clause it picks one literal, then follows forced implications until a model or a contradiction appears. Lean verifies its SAT verdict on every raw file. Its measured scan count stays polynomial when the number of exceptions grows only logarithmically with the number of clauses. On the two eight-variable files from the native writer it returned both correct verdicts in five scans each. [Reader and scan guarantee](PhysicalPnp/HistoryHornRaw.lean)

An unused witness exposed the limitation. Even when the source always rejects, every extra witness slot multiplies this reader's branches by six. Three unused slots produced 216 branches and 2,966 scans. For this same rule, Lean proves the scan count beats every polynomial in file length on arbitrarily long rejecting examples, even after the exceptional clauses have been diluted to any of the fixed power bounds above. The source verifier needs one step. A stronger approach would have to exploit what the output actually depends on. [Lower bound in raw file length](PhysicalPnp/HistoryHornSlow.lean) · [Reproducible experiment](scripts/CheckHistoryWriter.lean)

## 2026-11-23 · When copies of the same uncertain bit meet

I tried carrying only the range of possible values at each cell. On a line where each cell takes the exclusive OR of its neighbors, that approach reported a possible yes at 4, 8, 16 and 32 ticks. Every legal witness actually gave zero. The two paths carried copies of the same bit, which cancel when they meet. Lean proves the error at every power-of-two deadline from four onward, including the corresponding ordinary SAT files. The uncertainty was present at just one initial site. [Correlated local histories](research/raw-binary-sat.md#what-if-we-keep-the-correlations-between-cells)

There is also a positive result. For this entire XOR model the empty witness and a single excitation at each possible witness position suffice, at every depth. In a six-slot example those seven physical runs found the answer in 343 updates at depth seven and 448 at depth eight. An independent search over all 127 possible words confirmed both answers. The algebra of the local rule tells which signals can cancel before they reach the observer. [Exact search proof](PhysicalPnp/HistoryBoundaryLinear.lean) · [Reproducible comparison](scripts/CheckHistoryWriter.lean)

## 2026-11-23 · How much room does an increasing gate need?

A gate that can only turn on more outputs sounds restrictive. It can nevertheless simulate any finite cell, tick for tick. Give each logical symbol a distinct pattern of active ports, with no pattern contained in another. Now a gate can recognize an exact symbol just by checking which ports are on. Choosing patterns with half the ports on is the most space-efficient universal encoding. In a small run I used all six pairs of four ports, then checked every one of the 216 inputs to a three-cell rule. For 100 logical bits Lean proves the minimum is 104 physical ports. The extra four have an exact area cost in the line model, and the same cell size works at every input length. [Cell codes and the area calculation](research/ordered-boundary.md#how-densely-can-a-universal-cell-be-encoded)

A different condition really does change witness search. Suppose loading a one dominates loading a zero or leaving the site blank. With increasing gates and readout, the longest permitted all-ones word now dominates every legal witness. One run settles whether any witness accepts. For a six-slot conjunction only one of 127 allowed words accepted, and the maximum word found it in 36 local updates. This applies to verifiers with that loading rule. Ordinary verifiers can encode their input symbols as incomparable states. [Witness theorem and control](research/ordered-boundary.md#an-input-that-dominates-all-allowed-certificates)

## 2026-11-23 · When is it enough to try witnesses with few ones?

I tested a different way to cut down the search. Suppose acceptance at a fixed length is an XOR of terms, each involving at most two witness bits. Then any yes instance has a witness with at most two ones, even if we have no access to the coefficients. That takes the ten-bit search from 1,024 trials to 56. Testing every allowed length from zero through ten takes 231 trials. Length matters even in the simplest control. Its cell detects whether a bit is present, so the empty word fails and the one-bit word containing zero succeeds. The algorithm returns that word for the original verifier to check. [Proof, optimal black-box count and runnable search](research/raw-binary-sat.md#what-if-we-keep-the-correlations-between-cells)

## 2026-11-23 · What if the port fails again on the next tick?

A cell may distinguish its symbols perfectly under ideal conditions and lose that distinction after one port goes dark. I tried requiring it to recover after a fresh fault on every tick. For two possible symbols, count the ports lit for the first but dark for the second, then repeat in the opposite direction. Both counts must exceed the combined budgets for losses and spurious activations. Otherwise the allowed damage can turn one reading into a subset of the other, and an increasing detector cannot tell them apart for every requested observation. This has a numerical consequence for 100 logical bits. Perfect storage needs 104 ports. Allow one loss and no gains, and 110 are necessary while 111 suffice. If that single flip may go in either direction, at least 113 are necessary. [Proofs and the remaining width gap](research/ordered-boundary.md#what-if-the-stored-ports-can-fail-at-every-tick)

## 2026-11-23 · Can a hard physical storage limit coexist with both P and NP?

I next let the number of faults grow with the cell itself. Suppose a quarter of its ports may fail on every tick, with specified allowances for ports going dark and ports lighting up. Count the distinct logical states a bank of ports could protect. With 104 ports and a total budget of 26, the upper bound is just 27 states. There is a matching construction at other widths. To store 128 states, use 508 ports recording the parities of subsets of seven logical bits. The cell can then recover from 127 faults on every tick. Every smaller width fails the quarter-budget requirement for those same 128 states. [Counting argument and matching code](research/ordered-boundary.md#when-the-error-budget-grows-with-the-cell)

This came close to the kind of backward implication I was looking for. Requiring all readouts of a single cell really does force exponential physical area in the number of logical bits stored there. An ordinary verifier, though, uses a fixed alphabet and spreads a long input across many cells. Its required area per cell stays fixed as the computation grows. Lean checks that the area-capped, noisy line still realizes ordinary P and ordinary NP. It can check a proposed SAT assignment, and a protected polynomial-time device that decides every SAT file would settle P versus NP. [Area, simulation and SAT theorems](PhysicalPnp/HistoryBoundaryQuarterClasses.lean)

## 2026-11-23 · Can one search stand in for every proposed SAT solver?

Imagine giving candidate programs a SAT file and trusting them to suggest just one thing at a time. We ask whether setting the next variable to false can work. A candidate’s answers produce a full assignment, which we can check ourselves. We can afford to be wrong about which program is clever. We run the first few programs for a few steps, then gradually increase both allowances. Lean proves that if P equals NP, this particular search must find a witness by one polynomial deadline on *every* satisfiable file. That gives us a precise target for the other direction. Find a missed yes file for every such deadline. [The fixed search](research/fixed-search.md)

I tried putting the answer at the far end of the file. A row of harmless clauses hides the signs that specify the unique solution. For every reading budget there really is a file that defeats all the candidates tried so far. Even a quantum detector at the near end can do no better than blind guessing about the whole assignment before those signs enter its light cone. Then a simple tape program catches the entire family. It scans to the end and remembers the last sign of the variable it was asked about. The hiding distance buys linear delay in the number of input bits. One polynomial catches every member of the family. [Lower bound and the program that catches it](research/fixed-search.md#hiding-the-answer-from-the-head)

## 2026-11-23 · How small can we make the same physical computer?

This time the cell size and the rule are fixed before we pick *any* guest machine. Programs travel on one row of the computer and their data occupy another. We found an exact price for making all 240 internal states available to every readout while tolerating one-quarter faults. Each cell needs **956 binary ports**. Two different codewords disagree in 240 places in each direction, so 239 lost or spurious signals per cell per tick still permit the right computation. The line can grow with the input. In the rod model this fits a fixed amount of boundary area per lattice face. [Code, area and fault model](research/fixed-processor.md)

Loading the program matters. On the one-bit file for the empty formula, the raw loader leaves the instruction row idle and the answer light dark forever. The same physical rule with a prepared instruction row can reproduce any of the earlier local decisions and verifications, with polynomially many ticks. The initial image is now specified down to its raw input bits. The time needed to install that image on a physical machine is still a separate cost. [Raw control and prepared computation](research/fixed-processor.md#which-complexity-claims-travel-backwards)

## 2026-11-23 · What does the tape spend its time carrying?

Take a file that says “variable 13 is false and variable 14 is true.” It has a solution. Change 14 to 13 and it becomes a contradiction. Both files occupy 27 bits. By making the names longer, we can force any correct single-head SAT decider to spend quadratic time on some contradictory files. It has to carry enough information about the first name across the gap to compare it with the second. A line of neighboring cells reads the same 27-bit file in 42 ticks. The bits move simultaneously, reflect off the file delimiter, and meet their partners as a comparison signal returns to the origin. [Tape and local-reader proofs](research/serial-crossings.md)

I also wanted to make a *yes* answer expensive. Put a complete assignment in each half of a file and require every unit clause in both halves to hold. Matching halves give a unique solution. Every single-head decider spends at least on the order of $L^2/\log L$ steps on some of these satisfiable files of length $L$. We can already read the proposed witness from the first half. Checking that both halves agree accounts for the transport cost, and the parallel reader handles this family in linear time. [The accepting-input experiment](research/serial-crossings.md#making-the-hard-inputs-satisfiable)

## 2026-11-23 · How many qubits does certainty cost for a single comparison?

Suppose the two variable names each contain 100 payload bits. One party holds the first name and a second party already knows the other. With a 16-qubit message, the receiver reports a contradiction with certainty when the names match. When they differ, it reports SAT with probability at least three quarters. Changing the demand to a correct answer every time raises the minimum to 100 transmitted qubits. An 18-bit randomized classical message also meets the three-quarter guarantee. This experiment puts a number on what we give up by demanding certainty, and it identifies the local preparation and travel that a message-width count leaves out. [States, measurements and classical comparison](research/fingerprint-comparison.md)

## 2026-11-23 · What physical lower bound would settle the question?

We can now say what a proposed limit would have to defeat. Start each candidate’s computation on the same 956-port processor. Count every port in the loaded image, then every port in the region of spacetime that can affect its answer. Stop when one candidate produces a witness that passes the original formula. If P equals NP, the resulting count is bounded by a single polynomial in file length on every satisfiable input, even with the allowed faults. If, for each proposed polynomial budget, we can find a satisfiable file that exceeds it before the first witness, that would prove P≠NP. The file may depend on the budget. [Resource definition and implication](research/fixed-search.md#a-physical-resource-with-an-implication-for-ordinary-p-versus-np)

I tested that statement on the files that made the single tape travel farthest. The same file can force a long accepting run on that tape and still give the fixed search a witness within its polynomial port budget. Looking for the last unit that mentions each variable works throughout the family. The open step is to find a reason why every candidate misses a witness before the proposed budget on some satisfiable file. [Matched lower bound and upper control](PhysicalPnp/FixedSearchPositiveRecord.lean)

## 2026-11-23 · Can a long physical history contain more information than the input?

A computation can run for a long time while repeating information it already has. We wrote out the actual port readings, in order, and proved that their binary length equals the earlier resource count. Fix the experiment, its fault policy and its deadline. At length $L$ there are only $2^L$ possible input files, so there are at most $2^L$ different records, however long they are. The original file is enough to describe one record if replay time is free. A density argument that counts distinguishable possibilities therefore has a ceiling of $L$ independent bits. A lower bound on the work needed to produce the record could still grow much faster. [Record contents, replay and the information bound](research/fixed-search.md#how-much-independent-information-is-in-that-record)

Two small files make the distinction visible. A formula with no clauses is satisfiable. A formula with one empty clause is unsatisfiable. Both produce an empty guest-port record at every deadline, because neither has a variable to ask about. The host distinguishes them by checking the candidate against the original clauses. [Executable examples and formal decoder obstruction](PhysicalPnp/FixedSearchPortLog.lean)

## 2026-11-23 · What does it cost to prepare one bit?

Take the two clauses saying that one named variable is false and another is true. At the very first stage of the physical search, the host asks one question when the names match and two when they differ. Those records even have different lengths. We can reconstruct every port reading from a single bit saying which record occurred, provided we fix the noise and give the decoder as much replay time as it needs. Both records actually occur at every positive payload length. One bit is the exact storage price. [The two records](research/fixed-search.md#the-cost-of-preparing-a-one-bit-description)

What does the encoder have to do to *obtain* that bit? It has to distinguish the two records somehow, even if we let it choose its own labels. On an ordinary tape with one moving head, every correct encoder takes quadratic time on some of these files. One fixed program meets that bound. The same family now supplies both an exact capacity in bits and a matching time bound for filling that capacity. [Lower bound and program](PhysicalPnp/FixedSearchPortCompression.lean)

## 2026-11-23 · What happens when we read the same quantum message twice?

A freshly prepared fingerprint passes the test for its own name with certainty. I tried a different name’s test first, recorded its answer, then tested the original name again on the same register. If the intervening test accepts with probability $p$, the final chance of recognizing the original is $p^2+(1-p)^2$, counting both possible first answers. On the two-bit example, the intervening test accepts once in 25 on average. The original-name test then succeeds with probability $577/625$, down from one. [Measurement and arithmetic](research/fingerprint-comparison.md#what-happens-if-the-same-fingerprint-is-read-twice)

This is one way to give “uncertainty” an operational meaning on an actual SAT encoding. It identifies the preparation, the order of the tests and the reading that changes. An algorithm with the original classical file can compare the names directly or prepare a fresh copy, so this loss on one register still leaves the ordinary SAT question open. [Two-name SAT input and available operations](research/fingerprint-comparison.md)

## 2026-11-23 · How much work can we move into preparation?

I let the two holders of the variable names talk before the tape machine starts. They can decide who speaks next from what they have already heard. The second person may write an arbitrarily long cache after the file. Even with those advantages, a fixed reader that finishes in linear time needs the parties to exchange all but a fixed number of the payload bits. If the cache must already contain the correct yes-or-no bit when the reader starts, they need to exchange the full $n$ bits in the worst case. Sending the first name achieves this, and the reader returns the answer after exactly $L+2$ steps on the $L$-bit file. [Preparation model and proof](research/serial-crossings.md#how-much-preparation-buys-a-linear-read)

There is a way to see where the cost goes. Draw $n$ cuts between the two names. Charge each bit that crosses each cut during preparation, and then charge the control information the moving head can carry. Together these must account for at least $n^2$ bits of movement on some equal-name file. Sending one bit across a long distance uses capacity at every boundary along its route. The problem itself still has a quadratic-time tape algorithm and a linear-time parallel reader. [Exact spatial accounting](PhysicalPnp/FixedSearchCrossingTraffic.lean)

## 2026-11-23 · How short can the instructions for finding a witness be?

Our decoder receives the original formula for free. A second, much shorter string tells it which candidate program to try and how long to run it. The decoder assembles the candidate’s proposed assignment and checks the clauses. Lean proves that if P equals NP, one fixed multiple of the logarithm of the file length is enough description space for **every** satisfiable file. Finding files whose shortest successful descriptions beat every such multiple would prove P≠NP. This gives the information question a concrete unit, a specific decoder and a threshold we can try to exceed. [Decoder and separation criterion](research/fixed-search.md#how-short-a-description-can-recover-a-checked-witness)

I tried choosing a witness so complicated that it has no shorter standalone description. We can give that very witness a formula made of signed units. It is the unique solution, yet the formula now tells the decoder which bits to return. A logarithmic description suffices. Delaying access to the signs does produce arbitrarily long files on which a logarithmic description is also necessary. Those examples reach the proposed threshold in order of growth. The remaining question is whether we can force a growing multiplier even when the decoder has the entire formula. [Matched upper and lower bounds](PhysicalPnp/FixedSearchClockedDescription.lean) · [Same-witness comparison](PhysicalPnp/FixedSearchDescriptionControl.lean)

## 2026-11-24 · Does one file have to defeat every candidate?

I found a way to relax that demand. If P equals NP, then for every size cutoff one short program-and-timeout description works on *all* files up to that cutoff. To contradict this, we can let each short description fail on a different satisfiable file. The cutoff has to accommodate all those files, and we have to defeat every constant multiple of the logarithmic description budget. We can already defeat about twice the base-two logarithm of the cutoff, up to an additive constant, on an unbounded sequence of cutoffs. The factor two comes from how the decoder pairs a program with its clock. [Quantifiers and finite bounds](research/fixed-search.md#can-each-candidate-have-its-own-counterexample)

Two six-bit files show the difference. One asks for a variable to be true and the other asks for it to be false. If I get to choose a description for each file, an empty string works for the first and two bits work for the second. With this instruction format, every *shared* description of 29 bits or fewer fails one of them. Most of those programs cannot even address the first symbol of the pinned question. A large constant gap is therefore possible on a trivial problem. The open question is how to make the gap in the logarithmic coefficient grow without bound as the files grow. [Two-file proof](PhysicalPnp/FixedSearchCommonUnits.lean)

## 2026-11-24 · How small can the first counterexamples be?

For a given description budget, I now ask how far out in file size we need to look before every candidate has failed somewhere. Call that minimum size $R(m)$ for a budget of $m$ bits. Its first thirty values are all exactly six. The two signed units already defeat every shared candidate through 29 bits, and every shorter satisfiable file is so short that the empty description solves it. An executable check independently finds the transition from five to six by trying every raw file and every description for four small budgets. [Proof and finite experiment](research/fixed-search.md#how-small-are-the-first-counterexamples)

P equals NP would force this sequence to grow at least exponentially in the budget, at some fixed rate. That turns the remaining question around. Can we consistently find small counterexamples as the candidate descriptions get longer? It would suffice for the number of description bits divided by the number of bits needed to write the cutoff to become arbitrarily large. The padded examples still leave room for an exponential rate. [Exact growth statements](PhysicalPnp/FixedSearchFailureRadius.lean)

## 2026-11-24 · How many installed ports actually change?

I used the positive six-bit unit as a calibration file. Once the processor’s program and timeout are set, I can count the full port record on any formula by multiplying that calibration length by its number of distinct variables. The equality survives the allowed faults. For the P versus NP question we can go further and charge just the ports reserved for data when the machine is prepared. If every polynomial budget eventually leaves every setting with a failing satisfiable file under a shared size cutoff, that would prove P≠NP. [Calibration and separation theorem](research/fixed-search.md#can-one-physical-measurement-price-a-shared-program)

The two six-bit units give a check on what that measurement means. Any one setting that solves both requires at least $2^{193}$ installed data ports in this compiler. I compared the two complete initial data images for that same setting. The questions differ by one sign bit. It switches two banks, changing exactly 960 binary positions across the entire data segment. The other positions keep their values. A huge installation can therefore be evidence about how a program is represented while telling us very little about how much independent information its input supplies. [Port-by-port proof](PhysicalPnp/FixedSearchCalibrationDistance.lean)

## 2026-11-24 · How many failed examples should we save?

If each candidate fails only on its own rare file, the catalogue of counterexamples could be enormous. I tried a different condition we can test on proposed families. If every candidate of at most $m$ bits misses at least one in $B$ members of the family, then at most $B(m+1)$ files suffice to expose all of them. Lean can now check a saved list directly against the proposed size cutoff and every short description. A list with an unsatisfiable entry is rejected. [Counting proof and executable check](research/fixed-search.md#how-many-counterexample-files-need-to-be-kept)

Here is a family where the count works. Write $h+1$ independent signs as unit clauses, giving a unique assignment. Any program that recovers its successful answers from only $h$ retained bits must miss at least half the sign patterns. A small common list then defeats all candidates with that storage limitation. A program that can consult the public formula can recover every sign. The open question is whether we can establish a comparable failure rate for unrestricted candidates on another explicit family. [Storage assumption and the program that escapes it](PhysicalPnp/FixedSearchSharedTests.lean)

## 2026-11-24 · What if reading every sign is enough?

I tried hiding a witness in a chain of agreements and disagreements. The far end is fixed, so the first bit of the witness depends on the parity of every edge sign. A reader that misses a sign must give the same answer on two files whose correct first answers are opposite. Lean counts exactly half wrong among those incomplete reads, even when the reader chooses its next position from everything it has seen. But one ordinary program can scan the chain and recover the entire witness. Requiring information from the far end bought a delay with a polynomial price. [Parity experiment and quantum readout](research/witness-transport.md#what-is-the-first-bit-worth)

## 2026-11-24 · Can travel time defeat programs that see the whole file?

I put two bit strings on opposite sides of the tape and made the first witness bit depend on where they both contain a one. Every file still has a unique solution. I can insert clauses that are always true between the strings. Those clauses change how far the head must travel while leaving every logical answer intact. Counting what crosses each position in that gap gives a failure rate for every sufficiently short program description, even if it can read both halves and remember the whole witness. [The split file and measured crossings](research/witness-transport.md#how-do-tape-motions-become-failed-witnesses)

This improved a bound that bears directly on our P versus NP test. For a description budget of 259 bits, the proved cutoff for finding counterexamples fits in 85 binary digits. At 4,099 bits, the cutoff fits in 1,053 digits. As the examples grow, the ratio can exceed any fixed number below four. We would need arbitrarily large ratios for this approach to separate P from NP. Lean also shows exactly where this construction runs out. A description of at most four times the cutoff’s bit length can already have too much time for the spacer argument. A stronger argument would have to charge additional work after the information has been brought together. [Cutoff proof and limit of the method](research/witness-transport.md#what-would-have-to-change-to-get-past-four)

## 2026-11-24 · Why does the coefficient stop at four?

I wanted to know whether four was an accident of the crossing argument. The test was to approach it from the other side and write a program that actually finds the witness. The clue was already in the search question. Each new question starts with one short clause for every assignment bit fixed so far. A reader can count those clauses to work out which part of the two strings matters now, even with a long stretch of filler in between. One fixed tape program answers every such question. The executable check recovered all 1,364 witnesses in the small census. [How the reader finds the requested bit](research/witness-transport.md#can-one-program-recover-all-the-later-bits)

Lean proves that the shortest working description, including its timeout, uses asymptotically four bits per binary digit of the file-size cutoff. This holds between the cutoffs we chose for the lower bound as well as at those cutoffs. Four is the answer for this family on this machine and encoding. Moving the two strings farther apart makes their comparison expensive, yet a polynomial still pays for all of it. To turn this approach into a separation, other SAT inputs would have to force that ratio past every fixed number. [The exact limit and its physical interpretation](research/witness-transport.md#what-would-have-to-change-to-get-past-four)

## 2026-11-24 · What would reversing the verifier actually recover?

I gave the verifier a public formula, a private guess, and one clean bit for its answer. It can write that answer and run its gates backward until every work cell has its starting value. Someone with the whole device can rewind it and recover the *particular guess that went in*. Someone who receives only the formula and an accepting bit has to supply *some guess that could have gone in*. These are two experiments on the very same gates. [The forward and reverse gates](PhysicalPnp/VerifierProjectionLineClean.lean)

The second experiment reaches the original question. Lean proves that a polynomial-time program able to produce any compatible guess for every reachable accepting reading would give a polynomial-time SAT decider. We keep the formula while the program runs and check its guess against that original file. If the reading was impossible, anything the program writes fails the check. In the other direction, P=NP would give one program that recovers a compatible guess. I’m using this test to ask whether the number of hidden states predicts the cost of finding even one. [Any-preimage equivalence](PhysicalPnp/ProjectedWitnessInverse.lean)

## 2026-11-24 · What can one surviving preparation tell us?

I compared two 606-bit files that both say “this variable must be true.” The first repeats a one-literal clause. Its private mask must mark every copy. The second repeats the literal inside one large clause. Any nonempty set of marks works, giving $2^{201}-1$ choices. One tape program finds a witness for either file in exactly 1,215 steps. Someone measuring the accepting flag from a uniform guess sees an enormous difference in frequency even though the two searches take the same time. [Matched files and measured probability](research/projected-inversion.md#how-many-private-states-can-give-the-same-accepting-reading)

The surprise came when I asked what it means for *only one* preparation to survive on an arbitrary file. Every clause must have exactly one true occurrence. Otherwise I could erase a mark and still get acceptance. There must also be a clause that contains just one literal. If every clause had two or more, every clause would also have a false occurrence, and flipping all the variables would satisfy the file a second way. Setting the forced variable leaves the same question on a shorter file. Lean checks both the procedure that recovers the hidden mask and a test that recognizes this case without counting masks. A uniquely solvable SAT puzzle can still have several physical masks. [Criterion and a three-clause example](research/projected-inversion.md#does-a-single-compatible-physical-preparation-make-recovery-easier)

## 2026-11-24 · How many choices must a hint specify?

I tried a different shortcut for files with several surviving masks. Ask for a setting that makes an odd number of occurrences true in every clause. Algebra can find such a setting when it exists, and an odd count guarantees that the clause is satisfied. The troublesome clauses are the ones with a positive even count in a solution. Each of those already gives at least three ways to place the private marks. Ten such clauses guarantee at least $3^{10}=59{,}049$ compatible preparations. A small physical count therefore limits how many literal choices a hint has to specify before algebra can finish the job. [Search, counting argument and binary hints](research/projected-inversion.md#how-much-search-does-a-larger-compatible-set-require)

There is a way to make the bound exact. Write $(z_i\lor z_i)$ once for each of $m$ different names. The answer is in plain sight. Set them all true. Yet every doubled row defeats the odd-count test, and this particular search has to fix all $m$ names. It has exactly $3^m$ compatible preparations. That gives us an example with a proved difficulty for one recovery method and a direct solution for the same physical file. The open question is still what *every* polynomial-time reader must do when it can inspect the entire file. [Exact depth on the executable reader](PhysicalPnp/VerifierMaskParityBlocksDepth.lean)

## 2026-11-24 · Can a file keep getting larger while almost all private switches stay closed?

I set up one experiment whose rule is fixed before we know whether P equals NP. It tries an ordinary polynomial-time reader on raw SAT files until it finds a wrong answer. It then moves to the next reader. The files contain a longer and longer public padding clause. That clause leaves the answer intact and opens only two extra places where a private mark could go. The first four counterexamples had 12, 40, 1,467 and 354,303 bits. Each reduces back to its tiny original input. Those four challenge the constant readers near the start of the list. [The bounded experiment and its checks](scripts/CheckProjectedInverse.lean)

Lean proves that the experiment reports at most one file of each length. For every fixed exponent $d$, all sufficiently long reports have so few open switches $h$ that $h^d$ fits below the public bit length. Someone handed the correct answer for each length would need just one bit of advice. Whether an ordinary reader can *compute* those bits from the files reaches P versus NP exactly. If P=NP, the experiment eventually stops finding errors. If P and NP differ, every stage eventually finds one. The unresolved part is what happens after arbitrarily many stages. Watching a search run for a long time cannot distinguish a very late mistake from a reader that always gives the right answer. [Why finite and unbounded output correspond to the two answers](PhysicalPnp/ProjectionPaddingExperiment.lean)

Expanding the files soon became the expensive part of the experiment. The next reader may inspect only a few cells, so I stored a short source and its padding exponent and answered each tape query as if the whole file were there. Lean checks that replay gives the same response and counts the same local updates. I reached 25 stages covering five different reader indices. The last file’s length takes 95,992 bits just to write as a binary number. Its source is still the one-bit encoding of the empty formula. This gives us a cheap way to reproduce each result and a way to see exactly when a reader needs a wider observation. [Compact replay and causal limits](research/projected-inversion.md#can-one-fixed-experiment-stay-below-every-power-of-the-file-length)

## 2026-11-24 · Can having fewer successful preparations make a witness easier to find?

A private switch marks a particular occurrence of a literal. If a clause has three true occurrences, a verifier can accept any of seven selections from those three, including the selection that marks all three. Choices in different clauses multiply for a fixed satisfying assignment. I asked what a small total count tells a reader that can already see the whole file.

It tells us something about the clauses. Choose one true occurrence per clause for the purpose of the proof. If the file has few accepting preparations, only a few extra true occurrences can remain. Set their variable names aside. By choosing which sign to call positive for every other name, each clause can now have at most one positive occurrence. This is a familiar, efficiently solvable kind of formula called Horn. The reader has to discover the names on its own. A graph search does that, then the reader tries the two possible values for each name it set aside and checks its answer against the original bits. [The search and the original verifier](PhysicalPnp/VerifierMaskHornSelect.lean)

On a satisfiable file with $M$ accepting preparations, Lean now bounds the whole search by a polynomial in the file length times $(M+1)^2$. The reader starts at zero exceptions and increases its allowance until it succeeds, without measuring $M$. A unique satisfying assignment can still allow exponentially many preparations. On one family the allowance must reach $k+1$ when there are exactly $2^{k+2}-1$ preparations, even though setting every variable true solves the whole family. This gives the precise limit of this particular search. [Adaptive work](PhysicalPnp/VerifierMaskHornAdaptive.lean) · [Exact family](PhysicalPnp/VerifierMaskHornSharpReader.lean)

## 2026-11-24 · Can a rare flag hide the answer from every kind of reader?

I added the same always-true clause once per input bit. The new file has fifteen times as many bits and keeps the original file intact at the end. On a satisfying input of length $L$, the new verifier accepts at least $3^L$ private preparations. Yet its chance of accepting a uniformly prepared mask falls exponentially. The added switches offer sixteen patterns per clause. Only three of them work for any fixed value of the variable, and every added clause uses that same variable. [Native encoding and count](PhysicalPnp/VerifierMaskHornPaddingMassNative.lean)

What if the observer saves the output qubits and makes one clever measurement on all of them? The work registers still contain a distinct record of each private mask. Once those registers are discarded, the flag has probabilities $1-p$ and $p$ and zero coherence between the two outcomes. Lean shows that every joint yes-or-no quantum measurement on independent retained flags can be reproduced by reading each flag and applying randomized processing to the resulting bit string. To distinguish a positive padded file from a same-length silent file with error at most one third on each, this observer needs at least $(16/3)^L/4$ copies. A head reading the public data distinguishes that same pair in four transitions by inspecting the fourth bit. It also accepts a padded unsatisfiable input, which shows exactly where that shortcut stops. [Partial trace](PhysicalPnp/VerifierMaskFlagDensity.lean) · [Same files, two forms of access](PhysicalPnp/VerifierMaskReadoutControl.lean)

That leaves a precise question about computation. Consider *all* files on which the flag is exponentially rare and each positive instance has exponentially many accepting masks, with the rates fixed in the proof. A polynomial-time reader correct everywhere on this promise exists exactly when P=NP. Every ordinary SAT instance maps into it. The copy lower bound settles what can be learned through the flag. The remaining question is what can be inferred from all the clauses. [The promise and equivalence](PhysicalPnp/VerifierMaskPhysicalWindow.lean)

There is also an exact answer to the measurement question. With flag probability $p$, a joint yes-or-no measurement can get both error rates down to one third precisely when $(1-p)^q\le 1/2$ for $q$ copies. The shortest positive example has six accepting preparations out of sixteen. One flag cannot meet the target. Two suffice. The optimal rule says yes whenever either flag lights up and says yes with probability one third if both stay dark. [Lean proof of necessity and attainment](PhysicalPnp/VerifierMaskFlagOptimum.lean)

## 2026-11-24 · What if both files are valid and differ in just one sign?

The earlier reader could identify a malformed file from its header. I replaced it with a valid contradiction. One file says twice that the same variable must be true. The other says it must be both true and false. Both are 165 bits long, with the same 46 private switches. Only the 162nd public bit differs. A tape reader starting on the first bit has to reach that sign on either file. One fixed program recognizes when it has arrived and answers on exactly its 162nd step. [The two files](PhysicalPnp/VerifierMaskMatchedFlags.lean) · [The earliest possible decision](PhysicalPnp/VerifierMaskMatchedFlagsFastHead.lean)

The positive file accepts 177,147 switch settings. Spread over all $2^{46}$ settings, that makes the flag rare enough that even 275,341,363 independent copies fall short of a one-third error bound on each file. One more copy suffices, even counting the observer’s errors on the negative file. Lean checked the cutoff with integer arithmetic. The tape reader and the flag observer face the same pair. One can read the sign that decides the answer. The other must infer it from how often the flag lights up. A proof about P versus NP would have to account for readers with access to the sign and every other public bit. [Exact comparison](PhysicalPnp/VerifierMaskMatchedFlagsComparison.lean) · [How the cutoff was certified](research/horn-mask-recovery.md#what-changes-when-the-silent-file-is-also-a-valid-formula)

## 2026-11-24 · Can an early public reading make the quantum flags more useful?

I gave one observer both sources of information. It can inspect the first 161 public bits, think about them for as long as it likes, and use what it learned to choose a measurement of all its flags. Those 161 bits are identical on the two files. Whatever measurement the observer picks, it still needs all 275,341,364 flags. Give it just one more public bit and it can answer with zero flags. Lean proves the same tradeoff when an actual tape head chooses the measurement. [Proof for a public prefix and a tape head](PhysicalPnp/VerifierMaskMatchedFlagsGuided.lean)

There is a physical timing check too. Lay the input along a line with one bit per site and let every site copy its right neighbor once per tick. The changed bit starts 161 sites from the observer. It arrives on tick 161, one tick before an ordinary tape head can halt on it. Before that moment, even a different radius-one rule combined with a joint flag measurement faces the full copy requirement. This accounts for transmission speed and measurement uncertainty together on the same two inputs. [The local rule and its optimal deadline](research/horn-mask-recovery.md#what-changes-when-the-silent-file-is-also-a-valid-formula)

## 2026-11-24 · What happens if we quietly replace every verifier flag with zero?

The two 165-bit files made a clean comparison. I wanted a test that covered every SAT input, including ones whose deciding features we do not know. Let a reader examine the whole public file, choose how many verifier flags to request, and design its joint measurement for that particular file. Then run the same measurement with every requested flag replaced by a fresh zero qubit. On our padded files the change in the probability of saying yes is at most the chance that even one flag would have lit up. With any fixed polynomial budget of flags, the change eventually falls below every inverse power of the file length. [How much any measurement can change](PhysicalPnp/VerifierMaskFlagStability.lean) · [Proof across all input lengths](PhysicalPnp/VerifierMaskQuietMargin.lean)

This gives a test for a proposed physical SAT solver. If it answers correctly at least two thirds of the time on every padded input, a fixed polynomial-time rewrite makes its zero-flag run say yes with probability at least $7/12$ on every original yes input and at most $5/12$ on every original no input. The rewrite also handles the shortest inputs. Even with every private qubit set to zero, the public file still chooses the measurement. If an ordinary polynomial-time program could tell these two ranges apart for such a solver, it would decide SAT. That puts the unresolved cost in a specific place we can investigate. [Native rewrite and constant-gap theorem](research/horn-mask-recovery.md#can-the-public-computation-still-decide-sat-with-every-flag-replaced-by-zero)

## 2026-11-24 · How many of eight billion covers does a reader need to try?

I gave the reader a ring of 33 layers with three lanes per layer. Every layer offers two ways through. There are 8,589,934,592 ways to connect all the lanes, but some split the trip into separate loops. To see which kind of trip a choice gives, follow the three starting lanes around once. If they come back to each other in a three-cycle, the trip visits every vertex. Changing the matching in just the first layer gives a second, different return. The parity of the layers tells us when one of these two choices has to work. [Why two choices suffice](PhysicalPnp/TourSwitchThree.lean)

I then scrambled all the vertex names and gave the reader only the 9,801 adjacency bits. It recovered the layers, returned a 99-vertex tour on one file, and rejected another file with exactly the same number of covers. A different experiment failed. Averaging the edges of two five-vertex covers made the tour detector read a positive $7/16$, even though both covers split in two. The exact calculation exposed the missing information. Several edge choices had to change together. [Raw experiments and the failed detector](research/tour-switch-readers.md)

## 2026-11-24 · How much has to pass through a narrow channel?

Imagine handing the first half of a tour problem to one person and the second half to another. They know the layer coordinates, and only the first person can send a message. On the three-lane rings a single parity bit is enough for the decision. If each of two layers instead connects 100 lanes by an arbitrary permutation, an exact answer requires at least 525 bits in a fixed-width message. For any two different first halves, there is a second half that completes a tour with one and leaves a lane trapped with the other. An ordinary reader holding both halves can just trace the lanes. [The sharp cut bounds and direct reader](PhysicalPnp/TourSwitchLaneChannel.lean)

This gave me a more precise use for the physical analogy. A storage or transmission limit matters once the task forces the device to preserve specific distinctions. Even a sharp bound on those distinctions can coexist with a fast ordinary algorithm. The hard case for the tour investigation is now a concrete one. Can the public edges tell us how to coordinate long switches when the graph has none of the layer structure used above? [General solver and remaining question](research/tour-switch-readers.md#transfer-target)

## 2026-11-24 · Does a little uncertainty remove the storage requirement?

I let the sender use a quantum state and let the receiver pick any binary measurement after seeing the second half. With perfect accuracy, the 100-lane example still needs 525 qubits if there is no prior shared entanglement. The reason is physical. A measurement that always accepts one state and always rejects another requires their occupied subspaces to be orthogonal. Every pair of first halves can be distinguished this way by some second half. [Quantum measurements and the exact capacity](PhysicalPnp/TourSwitchLaneQuantum.lean)

Allowing errors changes the experiment. I encoded one bit into the order of three lanes and let the receiver choose which group to inspect. The other groups can rearrange the trip, but only the requested bit decides whether a lane gets stranded. Even if one answer in three may be wrong, the classical one-way message still has to grow linearly with the number of lanes. A quantum reader with the same error would encode a string from which any chosen bit could be recovered with one measurement. Assuming a horizon-style bound on the full register gives an explicit required area. An ordinary reader can get around the communication restriction by revisiting the file. [Bit recovery, uncertainty and the conditional area calculation](research/tour-switch-readers.md#which-distinctions-survive-a-noisy-readout)

## 2026-11-24 · What changes if the receiver can send a lane number back?

The 525-bit requirement came from asking one message to serve every possible second half. I let both people keep their own half and pass back the lane number they reach. On the same 100-lane graphs, the first person follows an edge and sends its number, the second follows the next edge and replies. They can tell whether the trip visited every lane by watching when it first comes home. The count was 200 transmissions of seven bits each. The travelling register is small, and they send 1,400 bits over its lifetime. [The executable two-way reader](research/tour-switch-readers.md#what-changes-when-the-receiver-can-reply)

Some total traffic is unavoidable. I let both halves mark any subset of the lane groups. If they mark the same group, a lane gets stranded. If the marks are disjoint, there is a full tour. Even with replies, some accepting input requires at least one bit of conversation per independent group. Under the assumed area limit on the register, this gives a lower bound on its area multiplied by how many times it is used. [Communication and the area calculation](research/tour-switch-readers.md#what-would-a-horizon-budget-imply)

## 2026-11-24 · How long does it take a single head to carry the answer across the file?

I put the complete graph on an ordinary tape and gave the reader freedom to mark cells and revisit either half. Some rows of the graph are identical on every input. At any boundary inside those rows, I can record the sequence of states the head carries across. If two different complementary pairs produced the same sequence there, exchanging their right halves would make the reader accept a graph with a stranded lane. That gave a way to count how much must cross each boundary, even though the machine can choose a different route and stopping time for every input. [The file construction and crossing proof](research/tour-switch-readers.md#how-much-time-does-travelling-through-the-file-cost)

Adding the counts over the same set of inputs forces one genuine tour to take at least a constant times the file length to the three-halves power on each fixed single-head machine. Every vertex in these examples has just one outgoing edge. A reader with direct access to indexed memory can trace the same tour in linear work. I also tested how far the counting argument could scale. A boundary can only separate as many independent input bits as fit on its shorter side. Across the whole file that limits this particular argument to a quadratic charge. To reach P versus NP by this route, we would need to explain why an algorithm must do costly work *again* after the input distinctions have already been carried across. [Native runtime](PhysicalPnp/TourSwitchLaneTapeTime.lean) · [Limit of this counting argument](PhysicalPnp/TourSwitchCutCeiling.lean)

## 2026-11-24 · Could a cleverer encoding force a longer journey on these graphs?

I fixed one vertex to white and let every other vertex be black or white. Both halves of the graph can check their own edges for the same rule. The two ends of each edge must match. If the graph is a single cycle, only all-white works. If it has several cycles, flipping the colors outside the starting cycle pairs every valid coloring with another. Counting modulo two detects the difference, even when the file is cut in the middle of a row. This uses a known idea called Cut&Count. [The coloring argument and its source](research/tour-switch-readers.md#can-a-different-encoding-improve-the-tape-exponent-on-permutation-graphs)

That count puts a sharper limit on the tape experiment. A graph with one prescribed successor per vertex can encode at most one independent disjointness bit per vertex other than the starting one at any cut. With a file of length $L$, all the cuts together can charge at most $L\sqrt L$. Our example already charges $L\sqrt L/144$. Changing the encoding on this family can improve the constant, but the exponent is settled for this particular argument. The triangle shows what changes when a vertex offers two choices. Clockwise is a tour, counterclockwise is a tour, and counting both modulo two gives zero. [Matched bounds](PhysicalPnp/TourSwitchPermutationCeiling.lean) · [The nine-bit counterexample](PhysicalPnp/TourSwitchCutParityControl.lean)

## 2026-11-24 · Can two real tours cancel each other?

The nine-bit triangle has a clockwise tour and a counterclockwise tour. Counting modulo two gives zero. I gave the switch a name, $X$, so that taking the first route contributes $1$ and taking the second contributes $X$. The answer becomes $1+X$. The same construction works for every graph our degree-two parser accepts. Each tour gets its own product of switch names, and a nonzero coefficient identifies the actual choices for that tour. The catch is size. Writing down every product can take as long as listing the tours. [Triangle calculation](PhysicalPnp/TourSwitchWeightTriangle.lean) · [General coefficient theorem](PhysicalPnp/TourSwitchWeights.lean)

I then asked how many partial choices the reader really has to remember. Give every vertex a color and require the colors to match across the chosen edges. Once no later switch will touch a vertex, its color can be summed out. At each switch the reader keeps a basis of the resulting vectors, with the original switch choices attached to each survivor. If some choice finishes with a tour, a representative still does. The reader follows its recorded choices and checks the tour against the raw file. The work is polynomial whenever the largest number of simultaneously needed colors is logarithmic in the file length. [Local color sum](PhysicalPnp/TourSwitchFrontier.lean) · [Raw reader and measured bound](PhysicalPnp/TourSwitchFrontierReaderWork.lean)

## 2026-11-24 · What changes if the reader sees partners together?

I put 32 pairs of switches on one 192-vertex graph. A cover is a tour precisely when no pair has both switches on. This gives 18,446,744,073,709,551,616 covers and 1,853,020,188,851,841 tours on the same 36,864-bit file. In the order returned by the parser, the color method keeps 191 colors at once. Reading each pair together brings that number down to six. For any number of blocks, Lean proves the first order needs every unpinned color and the second needs at most six in this numbering. [Exact counts](PhysicalPnp/TourSwitchPairedRaw.lean) · [Both orders on the same file](PhysicalPnp/TourSwitchPairedOrderRaw.lean)

There is a smaller reader for the pair rule itself. Two binary-field coordinates suffice for the entire sequence, and one coordinate fails. The first switch tells it which coordinate to use. The second can then tell whether the pair survived. Deleting individual edges makes the search a real yes-or-no test. Among all 4,096 ways to delete edges from a single block, exactly 176 still contained a tour. A separate enumeration of the 120 possible cyclic vertex orders agreed on every file. [Two-coordinate program](PhysicalPnp/TourSwitchPairedLinear.lean) · [Edge-deletion reader](PhysicalPnp/TourSwitchPairedPrunedRaw.lean) · [Executable checks](scripts/CheckWeightedTours.lean)

## 2026-11-24 · Can the graph tell the reader which switches are partners?

I scrambled the vertex numbers and removed the block labels from the intact paired graph. Its edges still give the order away. Each group on one side sends all its rows to its partner. That partner points both back to the current group and forward to the next one. Following these links around the ring recovers a usable order. The maximum number of simultaneous colors is seven for any renumbering. On 6, 12, 24 and 48 scrambled vertices the reader measured 5, 7, 7 and 7. [How the order is found](PhysicalPnp/TourSwitchPairedDiscoveryWidth.lean) · [Raw reader and its cost](PhysicalPnp/TourSwitchPairedDiscoveryReader.lean)

What would two people have to send if they saw the switches on opposite sides of a cut? If $h$ pairs are split, the receiver can ask for each of the $h$ hidden bits separately. A fully seen pair can also already have failed. So the exact number of distinguishable messages is $2^h$, plus one if that early failure is possible. At a cut with one split pair and one already completed pair, three distinguishable messages are necessary. Two bits or qubits suffice. That brings the storage claim back to a physical operation with a specified sender, receiver and requested measurement. [Sharp classical and quantum costs](PhysicalPnp/TourSwitchPairedChannel.lean)

## 2026-11-24 · Can any ordering avoid a large physical record?

I put a Boolean variable at each site of a square grid and forbade two neighboring sites from both being true. Let the reader choose the order of all the proposed values. Halfway through, there are still many separated pairs of neighbors with one site on each side. The unseen half can test which visible sites were true. On a $k$-by-$k$ grid, an exact one-way message needs at least $\lfloor k/4\rfloor$ bits or qubits for every ordering. A linear program carrying binary-field coordinates needs at least $2^{\lfloor k/4\rfloor}$ of them. Allowing the receiver to choose a quantum measurement still leaves a way to request each of the hidden bits individually. [The grid and the uncertainty assumptions](research/grid-witness-channels.md)

Then I asked an ordinary tape machine to find *one* accepted witness for the same file. All clauses are negative, so every variable can be false. The certificate the verifier wants is a marked copy of the whole file. One fixed machine marks the sign of every literal, clears the other positions and returns home in $2L+3$ steps. Here the gap between the two tasks survives every ordering and is measured on exactly the same bits. The area comparison now has an explicit premise too. If $A/(4\ell_P^2)$ bounds the log of the register's accessible dimension, the witness-query experiment requires $A\ge4\ell_P^2\ln(2)\lfloor k/4\rfloor$. [The machine and its output](PhysicalPnp/GridWitnessOrderWriter.lean) · [Conditional area theorem](PhysicalPnp/GridWitnessOrderPhysical.lean)

## 2026-11-24 · What does the solver need to remember after one lap?

I tried to make *both* of our general tour strategies expensive at once. I arranged an odd number of lanes in a ring of equally many layers. Each layer offers two ways to link its lanes to the next layer. Keeping a table of vertex colors is expensive in every reading order. On the negative graphs, the other strategy actually explores both choices in every layer before it can say there is no tour. At 65 lanes that means visiting all $2^{65}$ leaves on one connected graph. [Geometry](PhysicalPnp/TourSwitchOddRingOptimal.lean) · [Failed search](PhysicalPnp/TourSwitchOddRingFailure.lean)

The way out was to ask where a trip starting in one lane would end after a lap. When a layer shifts or reflects every lane in the same way, the choices so far can be summarized by the orientation and the offset. Retaining a single actual path to each reachable offset suffices to reconstruct a tour. If every layer faces forward, shifting one lane during the lap visits them all on successive laps. Reverse the first layer and every possible lap becomes a reflection. Two laps bring you back to the same lane, so none of the choices can visit all 65. The reader discovers the layer dimensions and tests those relations against the original adjacency file. [Why the summary works](PhysicalPnp/TourSwitchTranslationGraph.lean) · [Raw decisions and returned tours](PhysicalPnp/TourSwitchTranslationResult.lean)

I added that test to the general solver so the two algorithms can be compared on the same task. Each is correct on every two-regular graph. The newer one tries the lane description first and falls back when the file does not fit. On the same 17,850,625-bit negative file, Lean proves a factor greater than 2,700 between their charged work, from the operation bounds alone. The original graph is the same size and carries the same information for both readers. What changed was the information each needed to preserve about unfinished choices. [Combined solver](PhysicalPnp/TourSwitchTranslationHybrid.lean) · [Finite and asymptotic comparison](PhysicalPnp/TourSwitchTranslationComparison.lean)

## 2026-11-24 · What survives one layer that can rearrange all the lanes?

I replaced the first layer's usual shift with an arbitrary permutation. The remaining layers can still be summarized by the lane offset. With the layout supplied, the solver now has only two first choices and at most one return map for each reachable offset after each choice. On $S$ lanes it needs at most $2S$ orbit tests. It also retains enough of the choices to write the tour back in the original vertex numbers. [Search bound](PhysicalPnp/TourSwitchTranslationExceptionalWork.lean) · [Numbered tour](PhysicalPnp/TourSwitchExceptionalGraphReader.lean)

One shortcut failed. A cycle through an odd number of lanes has even permutation sign. Could that condition decide the hard-looking cases once every offset is reachable? On seven lanes I made the first layer multiply the lane number by four. Every possible lap passes the sign test, yet every one leaves some lane fixed and misses the others on a trip from that lane. Lean proves this for every lane count $6k+7$. On 67 lanes the supplied-layout solver rejected after 134 orbit tests. Finding that layout cheaply in a file with scrambled vertex numbers is still a separate question. [Fixed lane in every candidate](PhysicalPnp/TourSwitchOddRingEvenFailure.lean) · [Algorithms on the same graph](PhysicalPnp/TourSwitchOddRingEvenReader.lean)

## 2026-11-24 · What must stay connected when a variable occurs twice?

A switch for each variable gives the device a simple instruction. Whenever a literal becomes true, turn its clause’s ring by one slot. If every clause is satisfied, the marked links join the rings into a single tour. Two little formulas exposed what goes wrong if the wiring forgets who controls a turn. “$x$ and $x$” and “$x$ and not $x$” have identical sets of permitted edges when separate occurrences can choose independently. We found a way to wire those occurrences together using one additional vertex for each new equality. Lean verifies the resulting tour verdict on every binary SAT file. [Construction and counterexample](research/controlled-tour-spectrum.md#does-an-ordinary-graph-preserve-the-switches)

## 2026-11-24 · Can we hear one satisfying assignment?

Suppose all switch settings coexist in one reversible register. A walk that visits all $d$ sites can carry a wave that comes back into phase after exactly $d$ steps. A shorter walk cannot carry that wave. That gives us a known frequency with one independent mode per satisfying assignment. We can isolate it with phase-weighted time windows whose combined lengths grow at most as $d^3$. This made the physical question more specific. How much of the prepared state actually reaches that frequency? [Frequency, timing and filter proofs](research/controlled-tour-spectrum.md#one-frequency-across-all-settings)

The answer depends on the preparation. With one satisfying assignment, an equally weighted mixture over all controls and sites places only $1/(2^n d)$ of its weight at the selected frequency. Even allowing entanglement with a spare register, a preparation spread equally over all controls has at most $2^{-n}$ in all primitive modes combined. The unit-clause example makes the limitation tangible. A reader can recover the unique assignment straight from the signs while a passive frequency measurement still has a very faint line. [Preparation bound](PhysicalPnp/TourSwitchClausePrimitiveSignal.lean) · [Pinned assignments](PhysicalPnp/TourSwitchClauseAverages.lean)

## 2026-11-24 · How many returns reveal the count?

There is an integer version of the experiment. Count the states that return to where they started after one update, two updates, and so on. If a state has period three, it returns at times three, six and nine. Subtracting the contributions of shorter periods lets us recover the exact number of satisfying assignments from the first $d$ totals. On a growing pair of formulas with opposite SAT verdicts, a whole initial sequence of exact totals agrees. The open question is how to obtain the later totals cheaply from the public clauses. [Return-count decoder](PhysicalPnp/TourSwitchClauseReturns.lean) · [Matched early readings](PhysicalPnp/TourSwitchClauseTraceBank.lean)

## 2026-11-24 · Would listening for longer make the verdict clear?

We found two files that differ in one literal sign. They have opposite SAT answers, yet their normalized return readings differ by at most $2^{-m}$ at every time, where $m$ is the number of variables. In all but one of the $2^m$ settings, renumbering the slots makes the two routes identical. Waiting longer can change which cycles return. It cannot change how little weight that one setting carries in the average. Lean verifies that a single sequence of slightly imprecise readings fits both files for all time. A reader given the original files can distinguish them by their third bit. [The devices and the precision bound](research/controlled-tour-spectrum.md#can-a-later-observation-always-give-a-strong-signal)

## 2026-11-24 · When can two partial answers share a memory state?

The averaged physical signal could hide a unique solution even on files whose third bit gave away the answer. I went back to the clauses themselves. After fixing one variable, each of its two values leaves a set of obligations for the unread variables. If every completion of one branch also works for the other, a decision procedure can keep the easier branch. It can sometimes go further and write a single formula for the union of two genuinely different sets of completions. Lean now checks a reader that does both and recovers a witness on the way back through the computation.

Testing exactly when the two branches agree turned out to be surprisingly expensive. We built a file with a guard bit that gives an immediate satisfying setting for both branches. With the guard off, one branch accepts a suffix precisely when the original input has that satisfying assignment. Comparing all futures would therefore decide whether an arbitrary input is unsatisfiable. The combined branch still has a short public description. That difference led to a more specific physical question. How many records does an apparatus need if it must answer every future choice, even after it is allowed to merge earlier states?

## 2026-11-24 · One bit can be easy to store and hard to obtain

A chain of local constraints gave me a clean test of the memory idea. Its visible bits have a legal completion exactly when their parity is odd. A person can read them from left to right and toggle a single bit. Yet our clause-based reader, running on files that set its ordinary variable order, eventually needs more intermediate rows than any fixed polynomial in file length allows. Lean checks both statements. This tells me what the memory lower bound measures. It measures the cost of writing down all future answers in one particular form. The answer itself still fits in a bit and can be accumulated a bit at a time.

The opposite example brings the investigation back to physics. I can specify a two-state projector whose normalized trace is one half if a formula has no solution and one if it has a solution. Even a single witness gives the larger reading. The ordinary quantum operation of discarding hidden bits gives a different prediction. On our eight-hidden-bit example, the new visible outcome occurs only once among 257 legal settings. A detector given independent copies needs exactly 178 to keep both error probabilities at or below one third, even with a joint quantum measurement. The two-state projector is easy to describe. A uniform deterministic way to produce its threshold bit with polynomial work is equivalent to P equaling NP.

There is also a constructive result. We read parity equations directly from the public clauses and kept only the independent changes the remaining nonlinear clauses could see. On a growing mixed family this needs at most five Gaussian solves and sixteen final witness checks. The same positive files force an exponential number of separate states in every variable order for the reader that keeps branches separate. The open question is how to discover a cheap way to update the representation when many nonlinear constraints interact.

## 2026-11-24 · Finding the one setting a detector almost never sees

I tried counting where the clauses fail together. In a seven-bit example, adding the individual failures gives 190 on a space of only 128 settings. That overcount hides the one satisfying assignment. For each leaf, the public clauses let me find one parent that contains all its overlaps with later clauses. Subtracting the shared settings tells me which way to set the next bit, all the way to a witness that passes the original verifier. On a companion file the same calculation proves there are no witnesses. It also gives the exact population that the physical detector would see.

I tested how much this owes to the arrangement of the clauses. In another growing family, every order sends this reader into exhaustive search, even though sixteen of the clauses already contradict one another. Adding higher-order overlap terms has its own price. On disjoint four-bit clauses, keeping a single additive formula exact under every restriction needs all the nonempty intersections. Multiplication counts the same solutions with one factor of 15 per clause. These examples give me a concrete reason to investigate how the reader chooses its representation. [Examples and Lean proofs](research/clause-failure-forests.md)

## 2026-11-24 · Can one sensor be spared?

I wanted an experiment where preparing the source was easy, so I made it emit an explicit list of light patterns. One reserved light forces the detector to cover the anchor. A pulse for each variable forces it to cover one of two signed lights. With exactly those sensors installed, the choice of signs is an assignment, and the installed sensors see a clause pulse precisely when that choice satisfies the clause. One extra sensor, the beacon, sees every clause. Lean verifies that saving that one sensor is equivalent to satisfiability, even when the designer can use a joint quantum measurement on every installed site.

This changes what would count as a breakthrough in this experiment. In two eleven-bit files I checked, the source has eight equally likely pulses. With two sensors the best detector catches all eight on one file and at most seven on the other. On general files the difference I need to resolve is always at least the inverse of four times the file length plus two. The open step is finding the best installation. Enumerating the source pulses already gives a direct way to check a proposed one. [The experiment and its limits](research/detector-placement.md)

## 2026-11-24 · Cooling a detector with many nearly perfect layouts

The detector can miss exactly one pulse in at least one way for every choice of variable signs. That gives a unique perfect layout at least $2^n$ nearby competitors in energy. I priced the competition using the fraction of missed pulses as the energy. If there are $M$ pulses, putting half the equilibrium population on the unique perfect layout requires inverse temperature at least $Mn\\ln 2$. A value of $M(2n+2)\\ln 2$ suffices. Both grow polynomially in file length. The next physical quantity to determine is the time a preparation process needs to reach that distribution.

There was a second failed shortcut. On the four clauses that rule out all four settings of two variables, putting half a sensor on every signed site satisfies every fractional coverage inequality. A real detector within the same budget misses at least one of eight pulses. Even choosing its layout at random cannot improve on seven out of eight. [Equilibrium and fractional coverage](research/detector-placement.md#can-a-physical-relaxation-find-the-layout)

## 2026-11-24 · Why a cold detector can wait so long

I tested the simplest dynamics I could put on the detector. Pick one site at random, then add or remove its sensor, accepting an energy increase with the usual Metropolis probability. Start with the beacon and a random sign for each variable. If those signs fail the file, every legal first move makes the detector miss at least one more pulse. Removing the beacon can also lose the padding pulses. At a temperature cold enough for the unique perfect layout to hold half the equilibrium probability, even escaping a wrong starting layout in a single proposal has probability at most one in $2^n$.

This gives two verifiable outcomes for the same files. From that randomized start, even a polynomial number of local updates eventually finds the unique layout with probability below one half, while the clause-overlap calculation recovers its witness in polynomial work. The local chain really does preserve the equilibrium law we computed. The remaining question is what a different preparation process can accomplish with the information available in the public file. [Dynamics, initialization and same-file comparison](research/detector-placement.md#how-long-can-a-cold-local-search-take)

## 2026-11-24 · How far can many sensors move together?

I checked whether switching several sensors at once would undo the slow-search result. Before a run can first reach the unique perfect installation, it has to occupy a layout within one permitted move of it. Every such imperfect layout has thermal weight at most that of a starting layout. There are $2^n$ equally likely starting layouts, one for each choice of signs. Comparing the two populations cancels the temperature out of the bound.

The neighborhood is small enough for the argument to survive surprisingly large moves. With $5k$ variables, a step can change any $k$ of the $10k+2$ sites and the chance of finding the perfect layout by step $t$ is still at most $2t(9/10)^k$. The rules can use the whole file and can change between steps, provided they all preserve the same equilibrium law on the sensor layouts. That last condition gives the next investigation a precise point of departure. [Population argument and scope](research/detector-locality.md)

## 2026-11-24 · What an unobserved memory can buy

A controller could remember the signs it saw, so I put that memory inside the model. It can change the entire register at each update. If the register starts independently in its thermal reference state, its weights sum to one above every visible layout. Even a huge register then cancels out of the bound. Preparing a particular clean word of $b$ bits against a uniform reference changes the accounting by a factor of $2^b$.

For a 100-variable file with one satisfying assignment there are exactly 20,503 layouts within one or two site flips of the perfect one. A million updates with at most two visible flips each require at least 65 hidden bits for a half chance of success. An assumed black-hole entropy bound on that controller now translates the necessary distinguishable states into a minimum area. Linear memory is available to polynomial-time algorithms. The problem that remains is finding the unknown signs uniformly, even when there is enough memory to hold them. [Numerical example, physical assumptions and reversible control](research/detector-workspace.md)

## 2026-11-24 · Can a cold bath do the work of prepared memory?

The 65-bit limit depended on one temperature throughout the experiment. I tried changing the temperature just once. The beacon gives a way to do this without changing the source at all. With the beacon installed, a vacant variable site costs one missed pulse, independent of every clause. At high temperature a reversible gate can exchange an undesired sign with a vacancy. At low temperature the vacancy favors refilling with the desired sign. On the same 100-variable detector, 201 steps now install a supplied satisfying word with about a 67.6 percent chance of success, with no extra hidden register.

This also lets us see exactly where the computation enters. Choosing the desired signs uniformly still costs a factor of one in $2^{100}$ on a unique-witness file. Opening the system to another bath changed the cost of placing a proposal. The success law keeps the cost of discovering it visible. [How the drive works, its exact law and the combined resource bound](research/driven-detector.md)

## 2026-11-24 · What can a second look at the same file reveal?

We gave a public witness reader the sizes of individual clause failures and their overlaps. On a five-variable file it found a spanning tree whose counts guaranteed that at least one assignment survived. Keeping that tree fixed while choosing the bits produced an accepted witness. On two other files, even the best tree gave the same zero bound. One file had a witness and the other had none.

Fixing a bit changed the experiment. With the first bit pinned false, two clauses failed together once on one file and never on the other. The distinction persists with arbitrarily many independently chosen parity signs. A reader can extract all of them from conditioned observations. It helped to ask what the device could learn in its next measurement while the public clauses were still available. [Public inputs, checked masks and work](research/conditioned-clause-counts.md)

## 2026-11-24 · How much can two current probes tell us?

We compared two networks with the same number of junctions, wires and storage bits. At every junction the currents on its three wires must add to zero. Each network has 4,096 configurations obeying that conservation law. Choose any wire and read its current, or choose any two wires and read both. Under uniform sampling, the two networks give exactly the same probabilities for every outcome.

Then ask for a configuration that carries current on every wire. The pentagonal prism has 30. The Petersen graph has none. A specified three-wire reading already separates the networks. This example puts a precise limit on the inference we can draw from pair measurements, even at perfect precision. The wiring is public, so we can also ask what a reader can deduce from the wiring itself. [Networks, counts and the distinguishing measurement](research/conserved-edge-currents.md)

## 2026-11-24 · Who supplies each parity change?

Imagine a panel of indicator lights and a row of switches. Each switch has three positions. One position does nothing, and each of the others flips a particular set of lights. The question is whether we can reach a requested pattern. Any binary SAT file can be wired this way, and we can translate a successful switch setting back into a witness for the original file.

Suppose two switches can produce the same flip. Using both cancels the effect, so we can turn both off. This leaves a simpler question. Once we know which distinct flips are needed an odd number of times, can each one be assigned its own switch? We can answer that efficiently and recover the settings. The remaining uncertainty has an exact size. If there are $k$ distinct nonzero flips and their binary rank is $r$, a compatible reading has $2^{k-r}$ possible parity choices. On a two-switch example the first choice asks the same switch to do two jobs. Trying the second choice succeeds.

A star-shaped panel exposed the cost of listing those choices. With one central indicator and $n$ leaves, the reader writes down $2^n$ possibilities for every requested pattern. Yet every indicator also has its own permitted singleton flip, which gives a direct setting. Counting the descriptions of an answer overstates the work of finding it here. [The reader, the star and the checked SAT witness](research/matched-sensor-syndromes.md)

## 2026-11-24 · Can two terminal lights carry the whole SAT question?

I tried making the requested output as small as possible. Only the entrance and exit of a panel should light up. Every switch can flip just two indicators at a time. A variable has two routes through the panel. Each literal gets a switch that can finish one of those routes or serve its own clause. The shared switch is what makes the choice consequential. If the variable takes the route that makes the literal false, its clause has to find a different switch.

All the interior lights being off turns out to say quite a lot. It forces both sides of every cut along a chosen route to agree. When I follow those equalities, every variable picks a truth value and every clause gets a true literal. The file describing the panel only has to give endpoint addresses. A successful switch setting can be translated back into a witness for the exact SAT file we started from. [Construction, proof and two-bit switch tickets](research/two-terminal-switches.md)

## 2026-11-24 · What if the ammeter reports an exact average?

We kept the wiring fixed and changed the question we asked of it. On each switch we can take two legal readings and average their signed currents. At a variable, the two frames use opposite routes. At a clause with at least two literal occurrences, the second frame can send current through two of them. Adding both frames gives precisely the expected current at every junction, including the entrance and exit.

On the smallest example we checked this way, each of the four assignments to two variables falsifies a different clause. Its 11 switches have no setting that lights just the two terminals. Yet the two-frame current balances exactly at all 16 junctions. More digits on that ammeter would give us the same answer. A measurement sensitive to which switches succeed together would be asking a different question. [Exact two-frame current on the emitted board](research/two-terminal-switches.md#what-an-exact-mean-current-can-miss)

## 2026-11-24 · Which of the possible readings can the switches supply?

I tried counting two different things on the same panel. First I counted every way the flip patterns could add up to the requested terminal lights. For any SAT file with no empty clause, there are exactly two choices per variable name, even if the clauses contradict each other. On a file that asks the first variable to be both true and false, our first reader tries every one. Two lines of the original file already settle that case. [The growing pair of examples](research/two-terminal-switches.md#how-many-possibilities-does-the-wiring-actually-leave)

Then I counted the patterns the switches can actually supply. Imagine two switches. One can supply A or B. The other can supply B or a pattern equal to A plus B. Asking for all three patterns uses one switch too many, even though their sum gives precisely zero. We can count this whole failure in one step. If all we need is a witness for zero, we can also delete those three requests and turn both switches off. Lean now tells us exactly when that kind of deletion is safe and how to recover the physical settings afterwards. [Counting and recovering a switch setting](research/syndrome-witness-search.md)

## 2026-11-24 · Could we settle SAT by counting both sides of a cut?

I cut the four wires at each switch and wrote a bit on each loose end. Someone standing with the switches can say whether a proposed pattern is legal. Someone standing with the junctions can say whether its currents give the required terminal lights. If both people say yes to the same pattern, we can reconnect the wires and recover a satisfying assignment.

We tried the two smallest files in a growing family. One says “the variable is true” twice. The other says it is true and also false. Among all 65,536 patterns on each panel, the switch side accepted exactly 81 and the junction side accepted exactly 512. On the first panel two patterns belonged to both sets, and we replayed both. On the second panel the sets missed each other entirely. Lean shows that the two separate counts stay identical as we add variables, even though the answers stay opposite. Knowing exactly how many states fit on either side still leaves us with the question of which states agree across the wires. [The paired files and the proof for every size](research/boundary-word-counts.md)

The same cut also exposed a trap in the opposite direction. A different panel appeared to need a table with over 282 billion rows. Its switches acted on disjoint groups of four wires. We held the order and cut fixed, tested the four wires at each of its 24 switches, and recovered both halves of a history in 96 probes. A long list of possible readings can still have a short rule that answers every query about membership. [The fixed-cut experiment](research/boundary-word-counts.md#an-exponential-table-with-a-short-exact-description)

## 2026-11-24 · Why does one satisfying assignment get four times the weight of another?

Take the clause “X or X or Y.” The panel has two legal boundary words when only Y is true, four when only X is true, and eight when both are true. Each clause chooses an odd subset of its true occurrences. Writing X twice gives the hardware two distinct places to choose it. This matters if we hope to learn about assignments by counting or sampling physical states.

For each occurrence I added a clause that is true under either value of that variable. The old occurrence and the new clause together have two true occurrences under either assignment. Lean checks that every original satisfying assignment now has exactly the same number of boundary words. Reading the variable pins recovers the original assignment, and dividing the total count by the common weight gives the number of SAT models. [Counting and balancing](research/switch-counts-and-readers.md)

## 2026-11-24 · Can panels that always work tell us why the original failed?

A switch can take the left rail or the right rail. Give it a second independently operated copy on the same junctions and the two can take both. In fact two copies already realize every target allowed by ordinary parity equations. This looked like a loss of the SAT information. The count of ways to reach the target still carries it.

On a switch joining three junctions in a chain, the first edge is reachable and the two outer ends together are unreachable. Three copies give seven and six settings for the two requests. Five copies give 61 and 60. Every enlarged panel succeeds. Those four numbers let us recover the original answers. With any number of switches there is an exact version of this calculation. Lean checks the arithmetic, all the way back to the model count of an ordinary binary SAT file. [Replica construction and worked method](research/positive-replica-readouts.md)

## 2026-11-24 · How informative can a one-bit measurement be?

Choose an odd prime, make that many copies, and ask whether the number of successful settings leaves a nonzero remainder when divided by the prime. The answer is the same as for the original board. With enough small primes, a positive count must give at least one “yes.” Lean verifies that one more prime than the number of switches suffices, with each experiment using polynomially many copies.

This locates a very specific physical question. If a machine could generate the files and obtain these bits in polynomial time, it could decide SAT in polynomial time. The visible terminal lights say only that a particular setting succeeded. We still need to account for the work of learning a property of the number of all successful settings. [One-bit readout and its assumptions](research/positive-replica-readouts.md)

## 2026-11-24 · What if the detector can only try random settings?

The three-junction switch gives us a way to put a number on the physical measurement. Hide which pair of terminals the observer is testing. Let it choose a fresh, uniformly random setting of every switch in every copy, and tell it only whether the requested lights came on. On three copies the two answers occur seven times in 27 trials' worth of possible settings and six times in 27. On five copies they occur 61 and 60 times in 243. Each time the gap is exactly one setting.

Lean checks that for an odd number of copies k, any observer using these independent success bits and seeking at least two-thirds accuracy on both targets needs at least 9ᵏ/48 trials. Counting the hits succeeds with four times 9ᵏ trials. The gap can therefore be expensive to measure even when the signal itself is common. On this particular switch an observer who sees the wiring and the requested addresses can read the answer immediately. The open question is whether a reader of arbitrary wiring can do that efficiently. [Physical sampling theorem](research/positive-replica-readouts.md)

## 2026-11-24 · Can we follow a path instead of counting states?

We also tried to find one setting directly. Follow a path of rails between the required lights. If it uses both alternatives of one switch, any legal solution must give up at least one of them. Branch on those two possibilities. Lean verifies that this procedure returns a certificate for the original SAT file whenever one exists. On a strip of 32 switches it took three path searches. The general bound still grows exponentially with the number of independent rail cycles. In parallel, replacing each switch by a matching calculation took exactly two local terms. The challenge there is combining the terms across a whole panel efficiently. [Path search and matching construction](research/switch-counts-and-readers.md)

## 2026-11-24 · Can the wiring explain what the detector is measuring?

Give each junction one of two colors. For a switch joining three junctions in a path, at least one rail crosses between colors precisely when the three junctions are not all the same color. A calculation modulo three turns this observation into a count. On two copies of the switch, colorings that cross neither rail contribute zero. Every other coloring contributes one. One isolated switch supplies the two terminal lights and a setting we can write down before solving anything.

We built two files of 112 bits with the very same successful setting. One has nine successful settings in total, the other thirteen. Their junction diagrams have eighteen and twenty proper colorings. A triple with two private junctions can be removed immediately from the calculation because every old coloring has exactly three extensions. That gives us a way to read some residues from the wiring itself. The harder test is a diagram with no such junctions to remove. [Coloring construction and local reductions](research/three-valued-switch-counts.md)

## 2026-11-24 · Exactly how many experiments distinguish every source?

Suppose the apparatus runs a fixed list of prime-sized experiments. Its observer sees only their answers. The source has at most three variables. Three copies and five copies suffice because no positive model count up to eight can be divisible by both 3 and 5. Admit a fourth variable and the same apparatus can fail. We built two 93-bit files with the same variable in every literal position. One has fifteen models and the other has zero. Both leave zero remainders at both primes.

Lean now proves the exact boundary for any variable limit. Multiply together the distinct primes in the apparatus. Its answers can decide all sources with at most v variables exactly when that product is greater than 2ᵛ. One bit from each experiment suffices above the boundary. Even sending every full remainder fails below it or at equality. A single sufficiently large prime could send the whole verdict in one bit, but its experiment would require more physical copies than there are possible assignments. This is a limit on a specified representation of SAT. The ordinary algorithm still has access to the formula itself. [Information threshold and its hypotheses](research/positive-replica-readouts.md#an-exact-threshold-for-what-a-fixed-menu-can-tell-us)

## 2026-11-24 · Where does this meet existing research?

The coloring experiment reached a known classification. John Faben proved that, for Boolean constraints such as “the three bits are not all equal,” returning the number of satisfying assignments modulo three is complete for the class of modulo-three counting functions. We checked the interface carefully, including triples that repeat a variable. Every resulting physical file still has a setting we can supply in advance.

This places a demanding computational task inside an apparatus whose feasibility is already settled. It also narrows the search for an asymmetric advantage. To use this detector efficiently, a promising place to look is a property of the particular wiring generated from SAT that general not-all-equal instances need not share. [Published classification and checked input adapter](research/three-valued-switch-counts.md#what-the-modular-counting-literature-already-classifies)

## 2026-11-24 · Does a bigger surface make checking into solving?

A tape head can run along one edge of a cube and send its answer back to the corner. The harder check was to run the construction in reverse. Starting with one copy of the formula, an ordinary tape now builds every wall and neighbor address, keeps the current and next state of each site, and returns the corner's bit. Lean checks this for every fixed rule in the model. A verifier can take one witness through the same corner. With a fixed dimension and polynomial side and time schedules, the resulting decision and verification classes are exactly P and NP. The geometry gives us a place to test a proposed SAT shortcut and a way to carry it back to an ordinary algorithm. [Proofs and assumptions](research/finite-shells.md)

## 2026-11-24 · When can the corner be certain?

Keep one independent bit at each surface site. I can store a bit at the corner or mix it with the bit at the far end of an edge. Both encodings retain every bit. Before the far signal arrives, even the best local reader gets exactly half the uniformly chosen records right in the mixed encoding. At the arrival tick a four-state reader gets them all right. We tried the same question on actual formulas. On an 18-bit pair, changing one sign changes satisfiability. The corner can first tell at tick 14. This isolates a real, linear cost of travel in a problem whose answer can be read from two signs. [Surface records and SAT files](research/finite-shells.md#same-storage-different-time-to-certainty)

## 2026-11-24 · When is it safe to forget a partial answer?

Imagine that two assignments agree about every variable still visible outside a region. One assignment has already satisfied every open clause the other one satisfied, and two more. For a yes/no question I can throw away the weaker assignment. Lean checks that doing this inside both children of a join still gives the right answer. On one growing family, 128 exact patterns at seven switches collapse to one, and the reader never needs to keep more than two rows at any node. On a second family, every switch chooses which of two clauses to hit. All 128 patterns survive. Yet asking if some pattern works takes just a scan over the seven pairs. Counting the possibilities and computing the answer turn out to have quite different costs here. [Two families and checked work](research/incidence-bag-records.md#keeping-the-strongest-hit-patterns)

## 2026-11-24 · How hard can it be to prepare one bit?

I tried to give a region so little output capacity that its answer would have to be easy to produce. One open clause and one retained row were enough to test this. Add an enable switch to an arbitrary formula. Switching it off satisfies every internal clause. Switching it on works exactly when the original formula has a solution. The strongest reachable row always fits in one bit, whose value is the original SAT answer. An information-density limit on that final bit leaves the entire computation of SAT inside the region. [One-bit construction](research/incidence-bag-records.md#the-cost-of-writing-just-one-bit)

## 2026-11-24 · A ten-bit question that needs 32 clauses in one representation

Take a ring of five positions with two demand lights at each position. Every neighbor sees both lights at the next position. Two independent regions can cover the demand exactly when some position has both lights off. Looking at ten lights suffices. Flatten that same rule into clauses using only those ten light values, and at least 32 clauses are necessary. Each way of leaving precisely one light on at every position needs its own rejecting clause. Lean proves the count for every odd ring and constructs a clause family attaining it. This gives us a growing example where a direct reader can bypass the exact representation that becomes expensive. [Sharp bound and explanation](research/incidence-bag-records.md#a-linear-reader-whose-flat-clause-table-has-exponential-size)

## 2026-11-24 · When is it safe to trust a shortcut?

The ring reader gave the wrong answer on two ordinary SAT files I tried. One was six copies of a clause saying $x$ must be true. The other had a final empty clause, so it could never be satisfied. Both mimicked the counts the ring reader used. I added a guard that rebuilds the proposed ring and checks its clauses against the file in hand. It catches both impostors, accepts every genuine ring, and can certify a yes or a no. That lets a general solver use the shortcut whenever it recognizes one of these files. [Guard and worked controls](research/incidence-bag-records.md#recognizing-the-two-region-shortcut)

## 2026-11-24 · How much can three replies tell a receiver?

Imagine 12 switches whose settings force the unique solution to a formula. There are 4,096 possible files, and all have the answer yes. Now ask a distant device to produce a whole set of graph vertices showing how to color the file. A correct set lets us read all 12 switch settings back. If the device retained four bits, can ask three yes/no questions, and can offer four different sets, it can succeed on exactly 512 of the files at best. A simple protocol reaches 512. Lean checks that adapting the questions or sharing independent random choices preserves the bound on average. This is a case where physical storage and transmission give an exact answer to one question and where the SAT verdict itself needs no signal. [Tradeoff and protocol](research/sat-color-records.md#a-sharp-storage-and-transmission-tradeoff)

## 2026-11-24 · Can moving a literal change the physical entropy?

I forced one variable true and moved the only true literal in a second clause from its first position to its last. With eight false literals in between, the same unique assignment went from one allowed pattern of helper colors to 256. The files even have the same length. Then I gave each cell a local rule for when to copy a new truth value. With that rule, every satisfying assignment corresponds to exactly one zero-energy configuration, on every formula. We can now ask how the device reaches those states without having its answer distorted by the order in which someone wrote a clause. [Counts, correction and physical interpretation](research/sat-color-records.md#how-many-physical-configurations-represent-a-single-assignment)

## 2026-11-24 · What if the last clause changes the answer?

Take a file that fixes every switch, then send one final clause asking about a single switch. The resulting SAT answer really can be yes or no. If the receiver has to throw away the file before it learns which switch I will ask about, exact answers require one qubit per switch. The receiver can use any mixed quantum state and choose a different measurement for every question. On two switches, allowing errors gives a different result. A single ordinary bit gets at most six of eight cases right on average. A single qubit, measured in one of two bases, reaches 85 percent. An ordinary tape that keeps the original file can answer every case exactly in polynomial time. This identifies the assumption that lets a physical memory limit constrain a SAT verdict. [Original files and physical readouts](research/sat-color-records.md#when-a-late-question-changes-the-sat-verdict)

## 2026-11-24 · Does the energy barrier belong to the formula or the wiring?

I used a formula that is always true, with as many copies of “$x$ or not $x$” as desired. There are exactly two zero-energy states. With one switch wired to all $m$ clauses, changing from one state to the other one site at a time costs a peak energy of exactly $m+1$ for positive $m$. Then I replaced the shared switch by a chain of copies that prefer to agree. The two zero-energy answers stayed the same. I could walk a change along the chain and keep the peak at three or less, however long the formula became. The large barrier was real for the first device. The second gives a concrete reason it cannot give a lower bound for every way to decide these files. [Both machines and their checked paths](research/sat-color-records.md#moving-between-zero-energy-configurations)

## 2026-11-24 · Can noise move a zero out of a physical readout?

Imagine three knobs and three meter needles. On the lower face of the knob box, the corresponding needle reads negative. On the opposite face it reads positive. The other needles can move when that knob turns. The cubical fixed-point theorem still guarantees a setting where all three read zero. Lean now checks this even if noise couples all the meters, provided the face readings had enough margin. We adapted harfe’s formal cubical proof to the Lean version used here. [Face-sign theorem](PhysicalPnp/CubeFaceZero.lean) · [Original formalization](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838)

One candidate device puts a formula-dependent signal on the first axis and uses the other two needles to measure displacement from the middle of their ranges. At tolerance one, the signal must reach both −1 and +1 somewhere along its path. Those two readings are sufficient, even in reverse order. They are also necessary. Shifting the first needle upward or downward by one exposes a missing extreme. We can now count how much of a formula this particular readout can carry. [Three-component trace](PhysicalPnp/RobustRibbon.lean)

## 2026-11-24 · How many assignments fit on one knob?

We found a way to make a three-meter device for any binary SAT file. The first quarter of a knob’s range means false and the last quarter means true. Stretch either quarter across the whole range and repeat. After reading all the bits, there is still a short interval left for every assignment. A satisfying interval moves the first needle all the way from −1 to +1. The two other needles locate its transverse position. Even if every needle picks up noise from all three knobs, each satisfying interval still contains a setting where all three needles read exactly zero. [Folded construction](PhysicalPnp/FoldedSAT.lean) · [Persistence of each witness](PhysicalPnp/FoldedSATResolution.lean)

The interval for one assignment has width one quarter raised to the number of variables. For twenty variables that is one part in 1,099,511,627,776. Once somebody supplies the setting, its midpoint takes at most 41 numerator bits and we can check it with integer arithmetic. The difficult step is finding one of the right settings from the formula. Drawing every straight piece of the signal also has a cost. Even on a file that lets every assignment through, any exact drawing needs at least as many affine formulas as there are assignments. [Dyadic certificate](PhysicalPnp/FoldedSATEvaluatorCertificate.lean) · [Affine-piece bound](PhysicalPnp/FoldedSATAffine.lean)

The literature changed how I view the direction. An October paper uses an iterated Cantor-like construction to prove hardness for a narrow neural network on one real input. That part is under active research. The physical question I would carry forward is whether a reader can exploit the short circuit description to detect a surviving zero without resolving the individual witness intervals. The current Lean result leaves that question exactly as hard as ordinary SAT on the same input. [October paper](https://arxiv.org/abs/2610.06092) · [Decision transfer](PhysicalPnp/FoldedSATTransfer.lean)

## 2026-11-24 · What does a third use of the same variable cost?

A different experiment put three-way checks around a circle. Rotating three connections turned a satisfiable file into an unsatisfiable file of exactly the same length. Setting one well-chosen variable to true on the negative file confined every further unit deduction to nine names. That looked promising until we let the comparison solver split the remaining constraints into components. On the 12,769-bit pair it made at most eleven branching decisions. Lean checks a direct reader for the entire numbered family in one pass. The experiment gives us a concrete case where stalled local deductions coexist with an easy global decision. [Circle results and reproducible comparison](research/mixed-exact-one-circles.md)

## 2026-11-24 · When do physical coordinates have a bit capacity?

Suppose a reader must recover a stored assignment even when each knob can drift by one eighth of its full range. Four levels per knob work, and any attempt to fit more messages eventually gives two records the same possible reading. Fifty knobs carry exactly 100 bits under this rule. In a separate experiment, matching the two independently supplied halves of a SAT file took 52 three-dimensional traces for those same 100 bits. The different numbers come from different demands on the reader. The first must return the whole message. The second sees only whether every trace has a robust zero. An ordinary polynomial-time machine reads the matching files directly. [Noise capacity and trace experiment](research/robust-zero-controls.md)

## 2026-11-24 · Can a reader decide yes or no without drawing the field?

We gave the reader an unusually generous instrument. It can choose any real location, receive all three meter readings exactly, and use whatever calculation it likes to choose the next location. A small change to the circuit makes each location sensitive to at most one hidden Boolean pattern. On a negative file, every reading agrees with the same background. Until the instrument has probed all the patterns, a positive file for a missing pattern would have produced exactly the same readings. For twenty variables the negative verdict takes exactly 1,048,576 probes. This lower bound applies even to a reader asked for just one bit. [Decision-only proof](PhysicalPnp/FoldedSATProbeDecision.lean)

The original files provide a check on the interpretation. Positive and negative versions have the same length and differ in just one sign bit. A tape reader can see the first and last literal signs directly and finishes in one pass. Allowing a one-third error probability also changes the experiment in a precise way. The smallest expected number of probes on a negative file is one third of the exact count. Some runs may guess immediately, while others carry out the entire scan. The two readers have access to different physical information, and the linear tape algorithm identifies the gap a P versus NP argument would still have to close. [Native files](PhysicalPnp/FoldedSATProbeFiles.lean) · [Randomized optimum](PhysicalPnp/FoldedSATProbeRandom.lean)

## 2026-11-24 · What can the area under one trace tell us?

An instrument that samples a single spot can miss a narrow pulse. What if it measures the entire trace at once? I kept the same clauses and the same folds and changed the output so that every satisfying assignment produces one triangle of height one. Everywhere between those triangles the trace is exactly zero. Lean gives its ordinary area as the number of solutions divided by twice four to the power of the number of variables. For twenty variables a single solution contributes one part in 2,199,023,255,552. [Circuit](PhysicalPnp/FoldedPulse.lean) · [Area proof](PhysicalPnp/FoldedPulseIntegral.lean)

The size of the reading depends on what the instrument reports. Raise the trace to a high power, average it, then take the corresponding root. For twenty variables, order 47 guarantees a reading of at least one half from even one triangle. Zero solutions still give zero. The last operation matters. A device that first estimates the unrooted average must distinguish zero from a very small positive number. Giving a reader the final norm directly places that burden inside the reader. Lean ties the ordinary time complexity of its verdict on all files to P versus NP. [Decision gap and exact order test](PhysicalPnp/FoldedPulsePowerMean.lean)

## 2026-11-24 · How much energy does it take to read a narrow well?

Imagine a particle on a track of unit length. Each satisfying assignment makes a little attractive well. A wave spread evenly over the track gains only the average depth. It can gain more by gathering in a well, but squeezing a normalized wave raises the integral of its squared slope. Lean shows that a single well must be given this tradeoff. If the wave is to feel at least half the full depth, its kinetic energy in track units must reach at least $(4^n-1)^2/4$. This bound holds even for someone who knows where the well is. [Localization bound](PhysicalPnp/FoldedPulseKinetic.lean)

We also tried changing the coefficient that charges that energy. The setting $1/(128\cdot16^n)$ has a binary denominator just $4n+8$ bits long. Given an assignment, we can write down a smooth wave packet in its interval and calculate its energy exactly. It reads $-257/512$ for a satisfying assignment and $3/8$ for a failed one. On an unsatisfiable formula the lowest possible energy is zero. Reading that minimum to fixed accuracy would decide SAT. Preparing one wave from a supplied assignment is the part we know how to do. Obtaining the minimum from the unexamined formula is the remaining computational problem. [Exact trial energies and raw decision](PhysicalPnp/FoldedPulseGroundDecision.lean)

## 2026-11-24 · Can two low-energy waves share one solution?

A single satisfying assignment gives a wave packet with energy just below minus one half. Could the same well hold many independent low-energy directions, or could a wave spread between wells create an extra one? The count comes out exactly. Packets from different solutions occupy disjoint intervals. Every mixture of those packets stays below the threshold. In the other direction, a space with more dimensions than solutions contains a nonzero wave that vanishes at every satisfying midpoint. Integrating its squared slope on each half-well shows that this wave pays enough kinetic energy to miss the threshold. These two arguments meet at precisely the number of solutions. [Counting proof in prose](research/folded-variational-index.md) · [Lean theorem for the perturbed potential](PhysicalPnp/FoldedPulseIndex.lean)

This gives an experimentally meaningful distinction between preparing a state and reading it. Suppose someone supplies a wave with energy at most minus one half. Then at least one third of its position probability lies high enough in a satisfying pulse that rounding the position to $2n+4$ fractional bits still recovers a valid Boolean assignment. The ordinary clauses check that candidate. The part left open is how to prepare or find such a wave quickly from an arbitrary formula. [Position measurement and digital witness](PhysicalPnp/FoldedPulseWaveWitness.lean)

## 2026-11-24 · Why can a finer grid lose every solution?

I checked the numerical energy measurement against the actual integer circuit. With three variables and one satisfying assignment, 64 grid cells gave one low-energy direction, 128 gave zero, and 256 gave one again. We can now explain the first change for every file. The 64-cell rule samples the peaks. Doubling it moves the samples to the sides of the peaks, exactly at the strict cutoff. A zero on the finer grid can coexist with many solutions. [Grid proof and measurements](research/folded-variational-index.md#why-does-refining-an-exact-grid-erase-the-answer)

I also tried letting a particle find a peak and spend more time there. A suitable waiting rate puts at least half the equilibrium mass on witnesses. But even on a tautology, a particle released in the middle starts in a large empty interval. Lean gives a bound on the time to its first hit from that starting point. On $J$ grid sites, a constant chance of reaching any peak takes order $J^2$ fair local moves. A calculation that could skip ahead to that time and report only the yes/no threshold in polynomial time would decide SAT. [Local walk and its clock](research/folded-pulse-walk.md)

## 2026-11-24 · Can the wiring itself draw the right elliptic curve?

Counting points on a supplied elliptic curve is already efficient. The interesting part is getting its coefficients from a SAT file. I tried a circle built from blocks with six ways to connect three outgoing wires. The raw clauses let a reader track three candidate assignment patterns all the way around. From their surviving multiplicity it writes a curve over the five-element field. Six projective points means no solution. Eight or nine means yes. Comparing 126 distinct files against an independent ordinary solver confirmed both answers. Ordinary propagation also handled these files with modest branching. [Curve, recognition and comparison](research/wiring-curve-trace.md)

The restriction on those three patterns matters. I checked a different connected wiring in which every copy has five solutions. Any joint measurement modulo five that omits even one copy gives zero, precisely the answer from a matched unsatisfiable wiring. Pinning one bit in every copy separates them. The ordinary raw reader can tell the fixtures apart at the eighth bit. This makes the failure quite specific and suggests asking whether another field representation can keep the missing information. [Sharp measurement threshold](research/wiring-curve-trace.md#when-local-measurements-cannot-recover-a-missing-residue)

## 2026-11-24 · How can one solution require exponentially much ink?

Three-valued arithmetic gave us an exact way to decide an exactly-one wiring. Multiply the coordinate expressions that must all be nonzero. If the resulting function takes a nonzero value anywhere, we can recover a Boolean assignment and check it against the original file. A four-site example showed what gets lost in the word “multiply.” Its one solution is easy to find. With $k$ independent copies, writing out the reduced polynomial needs exactly $2^k$ nonzero terms. Even renaming all the parameter settings leaves that count intact. Keeping the product in factors costs only four factors per copy. This is a limit on the expanded representation a reader chooses. [Calculation and four-site test](research/ternary-parameter-grid.md)

## 2026-11-24 · Which information has to cross the join?

The first pair of twelve-station rings seemed to fool the curve. One file had 1,280 solutions and its matched partner had none. Counting modulo five erased the difference. Adding up the local constraints exposed a bit that must enter and leave each section with the same value. Keeping a separate count for each value let us construct a curve that gives nine points on the first file and six on its partner. On longer rings, the two ends can demand opposite bits even when every individual section has a solution. [Boundary calculation and exact counts](research/crossed-boundary-counts.md)

The comparison changed which experiment was worth pursuing next. Renaming the longest contradictory file made a branching solver try thousands of choices. A different ordinary solver eliminated sites in an order that exposed at most five neighbors at a time. Lean proves a constant upper bound for every ring in this family, however long the ring grows or how the twelve wires in each section are permuted. I’m now looking at a physical detector on which nearby assignments can share a readout whenever they have the same possible futures. [Ordinary solver comparison](research/crossed-boundary-counts.md#what-the-ordinary-solvers-see)

## 2026-11-24 · How much of a partial assignment does a detector need?

A clause on three consecutive variables rules out one three-bit pattern at a known position. While reading a candidate from left to right, the detector only needs to remember the longest ending that could still complete a forbidden pattern. Trying both next bits lets many histories arrive at the same state. I gave each final state one small interval, with a dip at its center if any legal history reached it. The dip survives a one-unit measurement error. On 496 matched test files, the integer heights gave the expected answer, including on pairs that differ in just one sign. [Reader and physical mesh](research/anchored-zero-reader.md)

## 2026-11-24 · Can reordering the bits always shrink that record?

A grid gave a decisive test. Write one rule for each edge saying that its two endpoints cannot both be selected. No matter how we order the sites on a line, some neighboring sites land far apart. Select that pair and vary a set of isolated sites between them. Only their common edge is violated, so a substring that rules out this choice must see both ends. Everything we varied between them now has to appear in that substring too. Lean proves that the required list can exceed every polynomial in the original file length, under every order. Yet selecting no sites solves every one of these files. A physical cost for describing all the assignments still leaves open how cheaply a device can decide whether one exists. [All-order lower bound and the easy witness](research/anchored-zero-reader.md#why-a-better-variable-order-can-still-fail)
