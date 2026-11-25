# A SAT decision in the energy of one ring

Every binary SAT file specifies a ring of one-bit stations and a permutation of copy wires. A single fixed energy function distinguishes satisfiable and unsatisfiable sources by its minimum. Its real-valued relaxation has the same minimum on both. The construction allows copy wires to connect distant stations. The time required to reach the discrete minimum from the input remains open. [Source-level decision theorem](../PhysicalPnp/SingleRailSpinDecision.lean)

## From ordinary clauses to one ring

Let $L$ be the number of input bits. Parse the source, pack its numeric names, and express each clause as a sequence of positive exact-one junctions. The sequence records whether any literal so far is true. Malformed words and clauses with no literals produce an explicit contradiction. The empty list of clauses remains satisfiable. The result has $M\le18+2L$ triples. There is an explicit signed assignment to all these triples, including those compiled from a contradiction. [Binary front end](../PhysicalPnp/WiringSATTriplesRaw.lean) · [Signed assignment](../PhysicalPnp/WiringSATTriplesInteger.lean)

The next stage assigns each of the three ports a column and cycles through the occurrences of each variable. This gives two permutations on $30M$ data sites. To turn the first permutation into a prescribed circular rail, replace each old site $i$ by seven consecutive stations. In a Boolean solution their values are $0,1,0,0,1-x_i,x_i,x_{e(i)}$, where $e$ was the old rail. Three internal equations force the boundary zeros. Each old Boolean model extends uniquely through this seven-station replacement. The new copy destinations carry the old routing. The resulting $N=210M$ stations obey

$$x_i+x_{i+1\bmod N}+x_{p(i)}=1.$$

All three ports of every row are distinct. Each variable appears once in each of the three positions. In the reduced incidence graph the successive variables and junctions form an alternating cycle, and the copy edges are a perfect matching. The $N$ bits count the dynamical wire values. Specifying the copy permutation and transmitting signals along its connections carry their own costs. [Occurrence routing](../PhysicalPnp/WiringTripleRouting.lean) · [Seven-station replacement](../PhysicalPnp/WiringSingleRail.lean) · [Model correspondence](../PhysicalPnp/WiringSingleRailStates.lean) · [Full reduction](../PhysicalPnp/SingleRailSAT.lean)

## One bit, finite penalties and real amplitudes

Set $r_i=x_i+x_{i+1}+x_{p(i)}-1$. Give every station and every discrepancy the same unit weight. For the energy $H=\sum_i x_i^2+\sum_i r_i^2$, every Boolean configuration is allowed, including ones that violate junctions. A satisfiable source has minimum $N/3$. An unsatisfiable source has minimum at least $N/3+2$. This remains true if each station can take any integer value. The identity

$$3H-N=3\sum_i x_i(x_i-1)+\sum_i(3r_i^2+r_i)$$

explains the gap. For integers each summand is nonnegative and even. Equality requires every wire to be Boolean and every residual to vanish. Since these boards have $3\mid N$, the first possible positive energy difference above $N/3$ is two units. [Integer inequality and witness extraction](../PhysicalPnp/WiringSoftGround.lean)

On bits, let $S$ be the selected stations and $T$ the number of selected port pairs sharing a row, counted with multiplicity. Expansion gives $H=N-2|S|+2T$. Removing one selected endpoint of each such pair produces a conflict-free subset of size at least $|S|-T$. Thus $\min H=N-2\alpha$, where $\alpha$ is the largest conflict-free selection. Each row contributes three pair couplings. Each wire participates in at most six coupling occurrences on these boards. A satisfiable ring packs exactly $N/3$ occupied wires. [Pairwise energy and packing](../PhysicalPnp/WiringSoftGroundPacking.lean)

With real signals, completing the square instead gives

$$H=\frac N{10}+\sum_i(x_i-3/10)^2+\sum_i(r_i+1/10)^2.$$

The unique minimizer is the uniform $3/10$ assignment on every ring. A second experiment imposes the junctions exactly and minimizes only $\sum_i x_i^2$. The real minimum then moves to $N/9$ at uniform $1/3$. In that experiment both verdicts admit a supplied signed solution on levels $-1,0,1,2$. If $q$ wires use either outer level, their exact energy is $N/3+2q$. Finding a signed solution therefore gives a reference point from which to search for a Boolean one. [Real unit-penalty minimum](../PhysicalPnp/WiringSoftGroundReal.lean) · [Exact junctions](../PhysicalPnp/WiringGroundReadout.lean) · [Four-level identity](../PhysicalPnp/WiringFourLevelGround.lean)

## Measurement and preparation

A reading within strictly one energy unit of the one-bit minimum decides the source. For a device reporting energy per station, this requires error strictly below $1/N$. For every $N=12+3j$ there are two proper rings with identical rail and file length, opposite verdicts and one-bit minima $N/3$ and $N/3+2$. The midpoint $1/3+1/N$ is an admissible mean reading for both if the tolerance includes its endpoint. Knowing the station count and exact file length still leaves that observation ambiguous. These energy units refer to the specified couplings. The model specifies a static observable and contains no quantum measurement law or elapsed-time bound for preparing a minimum. [Readout](../PhysicalPnp/SingleRailSpinDecision.lean) · [Matched unit-penalty controls](../PhysicalPnp/WiringSoftGroundMean.lean) · [Exact-junction controls](../PhysicalPnp/WiringGroundMean.lean)

The same comparison can account for fabrication and readout errors separately. Allow each station to assign any perturbed energy to each of its eight possible local settings, always within $\delta$ of the specified value. Even if this changes the minimizing configuration, the perturbed minimum differs by at most $N\delta$ from the ideal one. If the meter adds error at most $\eta$, the condition $N\delta+\eta<1$ suffices. At $\delta=1/N$, unknown additive offsets of opposite signs on the two matched rings give exactly the same total, even with a perfect meter. Each ideal local term lies between zero and five, so even the exact total fits in $b$ binary digits whenever $5N<2^b$. [Local calibration, sharp offset and bit width](../PhysicalPnp/SingleRailCalibration.lean)

On a straight ring of $3m$ sites all exactly feasible integer assignments repeat a triple whose entries sum to one. Distinct solutions differ on at least $2m$ sites. The change from repeated $(-1,1,1)$ to repeated $(0,0,1)$ takes exactly $2m$ single-site moves in an explicit order. Its peak squared row mismatch is three and its total unit-penalty energy rises by just two above the starting value. Every first one-site departure from that start costs at least that much. A macroscopic repair distance can coexist with a constant activation energy. [Feasible states](../PhysicalPnp/WiringGroundLocal.lean) · [Path and sharp barrier](../PhysicalPnp/WiringGroundLocalMove.lean)

## Reproducing the checks

Two 23-bit source files contain a repeated negative unit and a pair of opposing units, respectively. Both produce 3,780 stations and 3,033,403 output bits. The regression parses all 45,360 clauses and checks the supplied signed assignment on all 11,340 numerical junctions. The supplied vector has energy 1,260 on the satisfiable source and 1,344 on the unsatisfiable source. The latter value is an upper bound obtained from that vector. The empty formula and a malformed word exercise both fallback cases. Run `lake env lean --run scripts/CheckSingleRailSAT.lean`. [Certificate and file check](../scripts/CheckSingleRailSAT.lean) · [Stream parser equivalence for every word](../PhysicalPnp/WiringStreamParse.lean)

Exhaustively enumerating every Boolean setting on smaller matched rings also checks the pair expansion independently. Each row of the table gives values for the satisfiable and unsatisfiable files in that order. Run `lake env lean --run scripts/CheckSingleRailEnergy.lean`. [Energy census](../scripts/CheckSingleRailEnergy.lean)

| Stations | File bits each | Settings per file | Minimum energies | Largest packings | Minimizing settings |
| ---: | ---: | ---: | --- | --- | --- |
| 12 | 4,291 | 4,096 | 4, 6 | 4, 3 | 1, 47 |
| 15 | 5,578 | 32,768 | 5, 7 | 5, 4 | 2, 95 |

## What would settle the complexity question?

The matched files also admit an ordinary algebraic test that bypasses the energy meter. On every negative member, six rows force $x_4=1-2x_1$ and $x_8=4x_1-1$ at the original core addresses. Consequently, for $q(t)=t(t-1)$,

$$q(x_8)-2q(x_4)-8q(x_1)=2.$$

Each term vanishes on a Boolean solution, giving a contradiction using the same six rows at every size. Even a normalized additive evaluator assigning zero to every Boolean defect fails this check after the linear row equations are imposed. On the positive files an actual Boolean assignment passes. For a test of broader scope, the odd complete graph perfect-matching principle has known growing sum-of-squares degree requirements. Transferring such a result to this ring encoding requires accounting for each auxiliary wire in the degree bound. [Six-row certificate](../PhysicalPnp/WiringGroundQuadraticTest.lean) · [Potechin, sum-of-squares bounds from symmetry](https://arxiv.org/abs/1711.11469)

`SingleRailSAT.Spin.inP_iff` says that a deterministic polynomial-time tape decider for the one-bit threshold **from the original binary source** exists exactly when $P=NP$. The ring compiler has an explicit polynomial ledger for parsing, indexed lookups, routing and writing the actual bits. A solver whose input is an already mounted ring uses a separate interface. Transferring its native clock back to the source through `MachineReduction.pullback` still requires the exact fresh-tape writer `MachineReduction.Writes SingleRailSAT.file`. A lower bound for all source deciders would settle the negative direction. A bound limited to local moves or to the aggregate dial constrains those protocols. [End-to-end criterion](../PhysicalPnp/SingleRailSpinDecision.lean) · [Indexed construction cost](../PhysicalPnp/SingleRailSATWork.lean) · [Fresh-tape transfer](../PhysicalPnp/SingleRailGroundDecision.lean) · [Adaptive measurements](weighted-wiring-probes.md)

The underlying ideas have precedents. Lucas gives Ising encodings for exact cover and independent set. Moore and Robson prove hardness for planar cubic monotone 1-in-3 SAT. Pilz studies a planar incidence graph augmented by a cycle visiting the variables and then the clauses. Here the compilation supplies an alternating incidence cycle and allows crossed copy wires. The experimentally distinctive comparison is between integer, Boolean and continuous minima on exactly the same numerical wiring. [Lucas, 2014](https://doi.org/10.3389/fphy.2014.00005) · [Moore and Robson](https://arxiv.org/abs/math/0003039) · [Pilz, 2018](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SWAT.2018.31)
