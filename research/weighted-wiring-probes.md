# How many phase channels preserve the SAT decision?

A fixed bank of nine-position phase channels can preserve the satisfiability of every wiring in this model exactly when it has enough distinct labels for the rows. For $n=12+3j$ rows and $k$ channels the threshold is $n\le 9^k$. The observer knows the rail and the data-wire addresses. It can choose any trial assignment, repeat the experiment, and choose later trials using earlier readings. Each channel uses the same published row weights on every installation of that size. [The capacity theorem on the original binary files](../PhysicalPnp/WiringProbeDecisionRaw.lean)

## What the instrument observes

Row $i$ must have exactly one live wire among $i$, its neighbor $e(i)$ on the known rail, and its copy destination $p(i)$. The copy destinations form an unknown permutation. Set the wires to trial values $x$. A channel with row weights $w$ returns the weighted sum of the row discrepancies,

$$
S_p(x)=\sum_i w_i\bigl(1-x_i-x_{e(i)}-x_{p(i)}\bigr).
$$

The code parses the original numerical SAT clauses, verifies the station packets and follows each copy to its data wire. For a nine-position channel all additions take place modulo nine. If the destinations of rows $a$ and $b$ are exchanged, the change in the reading is exactly

$$
(w_a-w_b)\bigl(x_{p(a)}-x_{p(b)}\bigr).
$$

This identity holds over every commutative ring. When $w_a=w_b$, the complete function of the trial values is identical before and after the exchange. Adaptive choices and arbitrarily accurate final measurements receive identical answers. When the weights differ, setting one exchanged destination to one and all other wires to zero exposes the difference. [Exchange identity and raw trial reader](../PhysicalPnp/WiringProbeExchangeRead.lean)

## An exchange that changes the answer

The first file has twelve stations on a cyclic rail. Its copy destinations in row order are $(3,5,0,1,6,9,11,10,4,8,2,7)$. Selecting wires 3, 5, 8 and 11 satisfies it. The second file exchanges the destinations of rows 0 and 10. Every reduced row still has three distinct wires and all twelve unordered triples are distinct. Its first few equations force $x_0=x_5$ and $x_1=x_3$. Then $2x_1+x_4=1$ forces $x_4=1$ on Boolean wires. The next rows force $x_5=x_6=0$ and $x_9=1$, while row 8 requires $x_8+x_9+x_4=1$. [Boolean contradiction](../PhysicalPnp/WiringProbeExchange.lean)

The negative file admits the signed integer assignment $(0,0,1,0,1,0,0,1,-1,1,1,0)$. Its extension solves every original junction equation over every ring. The six weights $(1,4,7,1,1,7)$ from the crossed grid give rows 0 and 10 the same weight. Both 4,291-bit files therefore respond identically to every trial. The original port's fixed trial returns zero on both. Changing just row 10's weight to two distinguishes them on a single pulse at wire 2 or 3. [Parsed integer feasibility](../PhysicalPnp/WiringProbeExchange.lean) · [All-trial equality](../PhysicalPnp/WiringProbeExchangeRead.lean) · [Raw-file regression](../scripts/CheckWiringProbeExchange.lean)

## Why the threshold is exact

Each row carries a vector of its $k$ weights. If two rows have the same vector, place the two critical stations there. Add $j$ independent satisfiable triangles to reach $12+3j$ rows and give both files the same known rail. All $k$ readings agree on every trial. One file is satisfiable and the other is unsatisfiable. Thus even retaining the decision requires every row to have a distinct vector across this class. There are $9^k$ vectors. [Placement, equal file lengths and SAT lower bound](../PhysicalPnp/WiringProbeDecisionCapacity.lean)

When $n\le 9^k$, assign to each row the $k$ base-nine digits of its index as its vector. In each channel take a baseline reading and a separate reading with each wire pulsed to one. Subtracting the pulse reading from the baseline gives the total coefficient of the chosen wire. Subtract its own weight and that of its known predecessor on the rail. The result is one digit of the row that sends a copy to that wire. All $k$ digits reveal the source. This schedule uses $k(n+1)$ scalar readings and works for every copy permutation. Two channels suffice through 81 rows. Three are necessary at 84 rows. [Exact capacity and digit decoder](../PhysicalPnp/WiringProbeRecovery.lean) · [Recovery from raw numerical names](../PhysicalPnp/WiringProbeRecoveryRaw.lean)

On the twelve-station pair, the executable took 26 readings per file, recovered every destination and obtained the two correct Boolean answers by enumerating assignments on the recovered wiring. Run `lake env lean --run scripts/CheckWiringProbeExchange.lean` to repeat it. The upper bound assumes each nine-position reading returns the correct residue. The earlier noise calculation concerns the two prescribed final phases on the crossed grid. [Executable check](../scripts/CheckWiringProbeExchange.lean) · [Analog measurement assumptions](nonperiodic-wire-phases.md#what-would-the-device-measure)

## What if the dial weights can change after each reading?

A single programmable dial can recover all copy destinations. With $k=\lceil\log_9 n\rceil$ digit positions, cycle through the positions and record a baseline plus a pulse on each of the $n$ wires. This uses $(n+1)k$ readings. Conversely, a reader that recovers every permutation needs $9^t\ge n!$ after $t$ readings, even if it reprograms both the weights and pulse after each observed digit. Each permutation must give a different transcript. With a finite uniform random seed independent of the wiring, success probability at least two thirds on every permutation still requires $3\cdot9^t\ge2n!$. [Programmable decoder](../PhysicalPnp/WiringAdaptiveProbe.lean) · [Transcript count](../PhysicalPnp/WiringAdaptiveProbeCapacity.lean) · [Seeded observer](../PhysicalPnp/WiringAdaptiveProbeReliability.lean)

Deciding SAT alone can also require many dial readings. Put two independently controlled switches in each of $b$ blocks. The word is satisfiable exactly when no block has both switches set. For each dial setting, each switch owner can compute a residue from its own switches. Together those two residues determine the answer to that query. Crossing two transcripts that agree would misclassify one of the mixed switch configurations. It follows that an exact deterministic reader needs $2^b\le81^t$. Joining the blocks into a single fixed ring gives $42b$ stations, and one calibrated reading per block suffices. On a ring of 84 stations all 16 files had 42,739 bits. Nine were satisfiable and seven unsatisfiable. [Crossing argument](../PhysicalPnp/WiringAdaptiveProbeDialogue.lean) · [Connected ring and upper bound](../PhysicalPnp/WiringAdaptiveProbeConnected.lean) · [Executable census](../scripts/CheckWiringAdaptiveProbe.lean)

## What carries back to complexity theory?

One fixed channel can lose the answer even when it can be queried indefinitely. A logarithmic number of channels restores enough information for exhaustive Boolean search. The open complexity question concerns the work of deciding feasibility from those readings, or from the original file, on unrestricted inputs. The lower bound here depends on fixed row weights across installations and an observer restricted to the specified aggregate. A general ordinary algorithm may choose measurements after reading the clauses. [Unrestricted polynomial-time criterion](../PhysicalPnp/ExplicitZeroCompiler.lean)

Related graph-learning work also studies recovery from additive measurements. Bshouty and Mazzawi recover hidden bounded-rank hypergraphs using sums of edge weights inside a chosen set of vertices. Here a trial assigns values to wires in known rail equations and the observable is a weighted discrepancy. The exchange identity supplies a decision-changing pair for this particular instrument. [Bshouty and Mazzawi, STACS 2010](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2010.2496)
