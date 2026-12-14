# SAT from the multiplicity of neutral path parities

On the connected unsigned 24-copy physical XOR path, one fixed matching requires the parities of consecutive edge pairs to differ. A second round consists of disjoint truth tables of arity at most three. On the joint evidence the first edge parity is one on YES and zero on NO with error below $`2^{-4p/5}`$, where $p=5m+4$ for $m$ ternary clause slots. Both values of this parity have explicit feasible words on every input. Every feasible syndrome has exactly half its coordinates odd and the same mass in each homogeneous reference phase. The readout comes from counting completions within the two sectors.

All original strengths, all private-letter orders and free physical parents are allowed. Each round individually admits exact expected-polynomial complete physical draws and deterministic relative scores. An exact draw from either round needs exponentially many rejection attempts to satisfy the other in this construction. A polynomial-time quantum estimate of the joint first-bit probability to additive $1/4$ on these inputs would put SAT in BQP. Under the external premise $P=BQP$ this would imply $P=NP$. The reduction supplies the two individual samplers and the separation of the joint probabilities. An efficient joint estimator remains open. [Disjoint physical tables](sampling-disjoint-tables-of-physical-path-parities.md) · [Neutral connector laws](contracting-charged-parity-blocks-on-the-physical-path.md#local-states-and-their-homogeneous-odds)

An entirely binary construction obtains its multiplicity gap with three perfect matchings on a simple cubic graph. Every first-bit value is feasible and every joint word again has weight $K/2$. [Binary multiplicity construction](sat-from-equal-weight-words-in-three-binary-matchings.md)

## Two explicit sectors

Use logical bits $s$ for the readout and $a$ for the active computation, with $`a\Rightarrow s`$. For each old variable that occurs in any slot, use one bit $`X_i`$. Each of the three literal occurrences in a slot has its own output $L$. A ternary table on $`(a,X_i,L)`$ allows only $000$ when $a=0$. When $a=1$ it requires $`L=X_i`$ for a positive occurrence and $`L=1-X_i`$ for a negative one.

In each slot a ternary OR gate sets $`U=L_1\lor L_2`$. An enabled slot then requires $`U\lor L_3=a`$. For a disabled slot the final table permits $000$ and all rows with $a=1$. The auxiliary $U$ is determined even in a disabled slot. The enabled slots specify the input formula $F$; $n$ counts variables in all slots. Thus the active sector has one choice of old and gate bits per satisfying assignment on these $n$ variables. In either inactive sector every old bit and literal output is zero. These constraints all accept logical zero.

Add $p$ baseline bits, each permitted to be one only when $s=0$. Add $2p$ further bits, each permitted to be one only when $a=1$. Each constraint is a binary table. The counts of complete logical assignments in the two sectors are exactly
```math
                   C_0=2^p,\qquad C_1=1+2^{2p}\#\mathrm{SAT}(F).
```
At $s=1,a=0$ there is a unique dummy word. At $s=0,a=0$ the baseline bits are free. Setting all bonus bits to zero gives explicit witnesses for both values of $s$. At $s=a=1$ the old assignment must satisfy $F$ and the further $2p$ bits are free. Every accepted filling has been counted once.

## A fixed opposed matching and a disjoint gate round

Give each of the $D=15m+2+6p$ logical gate occurrences its own wire. The contributions are three literal ternaries and two OR ternaries per slot, one binary control gate, and $3p$ binary bonus gates. For a signal with $d$ occurrences, join its occurrence wires by equality constraints. With two occurrences use a binary equality. For $`d\ge3`$ use a tree of ternary equalities on the $d$ leaves, adding $d-3$ internal wires. A signal with one occurrence needs no equality. Every extension to the internal wires is unique and every wire meets at most two gates. The number $W$ of wires satisfies $`D\le W\le2D`$. Order wires so that the first carries $s$.

Give each wire $i$ consecutive physical path-edge parities $`z_{2i},z_{2i+1}`$, with zero-based indexing. The fixed round $M$ requires the pair to be either $01$ or $10$. The even-index member equals the logical wire. Assign the at most two gate ports of the wire to different pair members and complement that input in its gate mask when using the odd-index member. These translated gate tables form the second round $G$. Every physical edge parity appears in at most one gate table. Unused endpoints may have unrestricted unary tables. Each raw parity has at most three neighbors in the two rounds combined. The logical network is connected through $a,s$, including if the old clauses have disconnected variables. Each equality tree preserves this connectivity. The underlying physical instance is one path.

The simultaneous support is in bijection with the logical words counted above. Its first physical parity is $s$. Every compatible word has weight $W$ among $K=2W$ edge parities. Even before conditioning on $G$, every word allowed by $M$ has that weight. With $p=5m+4$,
```math
           K\le4D=60m+8+24p<36p .
```
The two complete rounds can be printed from the original parent names in polynomial time and each is an input to the disjoint-table physical sampler. [Printed entry point](../experiments/neutral_pair_entropy_sat.py) · [Physical sampling of each round](sampling-disjoint-tables-of-physical-path-parities.md#dependencies-at-arbitrary-separation)

## The first parity under the original physical weights

For any syndrome of weight $W$, let $g$ be its closed homogeneous mass in common physical units, summed over the two phases. The all-order physical comparison gives an unnormalized mass in $`[g,B_Kg]`$ for that syndrome, with $`B_K<2^{K/200}`$. This bound holds after summing all the original microscopic variables. On a set of $C$ compatible words the same endpoints scale by $C$. [Uniform physical comparison for arbitrary sets of syndromes](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

On NO the odds of the wrong sector are at most $`B_K/2^p`$. On YES they are at most $`B_K2^p/(1+2^{2p}\#\mathrm{SAT}(F))\lt B_K/2^p`$. Therefore
```math
           \Pr_{\rm physical}(\text{wrong first parity}\mid M\cap G)
                    <2^{K/200-p}<2^{-4p/5}.
```
Both sectors have the same minimum and maximum Hamming weights, and the two supplied feasible witnesses have the same closed mass. On YES, a full draw encodes an actual satisfying old assignment except with probability at most $`B_K(2^p+1)/2^{2p}`$. The assignment can be read and checked in the original formula.

## A fixed gate geometry at each old variable count

Take one slot for each of the $`8\binom n3`$ signed proper clauses on $`n\ge3`$ variables. Enable just the clauses of the input. The complete physical path, opposed matching, assignment of ports, sign gates and gate scopes can now be fixed at each $n$. The formula changes only which final slot gates have the ordinary OR mask. This polynomial-size bank handles proper 3-SAT; the direct slot construction also handles repeated literals. Disabling every slot still lets each active old assignment extend uniquely.

For $n=4$ enable all eight signed clauses on the first three variables for NO. For YES enable the four signs of the first two literals in $`(\pm X_1,\pm X_2,X_4)`$ and the four in $`(\pm X_1,\pm X_3,X_4)`$. The latter formula is equivalent to $`X_4`$ and has eight satisfying old assignments. Both inputs have 32 slots, 164 baseline bits, 4,332 physical parities, identical raw gate scopes and identical histograms of gate masks by arity. There are 2,166 odd parities in every compatible word. On NO the wrong probability is below $`2^{-142.34}`$, and on YES it is below $`2^{-145.34}`$, using the actual path length. The input still specifies which gates enforce their slots.

## Cost of using either single-round draw

The law conditioned on the matching alone has $2^W$ supported syndrome words, one per wire orientation. They all have closed mass $g$. Against this proposal,
```math
  \Pr(G\mid M)\le B_K(C_0+C_1)/2^W
       \le 3\cdot 2^{K/200+n+2p-W}<2^{-2p}.
```
Here $`n\le3m\le p`$, $`W\ge D\ge6p`$ and $`p\ge4`$. For any target obtained by conditioning its proposal, the full relative second moment is the reciprocal of this acceptance probability. This compares the exact physical laws, with arbitrary correlations in their microscopic completions.

For the reverse direction, each of the $3p$ bonus signals has one occurrence. Its opposed mate is unread in the gate round. Fix every microscopic variable except the 24 individual outputs on each such mate. The required parity at every mate is then specified by the other member of its pair. At the fixed exterior all these remaining outputs are independent. Each parity has probability at least
```math
  \beta=\frac{1-[(B-1)/(B+1)]^{24}}{2}>0,\qquad B=(342/341)^{9a_{\rm rep}},
```
of either value, where $`a_{\rm rep}`$ is the original private repetition strength. The gate evidence is already decided at this exterior. Thus $`\Pr(M\mid G)\le(1-\beta)^{3p}`$ even after averaging over the gate-conditioned exterior. The reverse proposal also has exponential full relative second moment at each fixed strength. In any coupling of the two single-round draws, agreement requires the matching-side draw to pass the gates. [Conditional output odds and independence](conditioning-the-physical-xor-path-on-coupled-parities.md#the-conditional-output-law)

## Reproduction

Run `python3 -B experiments/check_neutral_pair_entropy_sat.py`. Five small wire networks exhaust 82,004 raw physical parity words, including splitters with internal wires. Five gated inputs exhaust 69,664 logical assignments and give 63 distinct accepted physical syndromes across the fixtures. The four-variable circuit checks both supplied witnesses, the two sector counts, identical gate-mask histograms and the quantitative errors with integer arithmetic. Sixty mixtures of heterogeneous exteriors check the unused-mate rejection bound. A 6,599-row printed fixture exercises both disjoint-table constructors and verifies eight equal homogeneous atom weights. An independent dispersed four-edge miniature contracts all sixteen original syndrome masses. Conditioning on its two opposed pairs and one gate leaves three words. Its true first-bit probability is approximately $0.33333333333333304$, and exact arithmetic distinguishes it from the reference value $1/3$. Both full second-moment identities are checked with the original integer weights. [Compiler](../experiments/neutral_pair_entropy_sat.py) · [Independent controls](../experiments/check_neutral_pair_entropy_sat.py)
