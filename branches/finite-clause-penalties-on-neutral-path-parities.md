# Finite clause penalties in the neutral opposed-pair SAT readout

The equal-weight path can tolerate a fixed positive penalty on every final clause check if the source has a constant unsatisfiability gap. In the fixed bank for ordinary SAT, allowing even one enabled final check to fail at the same penalty can instead make a NO instance overwhelmingly favor YES. A small change in the source formula can be decisive because the active sector rewards each permitted old word with exponentially many completions.

Use the printed construction with $m$ slots, $n$ old variables, $p=5m+4$ baseline bits, $2p$ reward bits and $`K<36p`$ physical edge parities. Keep the opposed matching, sign and copy tables, control and reward gates, and the first OR of each clause hard. Give a failed enabled *final* OR test weight $`\eta\in[0,1]`$ on a specified set of slots. The other enabled final tests remain hard. Disabled slots retain their original tables. These are two rounds on the same unsigned path. Every feasible syndrome still has exactly $K/2$ odd coordinates. All results below hold at every original admissible compiler strength and legal private order. [Hard neutral construction and microscopic comparison](sat-from-the-multiplicity-of-neutral-path-parities.md)

## The statistic that replaces the satisfying-assignment count

Let $H$ be the enabled hard source clauses and $`V_S(x)`$ the number of failed softened source clauses. Put
```math
  Z=\sum_{x\models H}\eta^{V_S(x)}.
```
The reference mass ratio of first-bit one to zero is exactly
```math
  R=2^{-p}+2^p Z .
```
Indeed at switch zero there are $2^p$ baseline completions. At switch one the inactive dummy contributes one. For each active old word the hard tables uniquely determine all sign, OR, split and opposed wires, up to the $2p$ independent reward bits. The enabled final test fails precisely when its old clause fails. Inactive words have no failed final tests. Variables occurring only in disabled slots still count as free active variables.

Let $`B=2^{K/200}`$. Every supported syndrome has the same unnormalized homogeneous base mass, and its actual microscopic mass lies between that base mass and $B$ times it in common units. Multiplication by a nonnegative likelihood preserves both bounds on summation. Thus the physical first-bit odds are in $`[R/B,BR]`$. The comparison uses one factor $B$ even when some enabled clauses are hard and others are soft.

## A single leaking gate in the fixed bank

Use all $`m=8\binom n3`$ proper signed clause slots for $`n\ge3`$, enabling all eight corners on variables $1,2,3$ and disabling the rest. The enabled formula is unsatisfiable. Keep seven of its eight final tests hard. Any old word satisfying these seven has the unique forbidden triple of the eighth and necessarily pays its one soft penalty. Hence $`Z=2^{n-3}\eta`$. For every fixed $`\eta>0`$,
```math
  \frac{\Pr(s=0)}{\Pr(s=1)}
       \le \frac{B}{2^{p+n-3}\eta}
       < \frac{2^{-0.82p-n+3}}{\eta}.
```
The true bit for this NO instance is zero under the original hard evidence. As the bank grows at fixed leakage it instead outputs one with probability tending to one. Maintaining probability at least $3/4$ for zero on this family requires $`\eta\le B\,2^{-p-n+3}/3`$. This obstruction uses only the eight enabled clauses and holds for any choice of which one is softened.

At the same penalty $`\eta=2^{-256}`$, the 4-variable bank has $p=164,K=4332$, and physical one-to-zero odds below $`2^{-69}`$. The 5-variable bank already has $p=404,K=10758$ and odds above $`2^{96}`$. Exact reference counts and the microscopic comparison certify both bounds.

## A fixed-penalty positive result with a gap in the printed slots

Now print the gap formula directly. All $m$ slots are enabled and all final clause tests have penalty $`\eta=2^{-256}`$. Use the perfect-completeness gap with minimum NO loss at least $m/16$. Repeat clauses uniformly if necessary so $`m\ge32`$, and drop unused variables so $`n\le3m`$. On YES, $`Z\ge1`$, giving wrong-bit odds at most $`B2^{-p}<2^{-0.82p}`$. On NO,
```math
   Z\le 2^n 2^{-16m},\qquad
   \frac{\Pr(s=1)}{\Pr(s=0)}
       \le B2^{-p}+B2^{p+n-16m}<2^{-4p/5}.
```
For the last inequality use $`K/200<0.18p`$. The first summand is less than half the claimed bound since $`p\ge164`$. The second has base-two logarithm at most $`4.72-7.1m<-4p/5-1`$. Thus the same exponential probability margin holds on both promises. Reducing SAT to these direct slots uses Håstad's perfect-completeness E3-SAT gap with $`\epsilon=1/16`$. The fixed-bank counterexample has only one obligatory failure among its growing number of slots and falls outside this hypothesis. [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

The scope of the finite penalty matters. This construction keeps the hard opposed matching and internal logic, so its compatible syndromes still have constant weight. The separate balanced-expander construction admits every parity word by softening *both entire rounds* with a strength-dependent penalty. [Full-support construction](two-positive-rounds-on-the-first-physical-path-parity.md)

## Computing the reference odds on a certified class

When all enabled final checks use the same penalty, compute the full source loss histogram $`N_j`$ on the old Boolean cube. Then $`Z=\sum_j N_j\eta^j`$. The published native-loss trellis supplies that histogram in $`2^w\mathop{\mathrm{poly}}\nolimits(\text{input length})`$ bit time for a certified character order of interface width $w$. Use the complete cube, including assignments that violate any visible XOR packets. Hard-extracting such packets would discard some positive terms. The executable returns the certified width, exact rational reference odds and physical odds bounds using $`2^{\lceil K/200\rceil}`$. Those bounds decide the physical majority whenever they lie on the same side of one. For rational $`\eta`$, its encoding length enters the polynomial cost. [Character-interface algorithm](sampling-verified-words-across-residual-character-cuts.md)

Planarity of the signed pair terms, including a common reference vertex for the one-site fields, gives the same exact histogram without a width restriction. On matched grid scopes every character order has width at least a constant times the side length. At the fixed cold activity, deleting terms of total absolute eighth-cost coefficient $d$ changes the base-two log of the reference partition by at most $32d$. The 23,214-edge printed control gives physical odds above $`2^{854}`$ and below $`2^{-766}`$ on the respective promises. [Planar determinant, exact draws and evidence](planar-pair-histograms-for-the-cold-clause-readout.md)

On the cyclic triples $`(x_i,x_{i+1},x_{i+2})`$, the YES control prints nine positive copies per site. The NO control prints the eight corners plus one positive copy. Its loss is the cycle length plus the number of all-zero triples. At 12 and 32 sites the implemented orders have width five on both signings and the physical odds bounds decide all four instances. The small checker separately tests 53,248 logical words against the actual printed parity masks, compares 40 pairs of sector masses with literal old-clause weights, and verifies the bank bounds by exact integer inequalities. Run the checker from the repository root with the command below. [Executable and reusable odds calculation](../experiments/check_neutral_soft_clause_tests.py)

    python3 -B experiments/check_neutral_soft_clause_tests.py
