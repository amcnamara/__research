# Two minimum circuits with opposite costs for choosing supported signals

A SAT cover can have **a single unsatisfiable input supporting each whole accepting proof**, yet choosing a condition on which to hold the right signals true can require linearly many bits in the number of SAT variables. This remains true even for a minimum-size circuit for its function. Another minimum circuit for **the same function** needs zero bits.

This is a limit on [the proposed choice rule](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit). The rule is meant to help find proofs for arbitrary polynomial signed circuits. It would suffice to control the choice under the extra hypothesis that no such proof exists. The example does not satisfy that hypothesis. It also uses its own input distribution. These distinctions leave [SIZE](../OBLIGATIONS.md) open.

## Exactly the same SAT inputs and gate count

Use all $`n=8\binom v3`$ permissions for signed clauses on three distinct names, zero requiring the clause. Take $`K\ge2`$ and $`B=\lfloor(v-6)/(K+4)\rfloor\ge1`$. In each of $B$ disjoint blocks use $`K-1`$ variables $`x_1,\ldots,x_{K-1}`$, two pairs of pads $`a,u`$ and $`c,w`$, and one extra variable $z$. Take the $K$ rows
```math
x_1,\quad \neg x_j\lor x_{j+1}\quad(1\le j\le K-2),\quad \neg x_{K-1}.
```
Together they are inconsistent. Omit any one row and the assignment true up to the break, false from the break onward, works. Pad each unit by both available pads in all four signs, and each binary clause by the first pad in both signs. When all the resulting clauses are required, the constraints on $x$ are exactly the original ones. Do this twice using the two different pairs. Denote the ORs of the associated permissions by $R$ and $S$, each on $`2K+4`$ different inputs. Both must be true on every satisfiable input.

Take $K$ further permissions $`E_j`$ for $`z\lor a\lor x_j`$ and $`z\lor a\lor u`$, listing the latter last. All can be required simultaneously at no cost to the chain, by taking $z$ true. Write $`L=\bigwedge_j E_j`$ and $`D=\bigvee_j\neg E_j`$. For each block use either of the following two implementations.
```math
C_i=(D\land R)\lor(L\land S),\qquad
C'_i=(L\lor R)\land(D\lor S).
```
They agree for all raw inputs by $`D=\neg L`$. Take the AND of all block outputs and the OR $W$ of **all** remaining permissions. These include every sign on two disjoint untouched triples. A satisfiable input has $`W=1`$. Thus both circuits cover every satisfiable input.

Both have precisely
```math
n+KB-1
```
binary AND/OR gates, with both signs at inputs free. Each positive input rail is used once and each negative rail of $E$ once, and there are no other leaves. This is **minimum even among shared circuits** for this Boolean function in this basis. Every $R$ or $S$ bit has a strictly increasing edge of the function by selecting its branch and zeroing the other bits of that OR. The same holds for every bit in $W$. Each $E$ bit has both a strictly increasing and a strictly decreasing edge, by setting its companions to one and choosing $R$ and $S$ to be unequal in the required order. In every case all other factors may be true. Without a required sign the circuit is monotone in the opposite direction, or independent of the bit. So at least $`n+KB`$ distinct sources are needed. In the connected cone of the output, $s$ binary gates and $l$ sources require $`2s\ge s+l-1`$ even with fan-out.

## All proofs have common support

In a proof at a true output follow both children at AND and any one true child at OR. Its part in $W$ uses just one permission. Pick an untouched triple different from the triple of that permission. Set all eight permissions on the chosen triple to zero, leaving the other bits unchanged. This is a genuine unsatisfiable input on which **every visited name is still true**. The choice of negative may depend on the proof.

The same argument works for every true name at every input. There is at most one selected permission from $W$ in a proof of the name. Thus the [pruned function](which-shared-gates-meet-every-accepting-proof.md) of each name agrees with its ordinary function. Pruning sets to zero every name with no true value on any unsatisfiable input, once for the original circuit. Here no true signal is lost.

Recall the ordered test. On a condition $H$, hold every name whose pruned value is true throughout $H$ at one. Keep the other operations and raw positive inputs and replace every remaining negative input by zero. Call this monotone circuit $`M_H`$. A successful choice on $X$ requires both $`X\in H`$ and $`M_H(X)=1`$.

For the primed circuit take the whole cube, giving zero information. At every satisfiable input, the raw positive computations of $R$, $S$ and $W$ already suffice.

## The other minimum circuit

Use a binary array $Z$ of $B$ blocks of length $K$. Map it to $`\pi(Z)`$ by making every permission corresponding to row $j$ of either chain in block $i$ equal to $`Z_{ij}`$. Give $`E_j`$ there the value $`1-Z_{ij}`$. Set all remaining permissions to one. The image of
```math
P=(\{0,1\}^K\setminus\{0\})^B
```
consists of satisfiable inputs by the omitted-row assignments, simultaneously for both padded chains. Outside $P$ a complete chain is required. Sample $Z$ uniformly from $P$ and take $`X=\pi(Z)`$.

For the unprimed circuit, **every successful condition** on any sample satisfies
```math
\pi^{-1}(H)\subseteq P.
```
To see this, each block satisfies $`D\lor C_i`$ everywhere on $H$. If the block output or a conjunction above it is held, this is immediate. Otherwise the reduced block itself must succeed. At the sample $`L=0`$, so the second branch cannot succeed. Indeed every successful reduced name at a point of $H$ is true there in the original circuit, by induction. If the first branch is held it implies the block throughout $H$. Otherwise the reduction of $D$ must succeed. It has only negative sources. Hence its reduced value is independent of the input and it too must be true throughout $H$, implying the block whenever $`R=1`$.

In this last case the conclusion that $D$ holds throughout $H$ suffices directly. On $`\pi(Z')`$ with block $i$ zero we have both $`D=0`$ and $`C_i=0`$. Thus each case excludes every array with that zero block, even though $R$ need not be true at arbitrary points of $H$.

### Exact cost of affine choices

On the full permission space allow arbitrary nonempty affine subspaces over two elements. The minimum mutual information of an always successful rule is
```math
B\log_2\left(\frac{2^K-1}{2^{K-1}}\right).
```
Indeed the preimage of an affine subspace is affine or empty. If the test succeeds anywhere then each block projection of this preimage is an affine subspace missing zero, hence of size at most $`2^{K-1}`$. Even correlated blocks therefore leave at most $`2^{(K-1)B}`$ possibilities. Subtract the conditional entropy bound from $`B\log_2(2^K-1)`$, using injectivity of $\pi$.

To attain the bound, given the sample choose independently a uniform form $`a_i`$ with $`a_i\cdot Z_i=1`$ over two elements. Return the image under $\pi$ of this system of $B$ equations. It is an affine subspace contained in the satisfiable inputs. The pruned output is one throughout, so can itself be held. Each point of $P$ has the same number of incident lists of forms, and each such list has exactly $`2^{(K-1)B}`$ incident points. Thus conditioning on the list leaves the uniform law on that many choices, and returning just the subspace costs no more. At $`K=2`$ this gives $`B\log_2(3/2)`$.

For comparison, on **any** cover for which every positive has a supported proof there is an affine choice costing at most $v$ bits. Give one satisfying assignment and take the subcube requiring every clause false on that assignment to have permission one. The pruned output holds throughout the subcube. Thus the example reaches the order of this general upper bound. Allowing wholly arbitrary sets would be circular here. One can choose the set where the pruned output is true and hold it immediately.

## Modular tests with many accepted values

Even a conjunction of arbitrarily many linear tests with individually chosen accepted sets in a **fixed** finite abelian group $G$ cannot in general make the choice cheap. Take $`|G|\ge2`$. Moreover allow each condition to be any subset of the conjunction admitting pointwise certificates of degree at most $`c_G B`$ over arbitrary fields, for some $`c_G\gt0`$. At each member one polynomial is nonzero there and zero on all excluded points of the conjunction. For sufficiently large **constant** $K$ depending only on $G$, the required information for the first layout is $`\Omega_G(v)`$. The second layout still costs zero.

After pullback by $\pi$, the linear tests on the raw bits remain linear up to constants, and certificate degrees do not go up. It suffices to prove the following density claim on $`KB`$ independent fair bits, **including** zero blocks. Write $A$ for a conjunction as above and $`J\subseteq A\cap P`$ for a subset with certificates relative to $A$. There are $`c,\gamma\gt0`$ depending only on $G$ such that, for all large $B$,
```math
d\le c B\quad\Longrightarrow\quad \Pr[J]\le e^{-\gamma B}.
```
The constants are independent of $K$. We use the small probability of a zero block only **after** proving this inequality.

### Equalities

Combine all singleton tests into one equality in a power of $G$. Write $`h=|G|`$ and take $`1+d\le B/(16h)`$. Choose a maximal dissociated list of its bit coefficients, of length $r$. This means all the subset sums are distinct. If $`r\ge B/(16h\ln(2h))`$, exposing the other bits leaves at most one permitted setting of the chosen bits. This gives the bound $`2^{-r}`$.

Otherwise every coefficient lies in the subgroup generated by the list, by maximality. This subgroup has order at most $`h^r`$ and exponent dividing $h$. At any member of $J$, take the $B$ changes that separately set a whole block to zero. Each bit is constant or affine in just one switch. As
```math
2h(1+r\ln h+d)\le B/4,
```
[the integral identity](one-zero-sum-change-for-a-modular-test-and-a-long-polynomial.md#the-joint-test) supplies a nonempty subset preserving the equality and a nonzero evaluation of the certificate. This gives a member of $J$ with a zero block, impossible. This case permits no members.

### Reduction to equalities

Use [Chattopadhyay and Lovett, Linear Systems Over Finite Abelian Groups, Lemma 17, page 14](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf#page=14). We use their **uniform-cube simplification**, with any auxiliary prime coprime to $h$. We do not infer small density merely from small correlation. Their sparsity parameter $s$ allows the accepted set of a test to depend arbitrarily on up to $s$ bits. The ordinary rows start at sparsity zero.

Keep the equalities and group all remaining tests by subgroup of $G$, with one upper bound on sparsity per subgroup. Ignore identically true tests. For a nontrivial subgroup $F$ currently in use, process its whole system of sparsity at most $s$. For each $`1\le r\le KB`$, the lemma either bounds its uniform probability by $`\exp(-r/C)`$ or decomposes it into at most $`\exp(Cr)`$ systems. Here $`C\ge1`$ depends only on $F$ and $s$. Each new system consists of equalities, tests on $F$ of sparsity at most $`s-1`$ if $`s\gt0`$, and tests on proper subgroups at sparsity at most $`s+|F|^2`$. Equalities on subgroups can all be taken in $G$. Intersect each new system with the untouched tests and equalities. This gives subsets of the original conjunction, so the very same certificates restricted to these subsets work for their intersections with $J$.

Process highest orders first and merge sparsity bounds by maximum. The list of bounds in descending subgroup order decreases lexicographically, using $`{-1}`$ for absent groups. The number of steps and all constants are bounded in terms of $G$ alone. For the trivial group the remaining conditions are juntas on at most $s$ bits. Discard tautologies and stop if an impossible one occurs. If $r$ have disjoint supports their intersection has probability at most $`\exp(-r2^{-s})`$. Otherwise a maximal disjoint collection touches fewer than $`sr`$ bits and meets every support. Split on these bits, fixing them by equalities in $G$, reducing every remaining sparsity by at least one. A fixed bit uses any nonzero coefficient in $G$.

To make the density calculation explicit, work backwards from the equality bound. If the next stage has exponent $\alpha$ in units of $B$, reduce it to at most one and take $`r=\lfloor\alpha B/(2C)\rfloor`$, enlarging $C$ to include the junta step when necessary. For large $B$ this gives either $`\exp(-\alpha B/(4C^2))`$ directly or at most $`\exp(-\alpha B/2)`$ after the union. This proves the claim with positive constants independent of $K$.

Finally choose $K$ so that $`-\ln(1-2^{-K})\lt\gamma/2`$. Conditioning on $P$ then gives probability at most $`\exp(-\gamma B/2)`$ for each possible successful choice. In the product of the two marginal laws of input and choice this also bounds the probability of success. Under their joint law success is certain, so the relative entropy in bits is at least $`\gamma B/(2\ln 2)`$. This proves the information bound. Fixing the group first matters. For example, counting the $K$ bits in each block modulo $`K+1`$ can test nonemptiness directly.

## Checks and limits

The [signed test](../experiments/two_minimum_circuits_with_opposite_costs_for_choosing_supported_signals.py) evaluates both circuits on all sample coordinates, checks each required signed input by a change of output and checks satisfiability from the decoded clauses. For each proof the recursion intersects masks of whole negative supporters at AND, keeping every alternative at OR. On every accepted sample, every possible mask is nonempty.

| Raw inputs | Gates in either implementation | Samples | Largest affine intersection | Information in bits |
| ---: | ---: | ---: | ---: | ---: |
| 6,528 | 6,531 | 9 | 4 | 1.169925 |
| 9,120 | 9,125 | 49 | 16 | 1.614710 |

In the first case there are 307 nonempty affine subspaces in the four-bit parameter space. On their images the unprimed test accepts 0, 1, 2 or 4 samples respectively in 253, 9, 36 and 9 cases. Both controls verify the attaining choice by counting incidences. In both, on the primed circuit the positive computations alone work on every sample.

Lean checks [the negative-source inference](../lean/TheWholeConditionSeenFromAnActiveNegativeBranch.lean) and [the precise guard for a multiplexer and arbitrary conjunctions above it](../lean/TheConditionForcedByASignedMultiplexer.lean). The latter is needed because the extra positive factor can vary on a successful condition. These lemmas use no axioms. A clean replay from `7523ce403` passed with Lean 4.19 at trust zero, with the earlier imports, and the Python tests. The extremal gate count, the distributional arguments and the application of the external simplification lemma are outside the formalization.

A proof using this rule still needs to handle **the choice of layout or the absence of a supported proof**. Neither minimum gate count, a common negative for each proof nor the truth table alone determines the cost of this particular rule on a given circuit.
