# Revealing positive terms to charge an adaptive parity condition

The [single-block argument](charging-a-common-parity-condition-at-the-first-unsupported-gate.md) charges almost logarithmic rank for discharging gates at the first loss of support. The rank can be made polynomial. The new step is to retain the equations already found, refine the space after each monotone comparison and charge either outcome of a successful comparison to fresh bits of the positive input.

Keep the $v$ truth variables, $`n=8\binom v3`$ permissions and arbitrary fixed polynomial bound on binary gates from that argument. Put
```math
L=\lceil\log_2 n\rceil,\qquad
B=\left\lfloor\frac{v}{100L^5}\right\rfloor,\qquad
r=\left\lfloor\sqrt{BL}\right\rfloor.
```
For all sufficiently large $v$ there is a distribution of satisfiable inputs, independent of the candidate circuit, with the following guarantee for each such circuit. Except on a set of probability $`2^{-\Omega(BL\log L)}`$, simultaneously for **every** true dead name and **every** proof of its truth, stopping at gates or literals identically true on a common affine subspace through this input, with only positive literals left at unstopped leaves, needs rank
```math
\gt r=\Omega(\sqrt v/\log^2 v).
```
The rank is measured after projection to the free bits below. Fixed literals of the projection are free. We can check identity on the projected inputs alone. The equations may be chosen after the proof. Separate choices at different visited gates count only by the rank of their union. In particular each first unsupported conjunction in a failed accepting proof has the stated cost. The conjunction's original value is zero on all unsatisfiable inputs. The entire candidate can accept all of them.

## Sampling the inputs

Use $B$ independent instances of the [three-digit projection](charging-a-common-parity-condition-at-the-first-unsupported-gate.md#a-sparse-satisfiable-input-on-almost-as-many-bits-as-the-catalogue). In each, take
```math
a=L,\qquad k=L^2,\qquad L^9\le p\le 2L^9
```
with $p$ prime. The free bits are indexed by the field of order $p$. A block is feasible if it permits all $k$ distinct values taken on $`1,\ldots,k`$ by some polynomial of degree below $`2a`$. Use disjoint truth variables, permitting omission of every unused clause including those between blocks. Thus the full input is satisfiable exactly when **all** blocks are feasible.

The digit decoders in a block require at most $`12k\lceil p^{1/3}\rceil`$ truth variables including their leaves. Horner evaluation costs $`O(ka\log^2 p)`$ binary gates. Checking ranges, converting each value to three digits by division and comparing the $`\binom k2`$ pairs costs $`O(k\log^2 p+k^2\log p)`$ more. The guesses and ternary conversion fit in these orders as well. This totals less than $`100L^5`$ variables including pads for large $L$.

Write $`Y_b`$ for the support of a uniform polynomial in block $b$, conditioned on all values distinct, and $Y$ for their concatenation. Every set $J$ of at most $`2a`$ positions within one block satisfies
```math
\Pr[J\subseteq Y_b]\le\theta^{|J|},\qquad
\theta=2k/p\le 2L^{-7}.
```
Indeed a nonempty set costs at most $`2(k/p)^{|J|}`$ by interpolation and a union bound. On independent fair bits the chance that a whole block is feasible is at most $`p^{2a}2^{-k}=o(1)`$.

## A short list of terms from a monotone circuit

Take any monotone circuit on any subset of the free bits. Its size is at most $S$, where $S$ also bounds the number of original names and the cost of adding an OR over all dead names. Increase $S$ as necessary within the fixed polynomial budget. Suppose the monotone circuit accepts a uniform input with probability below one half. There is a list of **nonempty** sets of input positions such that every accepting input is one on some set in the list. Its counts by size satisfy
```math
N_j\le L^{2j}\quad(1\le j\lt a),\qquad
N_a\le L^{5a}.
```
No terms longer than $a$ are used.

Use the same [robust sunflower theorem, Theorem 1.3](https://arxiv.org/pdf/2012.03883v2#page=4) and gate approximation as in the single-block proof, now with $`\epsilon=2^{-L(\log_2 L)^2}`$. Keep at most $`L^{2j}`$ terms of each length $j$ from one to $a$. This suffices since $`2C\log(a/\epsilon)\lt L^2`$ eventually. A constant one uses just the empty term. In combining two approximate values, keep a record of **one** subset containing $a$ positions of each discarded union of size greater than $a$. Compress remaining families that exceed the length thresholds by replacing robust sunflowers by their cores. Use the constant simplification if the empty term appears.

With $`D=1+\sum_{j=1}^a L^{2j}`$, at most $`S(2D+D^2)`$ unions can be discarded, and at most as many compression steps are needed. Thus the total probability of adding a false positive is at most $`S(2D+D^2)\epsilon=o(1)`$ on uniform inputs. The final approximation cannot contain the empty term. Include all its terms and the recorded subsets of size $a$ in the list. The counts follow from $`\log S=O(L)`$. An accepting input either satisfies a final term or suffered a loss somewhere. The first loss in topological order requires a true discarded union there, so its recorded subset is all ones. This deterministic alternative avoids paying a separate probability of error on positives after each refinement.

## Refining a space without charging an equation twice

Fix a proposed cheap proof on the actual sample $Y$. Let $H$ be its affine condition pulled back to the free bits. It contains $Y$, has rank at most $r$ and is unknown to the following construction. We describe a tree built from the circuit and the law alone. A successful path may depend arbitrarily on the proof and on $Y$.

At a node keep an affine space $W$ through $Y$ in the following form.

* Some coordinates are fixed at revealed values.
* Some are pivots, known to be zero on the sample. Their values on $W$ are affine functions of the remaining coordinates.
* All remaining coordinates are independent parameters on $W$, called active. On the sample their values have not yet been revealed.

Initially $W$ is the whole cube. Record each one discovered among active positions. When a block has accumulated $a$ such ones, reveal the whole block of the sample and fix its remaining **active** positions at those values. Its pivots stay pivots. Do not count any additional ones from this revelation. Call the block finished. Recompute affine expressions by substitution at each fixing. We interrupt a search for a pivot to do this if needed. When recording a whole term, first record the term in full, then finish each block with at least $a$ discoveries. Such a block has at most $`2a`$ discoveries, since each term has at most $a$ positions.

Stop after at least $`Ba/2`$ recorded ones. Before stopping, fewer than $`B/2`$ blocks are finished. There are at most $r$ pivots and $`r=o(B)`$, so some block is untouched by pivots and unfinished. If it has $j$ recorded ones, its uniform distribution on $W$ is a fair cube with precisely those $j$ positions fixed at one. This uses the convention that positions queried as zero for pivot selection become pivots. Thus
```math
\Pr_W[\text{SAT}]\le 2^j p^{2a}2^{-k}=o(1).
```
This estimate is for uniform points of $W$, independent of how rare the sample is in that space.

**Equation step.** Use original gate and literal values. Put $`\tau=1/(8S)`$. For every name false on a fraction $`\mu\gt\tau`$ of $W$, list both signs of each nonconstant character in active coordinates with Fourier coefficient on that false set of magnitude at least $`\mu/2^r`$. There are at most
```math
Q=2S\,4^r/\tau
```
choices in total by the [squared sum bound](../lean/PickingAnEquationFromAnEmptyAffineSection.lean). If any such name is true throughout $`H\cap W`$, the same [equation argument](charging-a-common-parity-condition-at-the-first-unsupported-gate.md#a-list-of-larger-spaces-chosen-before-the-sample) supplies a listed equation containing $`H\cap W`$. Use such a branch. Intersect $W$ with the equation.

Implement it as follows. Scan the active positions in the equation in a fixed order until finding one that is zero in $Y$. Every one encountered is recorded and fixed as above. Remove positions that cease to be active, substituting their known values in the equation. The first zero becomes a new pivot, solved for in that equation and substituted into the old pivot functions. If the entire equation disappears, discard an inconsistent branch. On a successful path the residual equation in that case is an identity. A full-block revelation during this scan fixes only the remaining active positions of a block that has reached its quota. For the purpose of branching there are two options at each scanned position, record one or take a pivot and end the scan. If the equation has disappeared, the scan ends without that binary choice.

The relative codimension of $`H\cap W`$ in $W$ **drops by one** on intersecting with the equation before any further fixings. Indeed the equation is nonconstant on $W$ and already valid on $`H\cap W`$. Any additional affine restriction through $Y$ cannot increase that relative codimension, by restricting a defining list of equations. This also covers an equation that disappears while scanning. Thus at most $r$ equation steps are needed, even when the term steps below intervene. A tree built without knowing $H$ can suppress any further equation branches after $r$ uses.

**Term step.** Whenever no further equation is needed, every stopped name of the proposed proof is false on at most a fraction $`\tau`$ of $W$. Build a monotone circuit on the active variables by the following rule, which depends only on $W$ and its indicated coordinates.

1. Replace all names with original false fraction at most $`\tau`$ on $W$ by one.
2. Keep the fixed literals at their fixed values. Keep active positive inputs, put positive pivot inputs at zero, and put **all remaining** negated inputs at zero, including negated pivot inputs. Apply these rules only to names not already replaced.
3. Use the original remaining gates, then OR all originally dead names.

On $Y$ the resulting comparison accepts. In particular there is no positive pivot literal in a true proof, and a negated pivot literal must be discharged like any other free negation. On a uniform active input take the corresponding full point of $W$. Outside the errors of the replacements every comparison value implies the original value, up to the added OR. A positive pivot was only lowered. Hence the acceptance probability is at most $`S\tau+\Pr_W[\text{SAT}]\lt1/2`$. The short list supplies a nonempty term true on the sample among active positions. Choose it, record its ones, finish any blocks due and repeat.

The tree permits either kind of step at a node. A term step is included only when the computed comparison has uniform probability below one half. The equation and term lists can be fixed before seeing the sample. Inductively a path for the proposed proof can always proceed to the stopping threshold. It cannot exhaust all active bits earlier, since an unfinished block without pivots is still present.

## The probability of all successful paths

It remains to pay for discoveries even though a successful path may have read the entire sample in advance. Give the root weight one. At a node multiply the probabilities of the exact samples specified for finished blocks and multiply by $`\theta`$ per recorded one in unfinished blocks. Ignore information that a pivot must be zero. This weight bounds the probability of the node's requirements by independence across original blocks. Revealing a block after $j$ discoveries replaces the factor $`\theta^j`$ by the probabilities of its individual completions. Their sum is at most $`\theta^j`$. Thus such revelations never increase total weight. No estimate on a conditional distribution after seeing positive positions is needed.

Modify each weight by multiplying by $L$ for each recorded one, **including** those in finished blocks, and dividing by $`4Q`$ for each equation step. For a single equation choice, the sum of the modified child weights through its scan, before paying for the equation, is at most
```math
1+L\theta+(L\theta)^2+\cdots\le 2
```
times the weight before the scan. At a continuing node a stop with pivot costs at most the current weight, a one costs a factor $`L\theta`$, and if the equation has already disappeared there is only a stop. A full revelation during the scan splits weight without increasing its sum. This proves the geometric bound by induction on remaining active positions. All equation choices together therefore cost at most half the parent weight. All term choices together cost at most the parent weight times
```math
\sum_{j=1}^{a-1} L^{2j}(L\theta)^j+L^{5a}(L\theta)^a=o(1).
```
These estimates apply also to an early stop inside a scan. No path continues indefinitely since a term consumes an active position and equations have a limit. The sum of modified weights at leaves is at most one. The **unmodified** weights at leaves reaching the threshold consequently sum to at most
```math
(4Q)^r L^{-Ba/2}=2^{-\Omega(BL\log L)}.
```
Indeed $`\log_2 Q=2r+O(L)`$, $`r^2\le BL`$, and $`r=o(B)`$. The union bound proves the claim.

## Checks on the charge

[Lean](../lean/CountingFreshOnesInTheAffineConditionTree.lean) checks `FreshOnes.cover` for arbitrary overlaps and the rules `leaf`, `fail`, `reveal`, `scan`, `fork` and `root` in `FreshOnes.Law`. They give a bottom-up check on a finite tree. The allowance is multiplied by two inside a pivot scan. Taking a pivot removes that factor. A fresh one can continue with the factor because $`2L\theta\le1`$. The fork rule charges $`4Q`$ once for a scan, and the root rule removes all remaining factors except the initial equation budget and the reward at the stopping threshold. The construction of the tree, the Fourier application and the asymptotics are by hand.

The [small tests](../experiments/charging_affine_conditions_on_a_first_dead_fragment.py) include three different circuits for the same full 32-permission SAT problem. Break the term for the all-zero truth assignment into branches by partitioning three other input bits into groups and specifying each group's parity. A branch requires the four omissions for that assignment and the chosen parity readings. The disjunction over readings recovers the term. At the chosen sample the unique accepting proof visits all three negated bits. On a projection with three free omissions and those three bits, the first dead conjunction requires exactly one, two or three equations for the respective group counts. Both operands have genuine unsatisfiable supporters. In each layout the check tests all 2,825 affine subspaces through the sample and follows the Fourier choices. A separate pivot comparison checks 120 scans with an old pivot, including 22 cases with two full revelations and no new pivot.

For $`p=7,11`$ the test programs the actual digit permissions, using small unary field arithmetic for replay. The 93-variable and 295-variable programmes have 28 and 55 varying positions tied in groups. Respectively 50 of 128 and 1,211 of 2,048 assignments work, in exact agreement with direct polynomial images. Releasing just one physical position is also tested separately from flipping an entire group. These are checks of the interfaces at small sizes. The written size estimate uses binary arithmetic.

## Boundaries of the argument

A proof using only positive literals is covered by the empty list of equations. A proof using many negative literals might still admit a cheap choice by discharging larger gates. This argument charges that option too. The [earlier information estimate](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md) gives a different guarantee for a distribution on colouring instances. It does not by itself bound the number of parity equations chosen with arbitrary coefficients. The Fourier step here reuses the [single-block calculation](charging-a-common-parity-condition-at-the-first-unsupported-gate.md). The estimates for lists, pivots and the probability tree above are a written proof. Priority remains open.

Even a polynomial circuit might need many equations on every proof of a failed name. The count bounds a particular way of simplifying a proof. It gives no upper bound on the cost of that simplification in an unrestricted circuit. The main [SIZE obligation](../OBLIGATIONS.md) remains open.
