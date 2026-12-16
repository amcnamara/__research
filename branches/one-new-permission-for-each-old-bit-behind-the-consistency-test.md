# One new permission for each old bit behind the consistency test

The [monotone cover](a-monotone-sat-cover-that-excludes-every-hidden-clique-test.md) removes every negative used in the original graph test and all the finite rank negatives. Here is a replacement **on which the cover accepts the whole cube**, even its bottom. The replacement is linear in the sense that distinct required clauses share at most one variable. More is possible. The entire cube can be given a single feasible linear-degree moment functional, and every negative in it can be made exponentially costly for ordinary polynomial calculus over every field.

## Consequence for whole proofs

Use $`n=8\binom v3`$ bits, with a zero requiring the corresponding signed clause. Map the input to a larger catalogue by keeping **one distinct uncomplemented coordinate per old bit** and fixing every other coordinate. The map $\rho$ is independent of the circuit and preserves satisfiability both ways. With $w$ variables in the target one can take

```math
 w=(1+o(1))\sqrt{6n},\qquad N=8\binom w3=\Theta(n^{3/2}).
```

This first assertion uses a deterministic polynomial-time map. The leading constant is necessary for a coordinate projection to linear lists. Every bit matters, by requiring the other seven signs on the same triple. The image of the all-zero input therefore needs $n$ distinct clauses, using $`3n\le\binom w2`$ pairs. Even signed substitutions with repetition must use at least one coordinate of each bit. For this signed version choose the old word making one designated occurrence of every bit zero.

Given any accepting circuit on the target, substitute only at its sources. Keep the names, wiring, polarities and even occurrences of constants. A proof in the restricted circuit at $x$, with support at unsatisfiable old inputs, is the **same proof with the same names** at $`\rho(x)`$, with the supporters mapped by $\rho$. The converse holds for supporters in the image. Indeed truth on these rows commutes with the substitution by induction, including repeated uses. Every YES and NO used here passes the previous cover by [the linear-list check](a-monotone-sat-cover-that-excludes-every-hidden-clique-test.md). Thus the whole-proof question on only this promise still suffices for SIZE. Conversely, a supported-proof theorem against unrestricted polynomial circuits for SAT at the old length gives one on these target images by restriction. Use existence at arbitrarily large old lengths and absorb the polynomial change in size exponents. The target circuit need only cover the positive rows of the image.

For example, the [adaptive monotone query bound](one-ordered-pair-after-a-parity-sketch-and-adaptive-monotone-questions.md) now holds with the seven supporters **all in this image**. Use its same bounds
```math
2^j\le v/(\ln v)^{3+\delta},\qquad
3(2^{j+1}-1)r\le(7/8-\epsilon)n
```
on the number $j$ of later NOTs and binary rank $r$ pulled back to the original bits, at fixed positive $\delta$ and $\epsilon$. A parity becomes an affine form, a monotone question remains monotone and arbitrary sketch processing remains allowed. The seven-support conclusion uses the specified signed implementation of the XORs and later negations. A separate construction below retains the old **variable** scale for the graph bound.

## Two shared false literals

Take an unsatisfiable linear proper 3-CNF $F$. Order it, stop at the first unsatisfiable prefix, and write its last clause as $`p\lor q\lor r`$. The previous clauses have a model and force all three literals false. Retain those previous clauses and replace the last one by four, with fresh $u$, $z$, $a$, $b$.

```math
(p,q,\neg u),\quad (u,r,\neg a),\quad
(q,r,\neg z),\quad(z,p,\neg b).
```

Each tuple is a disjunction. Each pair occurs at most once because the old clause was deleted. All four fresh variables must be zero, and setting them to zero always works. There is a second, formal substitution

```math
 a=b=1,\qquad u=1-r,\qquad z=1-p
```

with literals interpreted by their truth values. The four products of false-literal indicators become, in order,

```math
 (1-p)(1-q)(1-r),\quad r(1-r),\quad
 (1-p)(1-q)(1-r),\quad p(1-p).
```

This keeps the hard input available under a single substitution. For a fixed explicit choice, use [the 31-variable example](../experiments/checking_the_unsatisfiable_inputs_available_to_the_monotone_choice.py) and its first 138 clauses. The large-degree version uses a different $F$.

Make an even cycle of at least four distinct copies of each old variable. For consecutive copies $i$ and $j$ require $`(\neg i,j,a)`$ and $`(\neg i,j,b)`$ alternately, one per step. Every real solution is constant around each cycle. No pair repeats, even with these same two literals for all cycles. Each moving clause uses copies of three different names and contains no pad. Conversely, extend any old solution by its constant copies and a model of the previous clauses. Thus the only remaining task is the placement of the moving clauses.

[Theorems 14–16 of Porschen, Speckenmeyer and Zhao](https://kups.ub.uni-koeln.de/54898/1/zaik2006-520.pdf#page=9) give the linearization by copy implications and forced literals. Their construction in Theorem 15 uses disjoint forcing formulas for the separate implications. Here the cost concerns one simultaneous placement for **all** sign patterns, and two global pad values can disable every implication at once.

## Packing the whole catalogue

Index names by $`0,\ldots,v-1`$ and signs by bits, one meaning positive. Each old variable has two banks of copies indexed by a bit. For an old clause on increasing indices with sign bits $`x,y,s`$, use banks $`x,y,x\oplus y`$, respectively. Any two bank labels recover $x$ and $y$ once the triple is known. Giving every copy the value of its bank already satisfies the first two literals of **every** moving clause. Under the formal substitution we use this single choice, independent of the old input.

For the position inside a bank it now suffices to pack each unsigned triple with one extra bit $s$, with no repeated pair of positions on the same two names. Here is an explicit construction. Partition by residues modulo $g$, where $g$ tends to infinity slowly enough that $`g!=o(\sqrt v)`$. One can take the larger of three and the largest index with $`(g!)^4\le v`$. Take the least $m$ with $`m^2\ge2v`$ and $`m\equiv1\bmod (g-1)!`$. Set $`h=\lceil v/g\rceil`$ and $`b_0=\lceil h/m\rceil`$. Each bank contains three disjoint ranges.

**Three groups.** Use the first $m$ positions. For indices $i,j,k$ set
```math
 Am+B=2((i+j+k)\bmod v)+s,\qquad 0\le A,B\lt m.
```
The copy in group $c$ uses $`A+cB\bmod m`$. Any two positions recover $A,B$ because their different group labels differ by a unit modulo $m$. With the two old indices this recovers the third index and $s$.

**Two groups.** Let $i,j$ be the repeated group in increasing order, $k$ the outside index. Write $`\lfloor i/g\rfloor=b_i m+a_i`$ and likewise for $j$. Write $`Am+B=2k+s`$ with $`0\le B\lt m`$. On $i,j$ use the first range at positions $`A+a_j,B+a_i`$ modulo $m$. Their pair recovers $k,s$. On $k$ use the second range, recording $s$ and one of the following disjoint tags.

* If $`b_i\ne b_j`$, record $`b_i+b_j\bmod b_0`$.
* Otherwise record the most significant differing bit of $`a_i`$ and $`a_j`$.

Given $k$ and one inside name, the tag reveals the missing high part and which inside name is earlier. In the second case the high parts agree, and the earlier low part has zero in the tagged bit. Knowing $s$ gives $A,B$, so the inside position recovers the missing low part. This is where the outside sign bit is necessary for this rule. Omitting it caused a collision at eight sites in the first test.

**One group.** Use the third range with $`l=1+\lfloor\sqrt{6\max(0,h-2)}\rfloor`$ positions. Choose greedily. Each of the three old pairs occurs in at most $`2(h-2)`$ tokens, each previous use forbidding at most $l$ of the $`l^3`$ candidates. The count leaves a choice.

Pairs in the first range are distinguished by whether the two names have the same group. All other range types are separate. Once the token and bank bits are recovered, the entire signed clause is determined. The number of copies per name is

```math
 2\left(m+2(b_0+\lceil\log_2 m\rceil)+l\right)
   =(1+o(1))\sqrt{8v}.
```

This gives the stated bound, using ordinary polynomial-time searches only.

## All of the negative rows can be hard simultaneously

One may reserve $h_0$ further variables for the forcing formula $F$. For every fixed positive $\eta$ choose $`h_0=\lfloor\eta\sqrt{6n}\rfloor`$. This gives $`w=(1+\eta+o(1))\sqrt{6n}`$ and the following nonuniform guarantees. Taking $`h_0=o(\sqrt n)`$ tending to infinity retains the earlier leading constant with costs in $h_0$.

Use the [sparse signed source before joining its components](linear-degree-zero-loss-on-the-printed-five-row-gap.md#a-sparse-scope-with-enough-loss-after-editing) with $`h_0`$ sites. In that construction the simultaneous expansion, cycle deletion and sign bounds give an unsatisfiable proper 3-CNF with no repeated variable pair. Every set of $`j\le\beta h_0`$ clauses uses more than $`15j/8`$ variables, hence has more than $`3j/4`$ variables occurring exactly once. Here $\beta$ is a fixed positive constant. Pass to the first unsatisfiable prefix. The expansion and linearity are hereditary, and the previous prefix is satisfiable. Choosing the core and prefix is advice. No search efficiency is assumed in this strengthening.

* [Mikša and Nordström, Theorem 5.1](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=34) gives ordinary polynomial-calculus degree greater than $`3\lfloor\beta h_0\rfloor/8`$ on the unsatisfiable prefix, over any field.
* [The signed parity moments](linear-degree-zero-loss-on-the-printed-five-row-gap.md#a-moment-for-every-small-signed-parity-query) give a normalized positive functional on Boolean polynomials through degree $`2\lfloor\beta h_0/32\rfloor`$, satisfying the old clause equations through that degree. Unused sites may be fixed.

In every output instance use the displayed formal substitution on the same four fresh names. Give each copy the bit of its bank. All equality and moving clauses now have an identically true literal. Every old clause except the last is unchanged, and the last is obtained twice. Hence a refutation of degree $d$ restricts to one of degree at most $d$ on the prefix. The Boolean equations become old Boolean equations or zero. Multiplying a line by a complement means subtracting the variable multiple, within the cap. This uses the ordinary formal degree of the lines. If both signs have separate names, eliminate the negative names by $`1-x`$ first. To read the journal convention, [section 2.1](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=5) uses zero for true. Complement the variables before projecting to the Boolean quotient. These affine substitutions concern degree only.

Apply [Theorem 2.3 of the same article](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) on the printed clauses themselves. Their degree is at most three and even counting complementary names there are at most $`2w`$ Boolean names. On every unsatisfiable row the required size is at least $`\exp(\Omega(h_0^2/w))`$, exponential in $w$ for fixed $\eta$. This counts the SAT variables, distinct from the $N$ permission bits fed to a decision circuit.

Composing the old functional with the substitution gives the same positive functional for **all** rows. A square maps to a square. Every bounded-degree multiplier of a clause maps to an allowed multiple of an old axiom or to zero. The field equations that enter from a cubic clause have smaller degree and leave sufficient room. This proves common feasibility for the equality version of Boolean sum-of-squares with violation indicators. The functional is not a genuine supporter. The supporters are the entire unsatisfiable CNFs.

## Keeping the cost of choosing signals at the old scale

The [graph tests](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md) need no full-cube variable expansion. Here take $`h_0=\lfloor w/2\rfloor`$ for the forcing formula. Use the old parameters

```math
 t=\lceil(\ln w)^8\rceil,\quad k=\lfloor t^{1/4}\rfloor,\quad
 q=k-1,\quad B=8\lfloor w/(48tq)\rfloor.
```

Allow $B$ blocks and two more for reserve trials. There is room since each block takes $`t(2q-3)`$ variables, in addition to the one shared core, four fresh names and $t$ shared pad variables. Keep the old chains ensuring at least one colour per vertex. Number vertices modulo $t$. For edge $`\{i,j\}`$ and colour $c$, use **one** clause, required when the edge is present,

```math
 (\neg X_{ic},\neg X_{jc},d_{i+j}).
```

Force the pads $`d_0,\ldots,d_{t-1}`$ by an implication chain in order, ending with $`d_{t-1}\to u`$. Pad this chain alternately with $a$ and $b$, **ending with $b$** since $u$ has already occurred with $a$. Thus all pads are zero in any genuine solution. No pair of variables repeats. In particular, a colour site and a pad determine the other endpoint. The chains for colours use no pair from different vertices. The same formal substitution sets all colour sites and all $d$ pads to one, satisfying every chain and every conflict. Set the private ternary-chain auxiliaries to one as well. This again gives the common degree guarantees.

Each graph bit now appears positively as the corresponding edge permission in $q$ distinct positions. For the two spare blocks start empty. Inserting any clique of order $k$ in one of them gives a disjoint deletion for the [seven-support argument](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#returning-an-actual-proof-to-the-positive-input). The reduction of monotone circuits to graph bits by substitution, and of polynomial or modular conditions by the same substitution, does not increase size, degree or group exponent. Satisfiability on this cube is still exactly simultaneous colourability. All the clique negatives, including simultaneous insertions and all unions with the reserve deletions, pass the cover and have the stated degree costs.

In particular take an arbitrary signed circuit of polynomial size accepting the positives. For the [pruning and monotone test](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit) use **only the negatives in this cube**. On the complete multipartite law, let $H$ on the cube be one finite abelian group equality of exponent at most $h$, followed by a condition with pointwise polynomial certificates of degree $d$ as in the [aggregate bound](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md#the-test-and-the-resulting-bound). Assume $`d+1\le B/16`$. Unless there is an accepting proof supported entirely on those negatives,

```math
 \Pr[X\in H,\ M_H(X)=1]\le
 \exp\left(-\frac{B}{3200h(d+1)q}\right).
```

Indeed the graph proof uses only the $B$ independent blocks, monotone substitution and the ordered clique pairs. If the test hits such a pair, the substitution of supported lower proofs at the positive row uses precisely the new pruning constants. Thus the selector still costs $`\Omega(w/(h(d+1)(\ln w)^{12}))`$ bits of mutual information. Likewise the [arbitrary residue tests](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md) work on the thinned law with the new $B$. Polynomial in $N$ is still polynomial in $w$.

These bounds tolerate additionally conditioning on any number of answers to the earlier cover or to the indicated bounded-degree feasibility tests on the **given** instance. Those answers are fixed across each cube. Even stronger, an implementation may use a signal certified true throughout the cube by a conjunction of local checks, provided the checks each use fewer than $`\binom v3`$ varying bits in the full projection. On any row its true local checks have their entire proofs supported by genuine negative rows. Keep all inspected bits and require all eight signs on an untouched old triple. This preserves each checked cone verbatim. Every higher conjunction of the checks is true on all rows, hence is itself supported. Such a signal can be used as a free pruned one on the cube. A shared fixed witness with individually checked permission implications is an example.

The last argument requires the checks to hold throughout the cube and their individual **circuits** to read few varying bits. Semantic constancy alone does not give a supported proof for an arbitrary implementation. In particular an algorithm allowed to change the input, search for the projection or analyze its hard part by other means is not covered.

## Checks and limits

[The executable check](../experiments/sending_every_sat_permission_to_one_linear_clause.py) uses the same permission ordering as the earlier tests. It stores only compulsory clauses and mapped indices.

* The explicit 35-variable replacement has 141 clauses, with the two pad and two private bits each forced individually. Formal substitution recovers the 138-clause unsatisfiable prefix, with the last clause duplicated and two complementary pairs.
* All 256 inputs on three old variables returned the required answers. The eight-site diagnostic now gives distinct pairs on the two signs that originally collided. Every pair in the full moving and fixed lists was checked for 3, 8, 18, 24 and 45 old names.
* On 45 names all 113,520 permission bits were lifted to different positions, with 3,021 additional fixed clauses and 2,915 target variables. All 216 representative rank cases retained their actual answers, 135 negative and 81 positive. The cover accepts every one by linearity, whereas it rejected the 135 negatives before.
* For three through six colours, each of the seven deletion combinations gave a checked unsatisfiable row on the same signed positions. Before deletion the three colour blocks were jointly satisfiable. The largest test had 16,222,360 permissions. The test checked each live pair of signed prefix and input values of the XOR chain on the seven rows, and all 402,040 conflict-graph orthogonalities at the bottom of that cube.

The [Lean checks](../lean/TwoSwitchesForOneLinearNegative.lean) cover the Boolean forcing, polynomial identities and propagation around one cycle. The packing and asymptotic arguments are handwritten. A clean archive of `16727aba0` passed the Python check with Z3 and Lean 4.19.0 with `--trust=0 -DwarningAsError=true`, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The forcing lemma has no axioms. The others use only `propext` and `Quot.sound`.

The [earlier hardness transfer](transporting-guard-conflicts-to-hard-cnf-fibers.md) already uses a mode bit to expose a difficult signed CNF. Here one common restriction works on an entire monotone projection of SAT, so the ordered pairs, the original signal names and the costs of selecting them all transfer. I also checked [Delcourt and Postle, Theorem 1.16](https://arxiv.org/pdf/2204.08981#page=7) on almost regular matching as a possible packing step. The explicit placement here uses no matching theorem. Independent priority is unassessed. This supplies negative inputs for a restricted choice argument. It leaves open how to choose supported signals for arbitrary signed computation.
