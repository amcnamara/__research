# A public first bit and the price of moving the visible blocks

A wrong first bit can be expensive for polynomial calculus and cheap to rule out from the very same public clauses. On the switched pigeonhole family the [receiver](../experiments/visible_clauses_on_two_fixed_demand_matrices.py) reads the two public right sides and returns the forced bit. A second result applies to **all activations**. It identifies exactly what inspection of parts of a proposed affine witness can enforce.

* For a fixed set of completely visible clause blocks, even very many small additional observations give exactly the corresponding subformula. Our twenty-variable wrong pin needs **30 of its 65** clauses. Every one of the thirty is mandatory.
* If the tests can vary which blocks they see, **three whole blocks per test suffice and two always pass**, including on false trials. The tests must share a single proposed nonvanishing word. Finding such a word for all the three-block tests is already SAT search.

## Public data, clock and comparison

Use the [ordered pair](one-uniform-pair-for-all-clause-activations.md#the-public-positions) with $n$ Boolean variables, $`M=8\binom n3`$ proper signed triples and $`d=14n+M`$ blocks. The receiver has the public matrices, activation bits, an earlier prefix and an unassigned query position. No site values, original assignment, affine representative, graph, gauge, advice or decision oracle are inputs. It can also decode the two trial right sides in the prescribed row order. A successful forced reply must retain an extension when exactly one trial has one. A general solver may give either bit on two live trials or on two dead trials, and needs a time bound in those cases too.

Join the two residues of each old coordinate modulo fifteen. The old word is a function of $`x\in(\mathbb Z/15)^n`$. With $`\ell_i(x)=x_i`$ for a positive name and $`1-x_i`$ for its negative, it has entries

```math
\begin{aligned}
  &x_i-j &&(2\le j\le14),\\[0pt]
  &\sum_{\ell\in C}\ell(x)+10(1-\alpha_C) &&(C\text{ a signed triple}),\\[0pt]
  &x_i-6\text{ if free},\qquad x_i+b-1\text{ if pinned to } b.
\end{aligned}
```

Use one pivot $`x_i-2`$ per variable. Eliminate the other entries against those pivots, writing pin rows first, then clauses, then remaining domain rows. Each field has $`d-n`$ rows, at most four nonzero entries per row and a unit triangular submatrix on the nonpivots. An activation changes only the corresponding ternary constant by $`-1`$. A pin to $b$ adds $`5+b`$ on the two residues of its row. The first and last families enforce Booleanity and the pins when every entry is nonzero. Inactive clauses never vanish there. The surviving active clause values are exactly the satisfied clauses.

The same right sides survive the [repetition lift](one-uniform-pair-for-all-clause-activations.md#a-quotient-that-preserves-the-public-positions). For the [parsimonious affine lift](one-affine-cover-or-four-homogeneous-covers.md) use the coefficient of the data indicator on the local pivots in place of the constant coefficient, with the anchor fixed to one separately. This transports all old rows, with no input-dependent changes to the left sides. The second lift is a different public pair. Both constructions are deterministic and polynomial for fixed growth parameter. If receiving a literal array, charge reading it and, for recognition, rebuilding the public template and checking equality. If generating it, charge this expansion, including writing every requested coefficient. Our sparse control uses the outer equations and preassigned positions. It does not benchmark a production-size array or infer a scrambled numbering.

Grant the earlier [search from decision](one-uniform-pair-for-all-clause-activations.md#numbered-clauses-and-the-computational-obligation). One general forced call suffices for the first forced decision, and $n$ sequential calls and final evaluation suffice for SAT search and decision. On a true formula an arbitrary reply at a flexible position remains safe. On a false formula verification fails. Bounded-error quantum calls with success at least $`2/3`$ on each forced input cost $`O(\log(n/\epsilon))`$ fresh repetitions per position for total failure at most $`\epsilon`$. The uniform clock must include failed trials and all off-promise replies. With classical deterministic polynomial time this general procedure would give $P=NP$. With quantum polynomial time it would give SAT in BQP, implying $P=NP$ under the external premise $P=BQP$. Neither procedure follows from our restricted reader.

### What changed the test

Search terms included SAT self-reduction, CSP bounded width, polynomial calculus on functional pigeonholes, real local assignment relaxations and smallest unsatisfiable subsets. [Atserias and Ochremiak, Theorem 1](https://arxiv.org/pdf/1711.07320#page=3) classifies finite constraint languages by the availability of efficient refutations. It gives no uniform rule to recover a forced pin on this particular activation. We use the exact functional pigeonhole theorem below and grant the [level-nine Boolean reader](one-real-relaxation-on-the-fixed-prime-clauses.md) and [earlier Hall argument](mixed-field-degree-of-the-native-mask.md). Thus the capacity contradiction by itself was already available. The new comparison is with actual overlapping affine projections before printing SAT. The fixed case reduces to the smallest MUS of [Ignatiev, Previti, Liffiton and Marques-Silva, CP 2015, Definition 1](https://alexeyignatiev.github.io/assets/pdf/iplms-cp15-preprint.pdf#page=2), keeping the pins as hard constraints. Their extraction method is not required here. The primary statements and subsequent literature search gave no exact template comparison. Priority is open.

## One direct signed decision

Use the [switched graph clauses](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md#the-wrong-switch) of `0593c8b11`. There are $`h+1`$ pigeons, $h$ holes and three distinct choices per pigeon. A switch $s$ is queried first. Seven clauses leave exactly one assignment on the pad triple, all zero before any changes of polarity. Write $z$ for the first pad. For a pigeon with edge bits $`a,b,c`$ and helper $y$ the clauses include

```math
 (\neg s\vee a\vee y),\quad (\neg y\vee b\vee c),\quad
 (\neg y\vee s\vee z),\quad(\neg y\vee\neg a\vee z).
```

Each edge implies $s$ with pad $z$. Each pair at a pigeon or hole has a binary conflict padded by $z$. The signed names can be reversed and permuted together with the query.

Intersect clauses on each common triple and propagate resulting units. At $`s=0`$ this fixes every edge and helper to zero. Check the resulting word in both systems. At $`s=1`$ the first two clauses resolve to $`a\vee b\vee c`$. Enumerate binary versus ternary resolutions, retaining three distinct signed events in pairwise conflict. These requests are exactly the pigeon rows. Indeed a resolution on $b$ or $c$ leaves the negation of the conflicting edge and at least one positive edge. Those events have no conflict with each other. On $`\neg y`$ the positive partner is exactly $`a\vee y`$. Signed renaming preserves this argument.

The reader checks disjointness, then groups events in different requests by their binary conflicts. Here these groups are the occupied hole cliques, including isolated events. Verify disjoint coverage and every internal conflict. Over the reals the sum of all event indicators is at least the number of requests and at most the number of groups. This gives $`h+1\le h`$. Allowing just a subset of the holes only strengthens the contradiction. This is an integer certificate with no numerical optimization.

At the wrong pin restrict $`y=1-a`$ and fix the pads. The first clause vanishes as a Boolean violation polynomial. The second is the ternary pigeon axiom. The other local axioms vanish or give graph conflicts, with all graph conflicts present. Substitution by literals and constants commutes with multilinear reduction, preserves the degree upper bound on each line and simulates multiplication by a complemented variable by subtraction. Thus [Mikša and Nordström, journal Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegreeJournal.pdf#page=38) on a degree-three $`(r,\delta)`$ boundary expander requires dynamic polynomial calculus degree greater than $`\delta r/6`$ on the wrong source trial. Grant their growing examples with $r$ linear in $h$. This bound concerns the original axioms, with neither the clique sums nor arbitrary additional gates granted. No calculus lower bound on the new field equations is asserted.

One pass through the sparse public rows costs $`O(d)`$ word operations using packed indices and streamed bits. The direct implementation with Python integers may use quadratic bit work to address an activation mask. A conservative first decision bound including both branches is $`O(d^2\log d)`$ bit operations by scanning the residual pairs, with separately charged public array costs. The all-zero side gives a whole assignment within the same bound after undoing signs. Alternatively, on the good prefixes, repeating the test costs at most $n$ such bounds. On other formulas a checked live answer paired with a refutation is safe and the reader may decline in every other case.

### Gate comparison with the unmixed parity fixture

For [the public parity control](../experiments/choosing_a_parity_branch_on_mixed_pigeonhole_guards.py) at `d56cef8de` use one copy and $`k\ge2`$ holes. Move its last parity bit to the query. Materialize a suffix XOR chain in each column, excluding its unused first sum, and a chain for each pigeon. This costs $`(k-1)(2k+1)`$ binary XOR gates with four proper ternary clauses each. Add $`k^2`$ padded exclusions between a leaf and its following suffix, $k$ required parity units, two clauses for the last equality and seven for the pads. The public pair therefore receives $`3k^2+3`$ variables and $`9k^2-3k+5`$ activations. Each input word has a unique gate extension before testing the outputs.

A one at any position forces the suffix just below it to zero if present. The suffix starting there is one, so the preceding leaf is zero and the preceding suffix is one. Iterating gives every pair conflict in that column, in quadratic work per column. Equivalently take the last one and trace upwards. Each required parity one needs at least one incident leaf by its gate equations. Thus the wrong bit needs $`k+1`$ units with capacity $k$. A diagonal permutation and a zero last pigeon work at the true bit. These operations use the unmixed gate order. Acquiring the order after mixing and pricing proof degree after adding parity gates are separate operations.

## What a local projection can demand

Work in the affine pair with the public blocks. Require one proposed vector of pairs, each pair different from $`(0,0)`$. A test retains every coordinate of selected whole blocks and at most $t$ arbitrary positions in **each** other block. It asks if these entries are in the projection of the two full affine spaces with the prescribed right sides. Unretained entries in a test completion may be zero. Different tests can use different completions, yet they all inspect the same proposed vector. These are algebraic conditions, with no assumption that the right sides are secret.

For the production norm construction use $`t=\lfloor\sqrt Q/64\rfloor`$. For the short repetition construction use $`t=\lfloor m/262144\rfloor`$, where $m$ is its block length. The [private support estimate](deterministic-common-zeros-with-polynomial-check-support.md) or the [short-space guarantee](one-uniform-pair-for-all-clause-activations.md#two-choices-of-local-spaces) gives three properties.

1. A complete locally legal block determines its old pair by public linear readout.
2. At a fixed old pair there is a locally legal nonvanishing block exactly when the pair is nonzero. For repetition this uses the common zero of the two spaces. For the parsimonious lift this uses the [sector proof](one-affine-cover-or-four-homogeneous-covers.md#every-active-message-loses-outside-the-reserve) in each block with anchors fixed to one.
3. At **any** prescribed old pair, arbitrary values on at most $t$ positions extend to a local affine block. A failure over one prime would yield a nonzero annihilator of the private rows supported on those positions. The private rows remain independent choices in different blocks. Use the norm rows alone for the production sector case.

These properties require legal local affine completions. A completion containing a hole is useful in the third assertion. In particular this does not lower-bound the cost of reading an already valid witness.

### A fixed set

Fix the fully inspected set $J$ through every test. A nonvanishing candidate passing all tests exists if and only if there is an old affine word nonzero on $J$. Indeed, taking no extra positions gives the forward direction by the second property. Conversely choose good local blocks on $J$ for the given old word. Outside $J$ propose a fixed nonzero pair everywhere. At each test fill the sparse observations using the third property, keeping the entire old word unchanged.

Grant all domain, control and inactive clause blocks for free. Then the extra active blocks required to exclude a proposed word are exactly an unsatisfiable subformula under the fixed pins. In particular the minimum is the smallest such cardinality. This derivation gives no efficient algorithm for finding a smallest core.

At the wrong switch on the complete four-by-three graph, take four pad clauses forcing $`z=0`$, the first two clauses at each pigeon, and all eighteen hole conflicts. They suffice by the same counting contradiction, with no need for intra-pigeon conflicts. Each is necessary even with all other input clauses retained.

* If a first or second pigeon clause is omitted, match the other three pigeons and give this pigeon no edge. Choose its helper zero for the first omission, one for the second.
* If a hole conflict is omitted, give its two pigeons that hole and the other two separate remaining holes. Set every matched helper to $`1-a`$, also in the preceding case.
* Omitting a pad clause that rules out a value with $`z=1`$ permits that value. Set the first edge of each pigeon to one, the rest and the helpers to zero.

This proves the unique thirty-clause minimum. In the expanding family every core contains **more than** $r$ of the second pigeon clauses. Otherwise match the at most $r$ pigeons whose second clauses were retained. Every nonempty subset has a unique-neighbor hole by expansion, so recursively matching after removing its owner permits that edge on return. Give all other pigeons no edges and use $`y=1-a`$ everywhere. Only omitted second clauses can fail. Thus the fixed-set price grows despite the polynomial public decision.

### Moving the whole blocks

Let every test choose up to $k$ whole blocks, with $`k\ge1`$. A passing candidate exists exactly when there is a single nonzero-at-each-position old table $w$ whose restriction to each such set extends to an old affine word. For necessity extract the old entries from the proposed local blocks using singleton tests. Their readout is unique in every larger test. Conversely choose a local nonvanishing representative separately for each old entry. For each test choose its promised old extension and fill the sparse positions outside the selected set as before. No agreement of those extensions away from the selected blocks is needed.

Two blocks always pass. Choose any Boolean point respecting the pins for variable and control entries. After subtracting the public constants, the relevant linear forms are signed unit directions and sums of three signed unit directions. Two distinct forms are independent at both primes unless they are on the same variable or are antipodal on the same triple. In fact proportionality requires equal supports and common sign ratio. The two signs remain distinct at both odd primes. For each antipodal pair of clauses separately choose a residue $u$ modulo fifteen for its first linear part and $`-u`$ for the other. At most two residues are prohibited by nonvanishing. The resulting table realizes each pair, by linear independence or by construction. It can use inconsistent choices across different pairs.

Three blocks enforce satisfiability. The pair constraints on each variable class give a well-defined Boolean $x$ respecting all pins. Define the error for signed clause $C$ as the proposed entry minus the old entry evaluated at $x$, modulo fifteen. For two signs on the same triple differing at one variable, retain both clause blocks and that variable's pivot block. Subtracting the two affine equalities shows that the errors coincide. The cube of all eight signs is connected, including inactive signs. Opposite signs have opposite errors by the two-block test. Hence twice the common error is zero, forcing zero modulo fifteen. Every active clause now holds at $x$. Conversely an actual witness passes all tests, and the pivot readout of **any** passing table gives a witness. With the parsimonious affine lift the proposed vector itself is then the canonical lift by local uniqueness.

Only the variable pairs, opposite pairs and one-flip triples used here are needed. Testing these particular projections by linear algebra costs polynomial time on a proposed vector. Existence of a vector passing those tests is NP-complete by the given transformation, using a dummy query variable if required. The extra sparse projections do not change existence. This is the difference between a candidate and an efficiently available decision. No bound on arbitrary computations with the two public right sides follows.

## Evidence and limits

[Lean](../lean/VisibleActivationCore.lean) checks the two projection equivalences with the three local hypotheses explicit. It also checks the sign-cube error argument modulo fifteen. The arithmetic support bounds, capacity proof, physical indexing and primary lower bound remain mathematical inputs.

The [replay](../experiments/check_visible_clauses_on_two_fixed_demand_matrices.py) imports the two signed source fixtures. The twenty-variable run checked 9,380 sparse rows on 9,400 positions per prime, ten signed numberings, twenty successive prefixes and an actual violating assignment with exactly one zero block for each core deletion. On the three-variable pair it compared all 512 trial inputs with the received matrices. There were 32 dead trials and 128, 192, 128 and 32 with one through four completions. All 1,254,400 separate field pair memberships and 30,720 common sign-error cases passed. The unmixed parity tests compared 128 and 8,192 original assignments, finding two and six live assignments on zero and none on one. Both 32,600-position pilot layouts admit all singleton corrections over both fields, including their private reserve positions. The pilot has no production distance claim. No giant matrix was instantiated.

```sh
python3 -B experiments/check_visible_clauses_on_two_fixed_demand_matrices.py
lean --trust=0 -DwarningAsError=true lean/VisibleActivationCore.lean
```

The reusable tool is the quantified comparison of local tests, plus a public receiver that handles the hard pin. The class argument still needs a general forced reply within a polynomial clock. A next test is whether consistent distributions on the same small sets can force the bit without a supplied vector.
