# When a pinned primary disappears from the guard

The [original component reader](finding-balanced-branches-in-a-signed-prism-guard.md) passes this independent test. All 18,468 partial pin requests on twenty accepted programs agreed with direct incidence counts. A primary can occur in the original guard yet disappear completely after one decision. On one accepted 1,224-label program, setting each such free variable to zero during enumeration would change the floor probability from $4/5$ to $1/2$. The actual reader restores requested bits and enumerates both choices.

**Seven is the smallest number of primary names allowing refusal of the half-excess rule on a normalized ternary guard.** With seven names, two such refusals have the same service size and give zero and ten accepting words. This boundary concerns the original branching test after a successful parse. It does not apply to stronger decision budgets.

## A count for every restriction

Let $U$ be the current set of primary names still owned by a forest, $P$ a partial pin assignment, and $W$ the set of extensions on $U$ consistent with $P$ and this forest. Give a true bit $i$ weight $`z^{2^{i-1}}`$ and a false one weight 1, with one-based names. Use the sum of products over $W$. A contradiction gives zero. An empty forest on empty $U$ gives one. The following rules compute the polynomial.

* Multiply the contributions of the components, using the names present in each. For every remaining $`i\in U`$ outside these components, multiply by its specified weight if pinned and otherwise by $`1+z^{2^{i-1}}`$.
* For a split on $x$, sum over the allowed values $b$ of $x$. Multiply each child's contribution by the weight of $x=b$. Evaluate that child on the **whole parent support except $`x`$**, including the names missing from all surviving clauses.
* At a chart leaf sum the weights of all satisfying pin-compatible assignments of its support. The small checker does this by truth table.

The product is exact because the components have disjoint supports, and the missing names have no remaining tests there. The sum is disjoint because it records the split bit itself. Induction shows that every coefficient is zero or one, even when the branches give identical residual formulas. At $z=2$ the binary expansion is a bit for each assignment. The checker compares this integer with the complete truth set at every partial pin. Its size can be exponential. The claimed efficient algorithm only needs the Boolean feasibility version at each visited prefix.

At a successful leaf the parent solver supplies one assignment by its q-Horn test with units. In an internal node the child supports are disjoint and exclude the split bit. One may omit vanished bits from the *partial* witness because no child still constrains them. At the root putting back every pin before filling unassigned bits extends the witness. Prefix enumeration tests both continuations of every primary in fixed order, including absent bits, so each full assignment appears once. This uses the [existing first-replacement law](how-often-a-guarded-prism-sample-needs-the-last-assignment.md) unchanged. The weight of a branch for that law is determined by its complete words.

## Two opposite branches and a lost factor of four

Write signed integers for literals and juxtapose clauses by conjunction. Use the six clauses

```math
(1,2,3),\quad(-1,-2,-3),\quad (1,-2,4),\quad
(-1,2,5),\quad(1,4),\quad(-1,6).
```

At $`x_1=0`$ there is one component on $2,3,4$ with three solutions. Variables 5 and 6 are free. At $`x_1=1`$ the component on $2,3,5$ has four solutions and the singleton forces bit 6 to one. Bit 4 is now free. These give 12 and 8 words. In particular pinning bits 1 and 4 both to zero is impossible, while either pin on bit 4 is allowed when bit 1 is one and the other variables are left free.

Add units $-1,-2,3,4$ and a final unit on bit 4. Either sign of that last unit gives 1,224 labels in the original presentation. The negative choice gives no accepting mark. On the positive choice the forced values on the surviving component have one completion and bits 5 and 6 remain free. Omitting the two free factors would retain just one marked word against the single unmarked default. The probability error $3/10$ already exceeds one quarter at the floor. If each law moves by less than $1/40$ under its heat correction, the gap remains strictly above one quarter. The assertion here concerns the incorrect enumeration shortcut. It does not preclude a separate approximation based on one feasibility bit.

For a two-level test use the four clauses $(1,2,3,4)$, $(1,-2,-3,-4)$, $(-1,2,3,5)$, $(-1,-2,-3,-5)$ and two copies each of $(1,4)$ and $(-1,5)$. In the displayed ordering, the first split is on 1. The children split respectively on 4 and 5, both with contradictory zero children. Each surviving side contributes six words. A further test adds a repeated clause, a tautology and an unused pad bit to the original six clauses, doubling the original multiplicity to forty.

## A sharp refusal at seven names

After alias removal suppose each clause has at most three distinct names and tautologies have been dropped. Each nonempty incidence component has excess $E$ equal to the number of ternary clauses with their multiplicities. If $E=0$, half weights give a chart. Otherwise at most six names force some variable to occupy at least $3E/6$ of these clauses. Each of its two restrictions removes all these ternary contributions. Every new component has excess at most half of $E$. The reader may choose a different balanced variable first. Either way its children still have at most six names and the same reasoning continues. This also works whenever each initial component has at most six names.

Use seven points modulo seven and the seven lines $`i+\{0,1,3\}`$. For each include the positive clause and its literalwise negation. The second version flips point zero in both clauses of line zero only. Each pair alone prevents a common q-Horn chart, since its two literal-weight sums total three and each would have to be at most one. Any first variable touches exactly three lines. The four intact lines have eight clauses and stay connected because every two intersect. Thus $`8>14/2`$ prevents every split on both signs.

For completeness, a two-coloring of seven points has at least nine equal-color pairs, with nine attained for a three-four split. Each pair is on exactly one line. Seven nonmonochromatic lines would have only seven equal-color pairs, an impossibility. Consequently any coloring passing the six unaltered lines must make line zero monochromatic. With that line fixed, at most one of the other four points can have its color, since every pair off the line meets it on the third point of their line. These $2(1+4)=10$ choices all work for the altered formula. This proves the two counts before the service check.

## Independent service enumeration

The [checker](../experiments/check_every_pinned_word_in_a_split_prism_guard.py) uses the two actual service splits and the two [front-rail tap conventions](../experiments/check_both_physical_signs_of_the_guarded_prism_replacement.py). On the last labelled triples it writes a Boolean variable for each label and exactly one constraint at each incident slot, using an at-least-one clause and the three pair exclusions. Each proposed support is checked directly at every slot. Blocking its selected labels removes precisely that cover because every cover has the same cardinality. After the last support, the residual CNF is checked by replaying a positive-hint unit proof of contradiction. No gate labels, chart or branch choices enter this count.

For comparison only, the saved split permutations pull every selection back to all occurrences of the original primary rails. The checker verifies agreement, opposite rails and the tapped marker XOR its polarity. The public reader receives only the shuffled numbered triples, tap and polarity. It gets neither permutation nor assignments. Its default plus all marked returns must agree as a multiset with the independently exhausted covers. Every pin request is then compared with the truth set, both for its returned witness and for the multiplicity obtained by branching on the missing pins.

Each row was run at both tap polarities and on a second presentation permuting names, changing their signs and reordering input clauses and literals before compilation. The output labels are shuffled in every case. This retains the slot numbering used by the public parser.

| Test | Labels, original and permuted | Accepting words | Original decision depth |
|---|---:|---:|---:|
| Six clauses | 945, 963 | 20 | 1 |
| Four free choices | 1,224, 1,242 | 4 | 1 |
| Contradiction | 1,224, 1,233 | 0 | 1 |
| Different second decisions | 1,359, 1,359 | 12 | 2 |
| Extra padding | 1,116, 1,287 | 40 | 1 |
| Seven lines | 2,331, 2,331 | 0 | Declined |
| One flipped point | 2,331, 2,331 | 10 | Declined |

In total there were 42,552 labels, 372 covers including 28 defaults, 39,130 checked additions and 592,823 unit hints. The accepted inputs had 304 marked words, 9,956 impossible requests and 28,160 compatible pin-word pairs. A first direct exact-cover search on the 945-label control gave the same result, but on the seven-line control the incidence CNF was much faster. The signed replay uses the latter throughout.

```sh
python3 -B experiments/check_every_pinned_word_in_a_split_prism_guard.py
```

The checker uses the Lean 4.19 installation's CaDiCaL by default, overridable with `CADICAL`. The audit concerns the actual labelled selections before the buffered spin and native clause layers. Equal physical preimage sizes, the thermal correction and the original numbered input parser are the hypotheses from the [parent result](finding-balanced-branches-in-a-signed-prism-guard.md). No whole-exterior sampling or general efficient counting claim follows.
