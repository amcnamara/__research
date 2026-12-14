# One missing record in the two-charge shift

[The third edge probe](two-charge-moments-after-a-third-cubic-probe.md) correctly removes the active cross pairs on both 1,887-label inputs. There is another certificate on those same signs. **Test individual shift records first.** Every relevant shift clause has a record the individual test permanently excludes. Two positive vertex tags then suffice for the cross-pair exclusion. Three-label trials are still used to justify the other real relations.

I grant the [ordered tensor realization and the trial procedure](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) and the unconditioned Gram witness in the parent proof. The following independent check starts with the two 237-row signed formulas. It keeps both switches free throughout the cross-pair tests.

## A binary test on clause weights

Use the binary field. Write $`P_i=(T_{iij})_j`$ for a label's pair row and $`\delta`$ for the vector of diagonal masses. By consistent block sums and conflict zeros, the rows of any block sum to $`\delta`$, which is nonzero because its entries sum to one on that block. In a clause block the rows reading variable $x$ as true sum to $`P_x`$ for its true label. Insert that label in one slot and sum over the clause block to see this. A row reading true contributes its entire pair row by the analogous sum over the two labels of $x$. Reading false gives a conflict. Hence clause diagonal masses have the same variable singles and pairs on every occurrence.

For a tested positive record, all disagreeing records have zero pair rows by the slice equation. The same holds for a direct bit setting, using the opposite member of the variable block for a zero setting. A positive record whose assignments leave no extension in a block is impossible. Two different blocks reducing to opposite units also suffice, since their row sums would give both $0$ and $`\delta`$ for the same variable. Individual trials use exactly this reasoning. An impossible positive record has its zero setting permanently imposed by the reader, including the slice equation. The seven initial constant clauses and the marker clause first give the permanent values $`x_3=x_4=x_5=0`$ and $`x_1=1`$ at the wrong pin.

The [independent checker](../experiments/check_the_shift_record_after_both_cubic_tags.py) rebuilds each satisfying record in the original lexicographic order and compares all positions with the printer. From the clauses it recovers both lists of one-hot symbols, checks every forbidden signed charge tuple and reads both switches. It does not import the parent binary test. In each ternary clause it enumerates the sums of the vectors

```math
 (1,x,y,z,xy,xz,yz)
```

over subsets of the surviving assignments. Restrict to first coordinate one. This is an affine set, so retaining every constant binary linear form on the six other columns describes it exactly. Eliminate the shared variable singles and pairs across all clauses by XOR. If no surviving record in a clause reads $x=1$, also set every observed pair involving $x$ to zero by the pair-row identity. Just zeroing its single loses this information.

As in the parent proof take $`D^2_{ab},D^3_{cd}`$ from the first forbidden clauses at vertices two and three with the given two exterior symbols. The third probe, when used, reads the existing true indicator of $`x_{01}=b+d`$ modulo $q$. At the wrong marker the number of cross pairs **retained** by each relaxation is identical on the two numbered orientations.

| Conditions in addition to both tags | $q=2$ of 16 | $q=3$ of 81 |
|---|---:|---:|
| Parent's projected row test before the third probe | 8 | 27 |
| Local elimination, no zero-row propagation, third probe one | 4 | 18 |
| Local elimination with zero rows, no third probe | 5 | 19 |
| Same, third probe zero | 0 | 0 |
| Same, third probe one | 1 | 1 |
| Include opposite-unit singleton exclusions, no third probe | 1 | 1 |

The local eliminations all discard records incompatible with fixed bits or leaving a clause with no extension under those bits. Only the last row uses opposite units in advance. The two implementations project to different systems and can disagree on intermediate counts. All tags separately pass the new necessary equations. Distinct tags within a vertex fail together. In each one-survivor row the inconclusive pair is the zero pair, at indices 542 and 570 or 1130 and 1256, starting at zero. The genuine marker has a direct literal word with all symbols zero, both switches off and all free padding zero. It agrees with all four records. A surviving test alone supplies no tensor.

## Why the earlier exclusion works

For a ternary clause, seven odd masses can imitate the forbidden literal pattern $000$ through degree two. They must all be one. Indeed vanishing pairs make the three weight-two masses equal to the weight-three mass. Vanishing singles then do the same to the three weight-one masses. The total sets the common bit to one. Even one permanently missing record breaks this imitation. The replay checks all eight signs and all 56 choices of the missing satisfying record.

Write $`X_r=[x_{01}=r]`$, $`Y_r=[y=r]`$ and $`s=s_q`$. For each clause

```math
 \neg s\lor\neg X_r\lor Y_{r-1}
```

try its satisfying records with $s=0$ and $`X_r`$ equal to the bit $`[r\ne0]`$. The gate $`(s,X_0,3)`$ requires $`X_0=1`$. At $r=0$ this gate has no extension. At $`r\ne0`$ the padded exclusion $`(-X_0,-X_r,3)`$ requires $`X_0=0`$. These are opposite units. In both cases the singleton is impossible for either value of the last literal. One such zero-based record per shift, in order, is 459 and 475 for modulus two, and 837, 853 and 867 for modulus three.

Now condition on the two tags. The surviving rows read only the prescribed four exterior values. A forbidden tuple containing two of those values rules out the third one by summing the rows of that clause. The indicator rows of each symbol sum to $`\delta`$, since the at-least-one clause loses all multiple-true records by the padded exclusions. Thus the two prescriptions for edge 23 must agree, giving

```math
 a+b=-c-d,\qquad r=b+d=-a-c.
```

At vertices one and zero this forces the pair rows of $`X_r`$ and $`Y_r`$ to equal $`\delta`$, all other values to have zero rows. A nonzero exterior value makes its zero indicator have zero row by a padded exclusion. The corresponding gate with the switch therefore gives switch diagonal one. Here the false padding is physically fixed so this is a two-bit calculation.

The literal singles in the displayed shift clause all vanish. So do their pairs, since the row of $`\neg X_r`$ and the row of $`Y_{r-1}`$ are both zero. The missing record proves impossibility. This uses a tested singleton plus a tested pair on the common permanently restricted space. It avoids the invalid replacement of a ternary literal just because its row looks deterministic.

## A check on the real tolerance

Use the shifted Gram vectors for $`G+\gamma I`$, including the constant vector. Grant the real affine identities from the parent's local tables. In particular a unique record for two true bits has diagonal equal to their pair moment, by the three-label test. An implication between labels gives the diagonal of the antecedent as the cross moment. The replay checks the actual unique records, the implications to false port labels and the final shift tag.

Keep the two zero-tag diagonals $d,e$ **summed**. Let $`h_2,h_3`$ be the sums over all tags at the respective vertices and $z$ the sole possible cross moment. Put $`A=(4+2q)\gamma`$ and $`B=(4+2q^2)\gamma`$. The squared norms of twice the constant minus both incident symbol sums at a vertex, and twice the constant minus both tag sums, respectively give

```math
 2h_v\ge 2-A,\qquad
 2z\ge 3(h_2+h_3)-4-B.
```

The difference of the two zero tags gives $`d+e\ge2z-2\gamma`$. For the zero-symbol indicators on the two exterior edges at either vertex zero or one, their diagonals $x,y$ obey $`x+y\ge d+e-4\gamma`$ by the two tag implications. Let $f$ be their pair moment. Twice the constant minus the two indicators gives $`2f\ge 3(x+y)-4-6\gamma`$. For each nonzero value of the remaining symbol a record with diagonal $f$ implies that value's false label. Its true diagonal $b$ therefore satisfies

```math
 2b\le 2(1-f+2\gamma)\le28\gamma+9A+3B .
```

This bounds each nonzero diagonal by $`L_q\gamma`$, with $`L_2=68,L_3=92`$. So $`p_{X_0}\ge1-(q-1)L_q\gamma`$. The tag with $`s=X_0=1`$ implies $`Y_{q-1}`$, giving $`G_{sX_0}\le (L_q+2)\gamma`$. The squared norm of the sum of the switch and $`X_0`$ minus the constant gives

```math
 p_s \le 1+3\gamma +2G_{sX_0}-p_{X_0}
 \le ((q+1)L_q+7)\gamma .
```

The two switch diagonals sum to one. This requires $`1\le(211+375)\gamma=586\gamma`$, impossible at $1/7129088$. This independently verifies the separation and strengthens the earlier bound $`1446\gamma`$.

## Verification boundary

```sh
python3 -B experiments/check_the_shift_record_after_both_cubic_tags.py
python3 -B experiments/check_external_record_pairs_on_a_prescribed_charge_syndrome.py
cd lean
lean --trust=0 -DwarningAsError=true MissingRecordOnACubicShift.lean
```

Both Python scripts passed from the signed 5b601c77 experiments archive. [Lean 4.19](../lean/MissingRecordOnACubicShift.lean) checks `MissingCubicShift.allSeven` without axioms. The integer implications `port` and `switches` use `propext` and `Quot.sound`. They check the denominator-cleared inequalities. The passage from the moment vectors to those inequalities is mathematical. No full field array was materialized. The result uses the prescribed layout and existing numerical reader, with no claim for arbitrary syndromes.
