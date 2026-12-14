# Seven linear filters on a partially answered three-copy SAT test

On three copies with cap three and compatible subtuple marginals, a polynomial-time decoder finds a perfect old word whenever the total number of erased clause tuples is less than $`\min(m,294)`$, where $m$ is the old clause count. More generally if $`E\lt m`$, its returned integer loss $L$ satisfies $`294L^3\le E`$. For unrestricted erasures, write $r=L/m$ and $p=E/m^3$. At $`p<1/1764`$ the decoder guarantees
```math
 p\ge\max\left\{42r^3,\frac{294r^3}{1+294r}\right\}.
```
These improve the constants in the general cube-root estimate. The connected padded controls already show that no greater power of $p$ is available in general. [Partial-list hypotheses and sharp exponents](recovering-an-old-sat-word-from-partial-three-copy-right-tables.md) · [Executable seven-form decoder](../experiments/decoding_erased_three_and_five_label_sat_answers.py)

## What the names at one failed clause reveal

Include the singleton words and the previous erasure decoder's word among the candidates. Fix a clause $C$ in one copy that its singleton word fails. Translate its three bits by that singleton word. Every answered tuple containing $C$ now has exactly three atoms; their $C$ triples are nonzero, sum to zero and are distinct. They are the nonzero points of a plane. For each nonzero binary linear form $f$ on these three bits, retain atoms in $`\ker f`$. Six forms retain one atom; the unique form normal to the plane retains all three.

In each of the other two copies form the one-site parity word for each of the seven filters. The filtered bit is well-defined wherever the data contain it. Indeed the indicator of the filter is one plus a sum of named bits over the binary field, so the filtered one-bit response uses only shared one- and two-site marginals, with the fixed translation included. Unseen bits can take their original singleton values. Score all fourteen words on the old formula, for every failed clause in every possible anchor copy. Take the best of these and the earlier candidates. Hence every candidate considered has fractional loss at least the output loss $r$.

In the two remaining copies write $`B_f,D_f`$ for the row sets failed by their respective filtered words. If $(C,B,D)$ is answered, every filter except its one exceptional normal uses a single satisfying atom on both $B$ and $D$. Thus $`B_f\times D_g`$ contains only erased entries for $`f\ne g`$. A row $B$ admitting any answer in this slice belongs to at most one $`B_f`$, and only if its original singleton word also fails it. The same holds on the $D$ side. These facts concern the actual assignments after filtering.

## Disjoint sets of forced erasures

For this failed anchor let $`q_C`$ be the erased fraction of its $m^2$ completions. Let $b,d$ be the fractions of rows on the two sides that have no answered partner. These account for proportion $b+d-bd$. Outside them the seven sets on each side are disjoint. Each has measure at least $`(r-b)_+`$ or $`(r-d)_+`$ there. Therefore
```math
 q_C\ge b+d-bd+42(r-b)_+(r-d)_+.
```
For any $`s\le\min(r,1/42)`$ the expression is at least $42s^2$. If $b$ or $d$ exceeds $s$, the union of the missing rows already suffices. Otherwise substituting $s$ into the product gives $42s^2+(1-42s)(b+d)+41bd$.

Write $`a_i`$ for the initial singleton loss fraction in copy $i$. Averaging over failed anchors in copy one gives $`p\ge42 a_1\min(r,1/42)^2`$. Since $`a_1\ge r`$, $`p<1/1764`$ implies $`r<1/42`$, and then $`p\ge42r^3`$. For $`r>0`$, choose a failed anchor in copy two with erased fraction at most $`p/a_2`$. Its seven filtered copy-one words have aggregate loss at least $7r$. Outside the wholly erased copy-one rows their failure sets are disjoint subsets of the original copy-one failures. The omitted rows contribute at most $`7p/a_2`$. Consequently $`a_1\ge7r-7p/a_2\ge7r-7p/r`$. Substitution into $`p\ge42a_1r^2`$ gives the displayed second estimate.

If $`E\lt m`$, every pair of fixed clauses has some answered completion. Then $b=d=0$ for every failed anchor. Unless one of the initial words already passes perfectly, the previous copy-two argument gives $`a_1\ge7r`$ with no error term. Each of those failed copy-one anchors forces at least $42L^2$ erased completions, on forty-two disjoint ordered pairs of failure sets. Therefore $`E\ge294L^3`$ without any small-$`r`$ hypothesis. This absolute count uses the full three-copy geometry even when erasures are adversarial.

## A source-only test with missing answers in every two-clause slice

Take a ring of $`q\ge2`$ cells. Repeat $`(a_i,b_i,c_i)`$ four times in cell $i$ and append $`(\neg c_i,a_{i+1},b_{i+1})`$. The input is connected, proper and exactly five-occurrence. Fourfold signed rows identify its disjoint core scopes. Gauge their literals false at the reference word. Each other row has exactly one reversed literal; this identifies the site $`c_i`$ in each scope. Order the two other names publicly and use their three flip patterns $10,01,11$ with $`c_i`$ fixed. Each of the resulting three ordinary words satisfies the formula. The construction uses only the received signed rows and their names. It also directly gives perfect words on this family.

Group the five rows containing each private pair together. Emit the parity set of the three joint restrictions, erasing every group triple $`(i,j,i+j\bmod q)`$. These erasures have fraction $1/q$ and leave exactly five missing entries in every two-clause slice in any pair of positions. In the canonical signs, each one-site word fails every fourfold core row. The earlier decoder chooses a failed pair, fixes an active pattern, and fills unseen sites with zero. Its third-copy singleton completion then misses all four copies of the private clause that its slice never visits. With seven forms at a single failed anchor, every remaining private pair is observed for some third clause and a nonnormal filter recovers a genuine global world. The comparison uses precisely the indicated missing-site rule.

On seven cells the input-only publisher supplied 36,750 replies and erased 6,125. The two decoders lost four and zero original rows respectively. The latter word gave zero loss on 1,920 sampled proper positive-noise verifier rows and on the corresponding concealed 36,480-row and 48,000-row microscopic prints. There were two cyclic mark mismatches among 64 stars and 1,710 mismatches among their 14,400 full opposite-bank comparisons at stress noise $1/8$. This is a scored sampled print; the exact old word also gives a dictator with perfect ordinary completeness at every registered noise level. The checker compared 18,816 normalized literal three-atom configurations and 100,842 compatible signed-corner tests. [All seven filters, uniform erasures and native controls](../experiments/check_seven_linear_filters_after_three_copy_erasures.py)
