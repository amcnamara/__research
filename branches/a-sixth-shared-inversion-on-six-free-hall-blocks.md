# A sixth shared inversion on six free Hall blocks

**The minimum worst-chain count is 33 runs. Naming an answer needs exactly six shared NOT gates.** This holds on the ordered six-block host even with completely arbitrary replies on negative inputs. The upper construction returns zero on every negative.

## The reduction to sixty corners with some names unspecified

There are two cliques on eighteen vertices each. In their cross matrix the six diagonal three-by-three blocks are independent positive input bits, all positions below these blocks are on, and all positions above are off. On each positive input the selector must give the incidence word of a nineteen-clique.

As in [the ordered extraction](hall-witness-switches-on-ordered-triangular-block-hosts.md), extract the unique decisive block and a local four-set by a fixed order, even when more names come from that block. Any change of this answer implies a change of the actual word. Order inputs by inclusion of permissions. Write $L$ for the maximum number of runs of identical extracted answers on a descending positive chain from a given input, including its initial run. It weakly decreases on restriction, strictly on any change. The selector can depend on every input bit, can change while a previous answer remains valid, and can return to any previous block.

Assume for contradiction that $`L\le32`$ at the top. We use the following [earlier two replies](one-missing-prefix-on-six-aligned-hall-pairs.md#two-later-answers-from-the-original-full-blocks) and the [independent prefix check](which-prefix-families-avoid-the-sixth-hall-loss.md).

* Order the blocks by the six selected losses. In each block two alternative punctures $`P_1,P_2`$ delete aligned cells, with masks 510 and 509 after relabeling. Their common restriction $D=508$ and both punctures have price four. The full mask $F=511$ has price five.
* Omit the five-position prefixes starting with 1111. The remaining thirty prefixes $x$ have inputs $A(x)$ with the first five punctures and the last block still full. Each costs at most 27. There is an answer $H$ on the last block such that for every pair of the five positions, one setting of the pair gives $H$ on all its remaining extensions. Both punctures of the last block lose $H$.
* An input with the first five positions all at $D$ and the last still full costs at least $`5\cdot4+5+1=26`$ by the [full-block bound](a-restricted-descent-before-six-free-hall-blocks.md#which-settings-must-survive-a-deletion).

Call $x$ **paid** if $`L(A(x))\le26`$ or its name is $H$. Each paid prefix has both terminal costs at most 26. For every pair of the first five positions some setting has exclusively paid extensions among the thirty. We impose no other condition on which prefixes are paid. In particular there is no assumption that the set of unpaid prefixes is inclusion-maximal.

## A common name at the earlier intersection

Let $a$ be the all-double input with the last block full and let $W$ be its extracted name. Label each of the sixty terminal inputs $v$ by its actual name if the prefix is paid and **by $W$ otherwise**. This substitution is just a label on a vertex of the proof. We never ask it to be legal on an unpaid terminal.

Consider any test input $t$ of level at least 26 below all terminal extensions in some set $C$ among these sixty. Then

1. all substituted labels in $C$ agree,
2. if there is a paid member, this label must be the actual name at $t$.

Indeed every paid extension has level 26 and reads the name at $t$. For an unpaid prefix $x$ in $C$ and a paid prefix $y$ there, form the intersection $r$ of $A(x)$ and $A(y)$. We have $`t\le r`$ and $`a\le r`$. If $A(y)$ has level at most 26 then so does $r$. Otherwise it reports $H$, whereas $A(x)$ does not, so $r$ cannot have level 27 either. Hence $a,r,t$ all have level 26 and their names are identical by the two comparisons with $r$. This forces $W$ on the whole set. If there is no paid extension all labels agree by definition.

The [Lean proof](../lean/VirtualHallAnswer.lean) checks the assertion at any threshold $k$, here 26. The two comparisons through $r$ avoid assuming that $a$ and $t$ are comparable. No physical choice, order, or symmetry is imposed at an unpaid terminal.

## Finite contradiction

Use the [binary projection bound](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates) on three positions with arbitrary fixed companions. At least two of their eight assignments have level at least 26 whenever the other three positions are fixed at price four. Otherwise the seven low assignments contradict that bound. This applies even if some assignments have no terminal extensions in the retained sixty.

Compress a label to its block and one of three classes as in [the sixty-corner checker](one-missing-prefix-on-six-aligned-hall-pairs.md#a-certificate-on-sixty-corners). The tests in order are the pairs of symbol and mask $(1,506),(1,502),(2,381)$. Each mask is a price-four restriction of the stated symbol. Each of the twelve four-sets available at either puncture fails one or more tests. Use the first failure as its class. If $W$ occurs at neither puncture, assign it any class in its own block. It then never occurs on a paid extension. Whenever a test has a paid extension of level 26 and itself costs at least 26, their actual names agree. In particular the name is available at that puncture and cannot have failed that test.

The [finite verifier](../experiments/check_a_virtual_answer_before_the_last_hall_puncture.py) constructs a Boolean formula with the following necessary conditions.

* Each of the sixty vertices gets at least one of eighteen labels. For any real selector exactly one is used. Independent bits on the thirty prefixes record payment. Ten sets of four possible pair settings enforce the pair condition.
* For each triple take the eight assignments with all other blocks at $D$. At least two assignments have equality of all label bits across their retained extensions.
* For each triple, outside position $i$ and test class $j$, fix that position to the test mask and the other two to $D$. At least two assignments have the same equality across extensions using the test symbol at $i$. **Only when there is a paid extension** must this common label avoid $(i,j)$. If there is none, the entire loss exclusion is waived.

A true selector satisfies these clauses by designating the assignments of level at least 26. An empty extension set needs no equality or exclusion. The equality flag for a profile can be reused across tests because it asserts only equality, with separate flags for the high assignments of each test.

There are 2,990 variables and 69,966 clauses. The DIMACS SHA-256 is `4cedf4e8dce168d473b71152a046c8208cd4917401473ab08cc7ab352634eca6`. CaDiCaL with plain search and text LRAT produced 704,679 additions. A separate reverse unit propagation checker used 23,427,666 positive hints, starting from the reconstructed clauses and ending in the empty clause. This contradicts the cap of 32.

Run `python3 -Bu experiments/check_a_virtual_answer_before_the_last_hall_puncture.py` with assertions enabled. Set `CADICAL` to choose the executable. The option `--emit-only` skips the refutation. An alternative numbering that allocates the thirty prefix variables during the pair checks gave 503,361 checked additions and 15,450,794 hints on the same conditions. The signed checker uses the first numbering.

## Why the earlier intersection matters

Without the substituted equality there is an explicit 48-corner control. The omitted five-bit indices are $0,1,2,4,5,6,10,18$ in lexicographic order with 1 before 2. This omits both extensions of the original four-position exception. Every pair has a paid setting. In the following answer string the digits 0 and 1 mean the first block's actual four-sets 46 and 54 respectively. A dash marks an omitted terminal.

```
------01------011101--01110100010000--00000000000000000000000000
```

Take the partial restrictions obtained by using doubles and either single puncture, allowing any further price-four restriction in the first block. Keep the settings with a paid extension. When every such extension has one common name and it survives, give the setting that name at level 26. Otherwise choose 54 at level 25. All 224 mixed ternary profiles can indeed keep 54. The checker lifts the names to nineteen-sets on 1,968 inputs and verifies 45,045 comparisons including 6,951 changes. On the paid vertices the table also passes the twenty basic triple comparisons and all 600 one-position price-four tests before adding the substituted equality. Empty sets of paid extensions impose no condition in that comparison.

For example, using 0 to denote $D$, profiles 000021 and 100022 at level 26 read 46 and 54. Both lie below the *same* earlier intersection at prefixes 11122 and 11212, respectively paid and unpaid. Taking the unpaid designation in its actual earlier sense, that intersection has level 26, so these two different answers are impossible. This explains the defect of this particular control. The refutation covers every possible table.

## Circuit consequence and scope

Along a descending chain, the signatures of $q$ topologically ordered shared NOT gates split the chain into at most $2^q$ intervals. Each new inverter sees a monotone input on each earlier interval and splits it at most once. Each output coordinate is monotone within the final intervals. The required Hamming weight is nineteen on positives, so each interval has a constant positive answer. The lower bound of 33 runs excludes five shared NOT gates regardless of the number of AND and OR gates.

The [existing construction](a-restricted-descent-before-six-free-hall-blocks.md#real-gates-and-original-clauses) combines three [eleven-run tables](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md) in order, giving at most 33 runs and six shared NOT gates. It uses 172,811 entries, or 175,871 with both output polarities, and returns zero on negatives. On the recorded last change both completed words separately pass all 18,197,336 original clauses. The old word loses exactly clause 18,194,896 on the new input.

Lean 4.19.0 at trust zero checks `paidCorner`, `mixed`, `inherited` and `face` with propext, Classical.choice and Quot.sound among them. The profile geometry, previous lower bounds and the Python RUP verification are separate. The gate lower bound concerns the named clique on this prescribed host. It gives no lower bound for unrestricted decision algorithms, and the physical completions are a separate verification of the witness interpretation.
