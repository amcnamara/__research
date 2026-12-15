# Choosing a hash that preserves three-way affine choices

December 15, 2026. Family 947. Working proof for `hashing-a-public-choice-without-solving-a-new-regular-decoding-problem`.

## Two different costs of a public prefix

Fix $k$ disjoint groups of three Boolean names and require exactly one true name per group, with five proper clauses per group. There are $`3^k`$ satisfying words. Consider the [public choice experiment](one-witness-from-the-average-over-forced-histories.md#one-activated-input). A history fixes a set of affine restrictions, a binary mask and a polarity bit. The two trials ask which value the masked tag of a surviving word can take. A reader may give either answer on a flexible history and need satisfy no correctness condition on an empty one.

* For the original binary law, **even at exactly $`\lfloor\log_2(3^k)\rfloor`$ restrictions, counting survivors at a supplied history is parsimoniously #P-complete**. The rows can just identify pairs of names from different groups. They form disjoint paths and are linearly independent even modulo the one parity equation per group. For a fixed input size, even the supports of all rows can be fixed in advance if right sides may vary. An always-correct choice procedure on all forced histories in this family suffices to solve SAT by repeated calls.
* A replacement using three-letter coordinates admits a **deterministic polynomial reader at every width** on the same sources and on systems of affine constraints among these choices, including nontrivial signed tables. The reader can also reject empty buckets there. The replacement still gives one public activation per arbitrary proper Boolean input. Inverse-polynomial average correlation conditioned on force still suffices for finding an original witness.

These statements distinguish the cost of **individual** histories. The binary histories constructed below can be very rare. [The implication for ordinary random binary rows](recovering-in-the-requested-one-hot-bucket.md) is recovery at the requested width from a callable weak reader. No hardness for that average or separation between the two weak-reader assumptions is proved here. There is still no general weak reader.

## Why the Boolean restrictions suffice for circuits

Start with a fan-in-two NOR circuit with $v$ inputs and $g\ge1$ gates, all inputs used, and its output last. These conventions cost only polynomial size, using two occurrences of a value for negation. One can retain otherwise unused inputs by conjoining tautologies. Count accepting input strings. This source problem is parsimoniously #P-complete directly from deterministic polynomial verification with a fixed number of input bits.

Write a triple for an exactly-one constraint. A repeated symbol in different triples means a **fresh Boolean name** at each occurrence. Join the occurrences of that symbol by a path of binary hash rows requiring equality. Within every triple the three symbols are distinct. The three triples

```math
 (E,a,b),\qquad (E,a,c),\qquad (E,b,c)
```

force $a=b=c=0,E=1$ by subtraction of integer sums. For a NOR of $x,y$ use three triples with fresh $r,s,t,d$,

```math
 (x,r,t),\qquad (y,s,t),\qquad (r,s,d).
```

The first two give $`r=1-x-t,\ s=1-y-t`$. The last disallows $r=s=1$. Thus $t$ is exactly the NOR and all three other bits are unique. This includes $x=y$. Identify the last output with $E$. For the last gate the inputs precede the output and never use the anchor. Every accepting input now has a unique extension and every surviving word projects to such an input.

If there are $k$ triples with $l$ symbol classes, there are $m=3k-l$ path rows. These are independent. After identification, relax each triple to odd parity. The anchor leaves one free bit $a=b=c$ and fixes $E=1$. Each gate with its two inputs given leaves its output freely selectable, the other three fresh bits then fixed by parity. The last output is already set. Thus the relaxed dimension is $1+v+g-1=v+g=l-k$, since $l=v+4g+3$. This proves full joint row rank and consistency over the binary field. It matters that the integer and parity versions of the same gadget have different solution sets.

**Padding to the requested width.** Put $`B(k)=\lfloor\log_2(3^k)\rfloor`$. When $m\gt B(k)$ add $(E,u,w)$ with two fresh names. When $m\lt B(k)$ add $(E,a,w)$ with one fresh name. The increments in $m$ are respectively one and two. Each triple has a unique actual filling and an independent new parity constraint, by the fresh $w$. As $B$ increments by one or two, the sign of the difference cannot reverse before equality. Since $`1\lt\log_2 3\lt2`$, one reaches equality after linearly many triples. This gives the counting claim with all right sides zero. Membership uses just the original binary word, with all pins, source checks and hash rows evaluable deterministically.

**Fixed supports.** Use one circuit for all formulas of a given encoded length. Some input bits specify the formula, and the remaining bits are an assignment. For example, take fixed variable and clause counts, evaluate the indexed literals by multiplexers and require all clauses. Ensure the last gate reads only intermediate results by adding two negations. Join all program inputs to the class of $E$ before doing the padding. Give each occurrence a displacement from that class, zero on the old anchor class and the complement of its programmed bit on the program occurrences. The right side of each path edge is the XOR of its displacements. Now all supports depend only on the size. There is no repeated class within a triple. Each programmed bit removes one previously free input from the parity count and adds one independent identification. The other rank and padding arguments are unchanged.

For a single visibly live bucket, check a selector $s$ and word $x$ by a circuit accepting just $(0,0)$ and all $(1,x)$ with $x$ satisfying the formula. Read a linear tag coordinate at an occurrence of $s$, using zero polarity. Deciding whether answer one is also allowed is NP-complete even with a known zero answer. This test by itself cannot force a reader to choose one. To use **only forced correctness**, take the circuit accepting assignments of the actual formula, with extra program bits for the required prefix of the assignment. Ask for successive free bits using the linear tag positions. If there is an extension then either a forced correct answer or any answer on a flexible history maintains an extension. Verify the final assignment. Arbitrary answers when empty cannot give a false acceptance. A total polynomial reader therefore implies $P=\mathrm{NP}$ in the deterministic case. For a bounded-error quantum choice at every forced request, amplify at each bit and use a union bound to get $\mathrm{NP}\subseteq\mathrm{BQP}$. This use of pointwise correctness differs from the average experiment.

[Theorem 1 of the syndrome-to-regular reduction](https://link.springer.com/article/10.1007/s10623-025-01567-2) changes the block length to $2w+1$ at input weight $w$. The [recent estimates for regular decoding](https://arxiv.org/pdf/2610.29175#page=4) address the cost of elimination and guesses at particular parameters. Here the block length stays three and the support graph is a union of paths. Searches included fixed-length regular decoding, parsimonious positive one-in-three SAT and parity restrictions on exactly-one clauses. The gate encoding is elementary. Priority for this combination of constraints is open.

## A ternary restriction with binary public pins

Keep the $n\ge3$ Boolean names, the proper clauses, original binary odd-power tag $E(x)$, mask $h$, polarity bit $z$, and bit $b=z+h\cdot E(x)$ from the [numbered construction](one-witness-from-the-average-over-forced-histories.md#one-activated-input). In this section $E$ denotes that tag. Only the restriction circuit and seed length change. Work on consecutive disjoint triples of names, leaving at most two individual bits. A public permutation can put any supplied disjoint grouping in this order before printing.

For each triple choose the first sign pattern for which the five forbidden corners of a signed exactly-one relation are explicitly excluded by source clauses on those names. Default to zero signs if none exists. XOR the sign bits into this triple for encoding only. Number the resulting three bits by the integer with the first name least significant. Find this integer in the fixed list

```math
 (1,2,4,6,5,3,0,7).
```

Encode its zero-based index $j$ as $(j\bmod3,\lfloor j/3\rfloor)$ over $`\mathbb F_3`$. Use each leftover bit as one trit. This gives an injection $Y$ on **every** source word, satisfying or otherwise, with $r=2\lfloor n/3\rfloor+(n\bmod3)$ trits. Each recognized triple on a satisfying word has the form $(a,0)$ for the position $a$ of the unique true literal.

Use the same $`q=2^{\lceil\log_2(n+2)\rceil}`$, two independent uniform width controls $u,v$ from zero to $q-1$, and width $m=u$ if $v\ge4$, zero otherwise. The next part of the uniform binary history supplies $J=(q-1)(r+1)$ trits in order, for $q-1$ affine rows, constant first. Each trit takes an independent $L$-bit integer where $L$ is the least even integer with $`2^L\ge4J`$. If any integer is all ones, make the bucket empty even when that row is inactive. Otherwise reduce each integer modulo three. Use the first $m$ rows, requiring value zero on $Y(x)$. Follow with the uniform binary mask and polarity as before.

Valid seed mass is at least $3/4$ by the union bound. Conditional on validity the trits are independent uniform because $3$ divides $`2^L-1`$. All binary histories, including invalid ones, keep their actual weights. No rejection loop or conditional oracle is used. We grant [Chakraborty, Meel, Mistry and Vardi, version 2, Theorem 1](https://arxiv.org/pdf/1511.07663v2#page=4) for pairwise independence of their modular word hashes. Here that property follows directly. On two distinct images the constant and any coefficient at a differing position give a bijection to two outputs after every other coefficient has been fixed. Word-level hashing alone does not specify coordinates that preserve the signed clauses.

One activation on the [ordinary demand matrices](one-uniform-pair-for-all-clause-activations.md) implements this test. Use the binary history first, the answer bit next, the old names and deterministic gates last. A trit uses two indicator bits for values one and two. Add by convolving the three disjoint indicators, multiply by testing equal or opposite nonzero labels. To reduce a seed integer accumulate successive bits with alternating signs, checking all-ones independently. Thus the seed length and restriction work are $`O(n^2\log n)`$. The triple tables use the same number of gates for every sign choice. All gates have fixed proper clause implementations, padding short clauses with every sign of distinct spare names. With $N$ final names, charge all $8\binom N3$ possible clause slots, both prime offsets and every pin. Only the pin prefix changes across calls. The source is recoverable at the old-name slots, since gate definitions include an output name. An extra signed table on a triple is a source restriction, never a guessed extension.

## How often the answer is forced

For a satisfiable source with $M$ words the occupancy $X$ at fixed width, conditional on valid digits, has mean $`\lambda=M3^{-m}`$, variance at most $\lambda$ and second factorial moment at most $`\lambda^2`$. At width $`\lceil\log_3 M\rceil+1\le q-1`$ we have $1/9\lt\lambda\le1/3$, so the probability of one survivor is at least $`\lambda-\lambda^2\ge2/27`$. This makes the answer forced on every mask. Each width has mass between $1/(2q)$ and $5/q$.

Conversely at any nonempty bucket the conditional forced probability is the reciprocal of the size of the binary affine hull of the surviving tags, at most $1/X$. For $\lambda\ge1$ split at $X=\lambda/2$ and use the variance bound to get at most $6/\lambda$. Below one use $\Pr(X\gt0)\le\lambda$. Summing the two geometric series gives the following bounds for the actual forced probability $p$,

```math
 \frac1{36q}\le p\le \frac{53}{q}.
```

The [recovery calculation on the binary tags](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation) now applies without changing the field, decoder or tag length. Indeed for fixed restrictions the mask is still uniform and independent. The unconditional signed contribution of that seed, averaged over masks and polarity, is the average Walsh coefficient of the corrected answer on its tag hull, or zero for an empty bucket. The loss from hull dimension at least $`t=\max(3,\lceil\log_2(n+1)\rceil^2-1)`$ is at most $`2^{-t}`$. With an inverse-polynomial conditional correlation $\delta$ and the same forced-mean clock, cap replies as there, so at least $p\delta/2$ remains for all sufficiently large inputs. The omitted dimensions cost less than $p\delta/4$ and timeouts cost at most $p\delta/4$. Cauchy–Schwarz gives verified success at least $`p\delta^2/4`$ with a forward and inverse coherent call. The measured list procedure uses fresh capped calls at changed masks. Its threshold for a useful seed can use the new lower bound for $p$. Always check a candidate on the original formula. Unsatisfiable inputs have no verified success even if every answer is arbitrary. Hence a uniform efficient quantum reader meeting the premise on all satisfiable inputs would give $\mathrm{NP}\subseteq\mathrm{BQP}$, and only with the **external** premise $P=\mathrm{BQP}$ would this yield $P=\mathrm{NP}$.

## A reader on a recognized family

Recover the clauses and history directly from the two signed trials and check the printed circuit. Suppose $n=3k$ and each designated triple passed the signed recognition above. Group source clauses by the set of triples touched, at most three at a time. Intersect their allowed letter tables on that set. Test whether each table is empty or affine by intersecting all ternary affine equations true on the table and comparing with its entries. This takes constant work per table since the arity is at most three. If any table is empty, the input is inconsistent. Refuse nonaffine tables for this reader.

For the remaining inputs every choice of letters determines one old word. The equations found in these tables are equivalent to all the clauses on these words. Add the public ternary rows evaluated at the pairs $(a,0)$. Reject invalid digits and inconsistent systems. Otherwise choose a solution by elimination, reconstruct the old word, verify it, and evaluate its binary tag on the actual mask. This succeeds on every forced history. If the history is flexible it returns a valid answer without having to recognize flexibility. One can also use this reader on restrictions among distant blocks, for example a ternary plane on three letters represented by forbidding the other eighteen ordered tuples, one proper clause per tuple. Arbitrary additional tables are outside this guarantee.

The field distinction already appears on a single pair identification. Equality of two Boolean indicators of the first letter admits five ordered pairs among nine. No affine subspace of two ternary coordinates has size five. In the other direction a single ternary linear relation on three letters can accept nine words when the columns permit arbitrary choices in the first two positions. Elimination here uses the new rows on the same underlying source. It does not give elimination for the old rows.

## Replays and limits

[Executable check](../experiments/choosing_a_hash_for_signed_three_way_choices.py), standard library, run from the repository root with `python3 -B experiments/choosing_a_hash_for_signed_three_way_choices.py`.

* Binary path rows and triple parities have full joint rank in 126 trials through 458 groups. Three small direct enumerations agree with the accepting inputs. A 23-group matrix with 36 path rows and ten affine free coordinates gives counts $0,0,0,0,1,2,2,4$ for the eight programs.
* On 18 original names with six groups the binary body has 155,787 names and 617,661 active clauses. At width nine changing only the constant of row two, indexed from zero, complements the required NOR output. Its bucket changes from one word to three, with the first circuit input going from fixed to flexible. Both polarities and the opposite trial on the same word were checked on the actual signed print.
* The new code checks all 186,624 combinations of a one-group source subset and two ternary rows on the fixed eight-point encoding, 750 direct table comparisons and 150 comparisons of arithmetic to gate requirements. The signed readers at one, two and three groups reconstruct the source from both trial arrays. The three-group plane has nine old words and gives buckets of sizes $9,3,0,1$ on the tested restrictions. There are 28,941 names, 1,300 history pins and 111,011 active clauses. The full indexing has 32,317,243,940,080 clause slots. The experiment uses the exact sparse print with the common inactive defaults. It also checks rejection of an invalid unused digit at width zero, a contradictory pair of planes and refusal of a nonaffine relation.
* [Lean 4.19](../lean/HashingThreeWayChoices.lean) checks the NOR and anchor truth tables, the affine freedom of the output, the one-or-two increment and the singleton bound at trust zero with standard axioms. The complexity reductions, synthesis of public positions and extraction transfer remain mathematical arguments.

The baseline input before hashing is easy. These controls show why the extra decision introduced by a chosen hash merits a separate price. They give no solver for an arbitrary input and no average hardness result.
