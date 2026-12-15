# Moving the missing answer on one cycle of the same public names

December 15, 2026 · Family 947 · `MISS`, protected investigation `r1853`. This is the direct-access test with the names held fixed.

## Statement and cost

Use the [public binary choice problem](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive). An old question has $m$ independent pair equations, all with right side zero, on $`2m`$ distinct old names. A marked bit outside those names determines the signed trial. Changing the right side to **any nonzero vector** gives a forced bit and a polynomial listing of all witnesses, by [the chart with one missing answer](one-missing-forced-answer-among-solved-public-hashes.md). The list contains one or two old words. Even the full list of forced bits at these other positions is independent of the program.

**Transfer.** There is such a family where both the old and the new questions for **every program at one size** are perfect matchings of the very same $`2m`$ names. All use the same signed source, gate layout, width, marker and polarity. The new question for a given program just rotates the partners on a single cycle of $`d+1`$ rows and flips one right side on a different row.

* No raw word can satisfy both affine systems, even without the source clauses. The new projection consists of $`2^d`$ nonzero old labels. Every regular representative of these labels fails the new question.
* For a verifier with $d$ witness bits the old and new solutions each correspond bijectively to its witnesses. They preserve **both signed counts**. Each new surviving label has its extra old representative. Deciding the forced bit on these changed questions in deterministic polynomial time is equivalent to $`P=NP`$ for the SAT verifier. All nonzero old listings remain available at their actual polynomial cost per access.
* At fixed polarity this costs exactly $`2d+3`$ different history pins in each trial. This is the minimum for matchings of those same names which algebraically exclude the old zero fiber and lose $d$ old directions. The pin count compares the original prescribed rows. No restriction on a reader's internal representation is made.

The [projection algorithm](moving-one-verified-choice-across-individually-easy-hashes.md#projection-and-a-choice-algorithm) already handles logarithmically many lost directions. For growing loss this test separates the expense of combining the listings from the expense of producing each one. In particular, it does not suffice to say that all the old labels remaining after projection are live, have at most two words and are individually solved.

## Source and program switches

For ease of indexing, start with a $p$-bit program $a$ and a verifier $`V(a,w)`$ on $`d\ge1`$ data bits. In the old chart use $`\ell=1+2p`$ program coordinates, the first ignored, and $`d+1`$ witness coordinates. The stored word $u$ is an arbitrary program of that length. The requested vector repeats each program bit twice, preceded by zero. The stored witness is $`v=(w,e)`$. Test the original verifier on the first member of each stored pair and on $w$, and require $`e=\bigoplus_j w_j`$. There is no restriction on the remaining stored program bits in this test. The genuine selections will fix all of them. Use the original count-width construction with these lengths. Its candidate label matrix on the requested vector $b$ is
```math
(u+b,\,1-V'(u,v))^{\mathsf T}(1,v),
```
where $`V'`$ is the test including parity. The outside ranks are the ordinary labels and any spares. No new freedom is added to the source.

Fix a name $D$ and a partner name $Z$ per coordinate. The source computes $D$ as the unprogrammed label bit XOR $Z$. Let $P$ at a matrix column be the corresponding bit of $`(1,v)`$ on a candidate, and zero otherwise. In each genuine program-row pair put the two partners at the same column equal in value to zero and $P$, respectively. The two actual **names** are distinct. Leave them in place at program bit zero. Swap them at program bit one. This adds $P$ to both labels, exactly the action of switching both stored slots. Coloring the two sides by the $D$ and $Z$ names gives the same bipartition for every program. The reader can read a program bit from just the partner of the first column on its first row.

At the ignored row the first column keeps its original partner. The other $`d+1`$ partners, specified below, also stay in place for the old question. Unused mask values can be zero. Thus the old computation on any word gives precisely the original chart label $Y$ and the signed response remains unchanged. None of these computed bits depends on the requested program. They can be implemented by the deterministic gates of the earlier construction, including copies for any required fresh literal names.

## The cycle

Write $`q_j`$ for the old label bits of the ignored row after its first column, $`0\le j\le d`$. The ignored coordinate of the requested program is zero, so these bits are available to the source before the query.

On a candidate set the masks on this segment to
```math
Z_0=0,\qquad Z_{j+1}=Z_j+v_j\quad(0\le j\lt d).
```
On any other rank set all masks to zero unless every $`q_j`$ is zero. In that exceptional case set only $`Z_1`$ to one.

In the new question **require the first column of the ignored row to be one**. Elsewhere keep the original right sides zero. Rotate just the partners of the displayed segment, so its equations are
```math
q_j+Z_j+Z_{(j+1)\bmod(d+1)}=0 .
```
On a noncandidate, a nonzero segment has an uncovered one. The all-zero segment fails the first equality because of the jump at position one. On a candidate the unchanged rows and the one changed first-column value require $`V'=1`$ and require $u$ to be the requested vector with the ignored bit flipped. In particular $`q=v`$. The equations up to the last hold by prefix summation. The last holds precisely by the parity check. Conversely every original accepting $w$ has this unique representation. The old zero solutions use the other value of the ignored bit, with the same verified data and marker. This proves the signed bijection and disjointness.

The only combination in common between the two spans **on the affected rows** is the sum of all of them. Indeed comparing the $D$ coordinates forces identical coefficient lists, and comparing the $Z$ coordinates forces invariance under the cycle. Thus $d$ directions are lost. The old projected labels have only the ignored row nonzero. It has first entry one and an arbitrary even segment. These conditions are necessary and suffice by dimension. The projection contains both marker classes equally often. This proves the assertions about individual old fibers. The old ordinary representatives still give no survivor. A test of the changed system on a particular label must use the candidate if it exists.

For minimality, let $k$ pairs of the old matching be absent from a new matching. The common $`m-k`$ rows and the sum of the other $k$ rows are shared and independent when $`k\gt0`$. This is because both matchings cover the very same remaining names. Losing $d$ directions requires $`k\ge d+1`$. For each missing pair at least two coefficient bits change in the printed location. A homogeneous new system would share the zero raw word. This gives $`2(d+1)+1`$, achieved above. The loss of $d$ directions itself is necessary for transferring $`2^d`$ distinct witnesses to nonzero old labels while excluding all regular representatives and allowing at most one extra per label. This applies for example to an always-accepting verifier, without claiming a corresponding lower bound just to preserve a bit.

## What the reader learns

The proper source sees a fixed uniform verifier and encodes all program and witness ranks. It need not be reprinted between the missing question and the moved one. Even the active column **set** fails to distinguish the programs. The partner **relation** does distinguish them. Decode each program bit as above, retrieve the formula and prefix, then evaluate a pinned SAT query. Conversely, given a total deterministic polynomial reader for the moved questions, ask for successive bits of a satisfying word with the verified prefix relation. A satisfiable formula keeps a live prefix. If none exists the final explicit check rejects. Printing a polynomial number of proper sources, pairs and gates, running the reader with its full clock at every step and checking the result still costs polynomial time.

The general hidden comparison also remains sharp on this matching. Take $`V(a,w)=[w=s]`$ for an unknown data word $s$, with parity checked as above. A nonzero old **rank** lookup exposes at most one equality probe. Half the addresses are necessary on the empty transcript, and the projection rule attains that bound. This accounts for all possible ranks, even the parity-invalid ones. The [visible comparison gate](moving-one-verified-choice-across-individually-easy-hashes.md#where-the-exact-probe-transfer-breaks) again discloses the first bit. Thus the matching transfer gives no lower bound on public computations. Even correct algorithms that consult no old-rank lists are permitted. `MISS` remains open and `EXACT` unchanged.

## A literal nearest change

The [checker](../experiments/permuting_the_same_raw_pairs_at_the_missing_public_label.py) instantiates a short source with just the ignored program bit. This finite control uses the 127 regular ranks and eight candidates directly, with no cross or spare ranks. Its two instances have a public parameter $`s\in\{0,1\}`$. The stored witness is $`(w,e)`$ and the candidate verifier requires $`w=e=s`$. A public comparison of the signed gate for wire 20 recovers $s$.

There are 101 proper ternary clauses on 31 old names. Names 1 through 7 are the left endpoints, 8 through 14 their original partners. Name 15 is the marker and 16 the candidate indicator. On an ordinary word the seven input label bits determine all other values, including the possible mask jump. On a candidate the ignored bit, witness and parity coordinate determine everything. Exhausting these two sets of inputs with forced propagation verified exactly 135 words and the one- or two-word bound on every nonzero label.

Both questions use seven disjoint pair rows. Flip the first right side and exchange partners 9 and 10. The signed histories differ at exactly the zero-based positions 12, 53, 54, 85 and 86 in each trial. The old labels available under the new affine conditions are 1 and 7. Each question has exactly one actual old solution.

| Public parameter | Old rank at zero | New rank | Its old label | Unsigned answer in both |
|---|---:|---:|---:|---:|
| 0 | 127 | 131 | 1 | 0 |
| 1 | 130 | 134 | 7 | 1 |

The original verifier on 160,915 names and 632,508 active clauses agreed on all 16 returns across both instances, both queries, both signs and both proposed trial bits. The code also recovers the signed source before testing the gate rule. At the minimum five changed positions there are 294 systems up to permuting whole equations. Choose the two pairs, one of the two other ways to match their four names, then one of the seven right sides. In 207 systems neither instance had a surviving candidate. In 42 each only the first or only the second instance had one. Three had candidates on both. Just the displayed change returned exactly the two requested singleton ranks across the two instances.

A separate test keeps the full cross counts and two genuine program bits represented by four stored bits. Across witness lengths one through six this gave 24 programmed systems and 504 local cycle checks. Each of the four choice statuses occurred six times. These tests used the chart and raw pairs without printing the large trial arrays.

## Formal scope

[PublicPairCycle](../lean/PublicPairCycle.lean) verifies the program transposition `exchange`, exact closure `wrap`, noncandidate exclusion `mismatch`, reduction `equivalent` to the earlier candidate test, and `same_trials` with both signs. The parity rule for accepted words is a hypothesis of the last two statements. The original verifier extension supplies it. The proof uses the [earlier switched-row equivalence](../lean/PublicLostDirections.lean). In that file `regroup` checks that making the optional XOR equality explicit has the same truth value as the first archive's Boolean coercion. The correction changes no result. Counting ranks, forming the proper gate circuit, compiling both histories, and all clock and optimality arguments are handwritten.

The signed archive passed the Python checker and Lean 4.19.0 with these commands in the sibling math workspace, with $P$ a separate empty directory.

```sh
for name in PublicMissingSyndrome PublicLostDirections PublicPairCycle
do
  lake env bash -eu -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    lean --root=../pnp/lean --trust=0 -DwarningAsError=true -o "$1/$2.olean" "../pnp/lean/$2.lean"
  ' bash "$P" "$name"
done
```

`exchange` and `regroup` need no axioms. `wrap` uses `propext`. The other three named cycle declarations additionally use `Classical.choice` and `Quot.sound`. The remaining central step is to force an actual wrong decision by every polynomial algorithm despite the visible partner relation and the syntax of every gate.
