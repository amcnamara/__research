# When a short list of negative supporters reveals a satisfying assignment

The [two-negative bound](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md) below a fixed linear gate budget cannot extend to arbitrary linear budgets with a fixed list length. Even allowing a constant-factor longer list can require a satisfying assignment **on a circuit that always outputs one**. With another constant factor one can produce the list directly from the permissions.

## Statement

Let $`n=8\binom v3`$ denote the full proper SAT permission length. A zero requires the signed clause. A proof follows both inputs of a true AND and a choice of true input at each visited OR. It includes the output and the visited literals. A list of unsatisfiable inputs supports a proof at $x$ if each visited name is true at some input on the list. A weighted support gives nonnegative weights to unsatisfiable inputs and requires total weight at least one at each visited name. A list gives weight one to each occurrence.

For polynomially bounded integers $`b\ge2,A\ge1`$, at every sufficiently large length there is a nonuniform circuit of $`O(n A^2 b^2)`$ binary AND/OR gates with both input signs free, having the following properties.

1. It accepts every input. At **every satisfiable input** $x$ and for **every** accepting proof, the minimum list size and the minimum total weight are both $b$. One list of size $b$ works for all those proofs at once.
2. If a weighted support of any of these proofs has total weight $`W\le Ab`$, at least $`b/2`$ of its weight lies on inputs from which a public decoder reads a satisfying assignment for $x$. At weight $b$ every input of positive weight supplies such a word. The short list supplied using a witness changes $`O(v+\log b)`$ bits per negative.
3. A deterministic algorithm given only $x$ and the parameters constructs $`O(Ab)`$ negatives supporting **all** those proofs. Each negative just deletes permissions on $`O(\log(Ab+1))`$ triples. The algorithm can generate this list without reading a single gate or knowing an assignment.

A larger polynomial-size version with the same guarantees can be generated uniformly in polynomial time. The decoder and both list constructions work with either version. The guard may be ANDed into any candidate. Its output is constant, so possible success with unrestricted support at each satisfiable $x$ is unchanged. In one direction restrict a successful proof to the old input of this AND. In the other, adjoin the explicit longer list. The new AND is supported by the old output's negative. This works for a wrong candidate too.

Thus no fixed number of genuine negatives answers the [SIZE proof question](which-shared-gates-meet-every-accepting-proof.md#the-remaining-sat-test-and-a-clean-replay) throughout the linear-size regime. Even a single polynomial bound on the list length independent of the circuit exponent fails. The question itself allows a different supporter at **each** name. Nothing here forces a failure in that model.

## What a negative can carry

Choose two disjoint blocks of $`m=8+\lceil\log_2 b\rceil+v`$ triples each in public order. A block includes all eight signs on each triple. On a positive input every triple has at least one permission one. Indeed for an assignment $w$ there is just one clause on each triple false under $w$. The corresponding permission must be one.

The first triple of each block is its marker. A marker with at least one permission one is live. An input with both markers live is ordinary. Assign each of the $b$ groups to one block by parity of its index starting at zero. Both blocks have at least one group.

For group $j$ a local tag requires its own marker all zero, followed by $`\lceil\log_2 b\rceil`$ bits naming $j$. The payload filling the rest of this block consists of $v$ bits for $w$ and seven bits per original triple of the block. The count is exact since $`m=8+\lceil\log_2 b\rceil+v`$. Decode the block by filling the unique permission dictated by $w$ on each triple with a one and using the other seven bits in fixed order relative to that position. The replay uses order given by exclusive OR with the nonzero three-bit masks. No permission outside the block is changed in decoding.

Given $x$ and any satisfying $w$, one can therefore replace each group's block in turn by this encoded block. Write $`y_j`$ for that replacement. Each $`y_j`$ is unsatisfiable, since it has an all-zero marker. Its decoded input is **exactly** $x$. Conversely, on a local tag whose other marker is live, the circuit checks that the payload word satisfies every compulsory clause **outside** the block. The block is already correct for that word by decoding. Whenever this check succeeds, the word satisfies the entire decoded input. The list can use different assignments in different groups.

Write $P$ for the local live test, $R$ for the other live test, $T$ for the local tag and $V$ for the outside verification. Use
```math
B_j=(P\lor T)\land R\land
       \bigl(\neg T\lor (T\land V)\bigr).
```
Define $`F_j`$ to pass the outside bits unchanged. For either sign of each inside bit use the OR of the raw sign AND $`\neg T`$ with its decoded sign AND $T$. The complementary sign can instead use the De Morgan dual, as in the replay. All its inputs are still local to the block. Both sides of each other required complement are implemented by separate gates if necessary. All verification work uses Boolean logic with binary fan-in. Each triple takes constant work by the three assignment bits, so the cost up to here is $`O(n)`$ per group.

An ordinary input passes every $`B_j`$ and has $`F_j`$ equal to the input. Any other input passes at most one $`B_j`$, and if it does, the corresponding tag and verification have succeeded.

## Required names

Use one common code $H$ on $n$ bits, with $`bL`$ coordinates partitioned into $b$ equal groups. Each coordinate consists of $`\ell`$ binary linear forms of the original word. Require that two distinct inputs agree in at most $`L/(2A)`$ coordinates. The circuit uses group $j$ of this code on $`F_j`$. Write $`H_i`$ for the symbol at coordinate $i$. At every coordinate in group $j$, construct the gate
```math
\neg B_j\lor
\bigvee_{a\in\{0,1\}^{\ell}}
    \underbrace{\bigl(B_j\land[H_i(F_j)=a]\bigr)}_{G_{i,a}}.
```
The output is the AND of all these gates. The displayed indicator AND must be a gate in its own right. Each equality uses a prefix tree of signed symbol bits. Expand every large conjunction and disjunction into binary gates. All coordinates accept identically.

At a positive $x$, **every proof must visit** $`G_{i,H_i(x)}`$ for every $i$. The alternative $`\neg B_j`$ is false and all other symbols fail. Retain a separate occurrence at each coordinate. Counting with multiplicity would work even if some names were shared.

For a genuine negative $y$, call it good for $x$ if it passes a tagged group with decoded input $x$. Such an input carries a checked assignment and covers exactly the $L$ required indicators in its group. All other negatives hit at most $`L/(2A)`$ required indicators. For an ordinary negative use $`y\ne x`$ and code distance on the same word in every group. For a tagged one use the same distance on its single decoded word. Failure of all group tests gives no hits.

If $G$ is the weight of the good inputs, double-counting gives
```math
b L\le L G+\frac{L}{2A}(W-G),
\qquad 2Ab\le(2A-1)G+W.
```
Since $`G\le W`$, we have $`W\ge b`$, with $`G=b`$ at equality. At $`W\le Ab`$ we get $`G\ge Ab/(2A-1)>b/2`$. In particular sampling in proportion to the weights reads a correct word with probability at least $`1/(2A-1)`$. The proof itself need not be available to the decoder.

## Why the short list covers the branch all the way down

The $b$ actual negatives $`y_j`$ support every proof at $x$. Every coordinate gate and every final combining AND is tautological. At an indicator in group $j$, $`y_j`$ has the same decoded word and passes $`B_j`$. Every visited equality gate and every visited signal in the encoder is true there by agreement of the encoder inputs. This includes any shared or cancelling work within that copy.

Every visited signal within an inside multiplexer or its local decoder is true at a replacement in the **other** block. The whole local block then agrees with $x$, including each local test of a marker, the tag and their complements. Outside raw signs agree at $`y_j`$. Every visited partial AND of $`B_j`$ is true at $`y_j`$, as is the OR $`\neg T\lor(T\land V)`$. At $x$ that OR must choose $`\neg T`$. The live marker of the other block is supported by $`y_j`$ and all local marker checks by a replacement on the opposite side. The outside check cannot be traversed at $x$ because $T$ is false. This last argument only applies to names on the proof.

## A longer support without finding an assignment

Take $`\ell\ge2`$. Choose $`\ell+1`$ disjoint **positions of triples**, avoiding the two markers and including a nonmarker in each block. Distinct triples may share variables. Use every nonempty subset of these positions, setting all eight permissions of every selected triple to zero. These are $`2^{\ell+1}-1`$ ordinary negatives. The input changes add over the binary field because the positions are disjoint. On every resulting input all group tests pass and all decoded words are the input itself.

For each coordinate $i$ the changes in its symbol are a binary linear map from $`\ell+1`$ bits to $`\ell`$ bits. Some nonzero change fixes that whole symbol. This covers the required indicator and every true equality prefix and OR ancestor on its path at this coordinate. Use a separate change for each encoder signal. In a binary XOR circuit each partial linear form is itself linear, and all the De Morgan gates used to combine two such forms are functions of just those two forms. Again there is a nonzero simultaneous kernel element. This is why we specify the implementation of the code. Merely knowing that the final output is linear would not give this guarantee for its internal names.

Every local signal used in passing the raw block is preserved on a deletion in the opposite block. Each outside literal also has a deletion away from it. The group-level ANDs and the OR guarding verification stay true on the whole list, and verification itself is bypassed just as above. This accounts for every name. For $`2^\ell=O(Ab)`$ the list has the claimed size.

## Cost of the codes

**Linear cost at fixed parameters.** We use [Drucker and Li, version 1, Theorem 1.1](https://arxiv.org/pdf/2402.00378v1#page=2) at rate $`1/8`$ and distance $`1/4`$. These satisfy the strict entropy condition. Their stated linear wire bound at inverse-Ackermann depth gives a binary linear encoder of length $`8n`$ with $`O(n)`$ binary XOR gates after expansion. Depth is free here. A direct proof of the weaker ingredient needed here is given below.

Append an equal number of zeroes. Each nonzero message difference has relative weight in $` [1/8,1/2]`$. Set $`L=2An`$ and choose $`q=2^\ell`$ least with $`q\ge32Ab`$. For each bit of each of the $`bL`$ symbols independently take the XOR of $k$ independent samples with replacement from the padded encoding, with $k$ least such that $`(3/4)^k\le1/(2\ell)`$. The probability of agreement on a symbol for a fixed nonzero difference is at most
```math
2^{-\ell}(1+1/(2\ell))^\ell\le e^{1/2}/q\le 1/(16Ab).
```
The chance of at least $n$ agreements is at most $`\binom{bL}n(16Ab)^{-n}\le(e/8)^n`$. Take the union over fewer than $`2^n`$ **differences**. A fixed good circuit therefore exists. Compute a separate encoder for each group's decoded word. All symbols in a group share it. Binary XOR costs a constant in both signs. Each symbol requires $`O(\ell k)`$ further gates and $`O(q)`$ gates for all its indicator prefixes and ORs. This gives
```math
O(bn+bL(\ell k+q))=O(nA^2 b^2).
```
There is no free table indexed by the input.

For a self-contained linear encoder argument, it suffices to use a larger constant length factor. For a message of length $u$, send each coordinate to six independently sampled sites out of $`\lfloor u/2\rfloor`$, adding modulo two. Some such linear map $M$ has no nonzero kernel vector of weight at most $`\epsilon u`$ for a small absolute $`\epsilon>0`$. In fact a support of size $s$ mapping to zero uses at most $`3s`$ sites. For sufficiently large $u$ and $`s\le\epsilon u`$ the union bound is at most
```math
\binom us\binom{\lfloor u/2\rfloor}{3s}
       \left(\frac{3s}{\lfloor u/2\rfloor}\right)^{6s}
  \le (C(s/u)^2)^s.
```
The sum is less than one for small enough $`\epsilon`$. Recursively encode $`M x`$ to length $`D\lfloor u/2\rfloor`$ with distance at least a quarter. In the concatenation of $x$ and this encoding any nonzero input gives relative weight at least $`\epsilon/(1+D/2)`$. To avoid a dependence of the sampling cost on the induction threshold, fix an even $D$ large enough for the union bound below, then fix the fan-in. Append equally many zeroes and take $`Du`$ independent constant-fan-in sampled parities, choosing the fan-in so each is one with probability at least $`3/8`$ on every nonzero word. The tail below a quarter is at most $`\exp(-Du/32)`$ by Hoeffding, enough after union over all messages. For bounded $u$ use independent uniform linear forms directly with the same length factor. The gate recurrence is linear. This argument supplies the encoder needed after changing its constant length, without the depth conclusion of the cited theorem.

**Uniform version.** Set $`Q=2^p`$ least above or equal to $`4Abn`$. View the $n$ bits as coefficients of a polynomial over $`\mathbb F_Q`$ of degree less than $n$. Evaluate at $`4Abn`$ distinct points. For each evaluation multiply by every field scalar and project onto the first $`\ell=\lceil\log_2(4Ab)\rceil`$ binary coefficients. A pair of different polynomials agrees outright at fewer than $n$ points. At each remaining point the projected agreement fraction over multipliers is $`2^{-\ell}`$. Thus the overall agreement fraction is less than $`1/(2Ab)`$. Take $`L=4AnQ`$. These are binary linear maps. One can find the defining irreducible polynomial by trial and compute every binary matrix entry in polynomial time in $`n,A,b`$. Expand each form by binary XOR and proceed as before. This version only asserts polynomial size. The longer proof support still has $`O(Ab)`$ entries.

## What search would cost

For the uniform version and any fixed integer $`A\ge1`$ and $`b\ge2`$, suppose an algorithm given a satisfiable $x$ produces, in polynomial time, at most $`Ab`$ genuine negatives supporting **some** proof in this known circuit. It need not say which proof. Read the tagged assignment of every proposed supporter and check it on $x$. At least one works. On an unsatisfiable instance no checked assignment can work, regardless of what the algorithm does. Use the promised polynomial clock and reject on timeout. Bounded exceptional lengths can be handled by direct search. The full catalogue is NP-complete by the ordinary proper three-clause encoding, including padding with unused variable names. Conversely under $`P=NP`$ one can find a witness by self-reduction and output the $b$ tagged replacements. Thus the uniform small-list task is equivalent to $`P=NP`$. There is a corresponding nonuniform statement with SAT in $`P/\mathrm{poly}`$ and polynomial-size list generators. The same reasoning permits polynomial parameters with efficient descriptions. This is a consequence about efficient **generation**, with neither class assumption used in the existence or size calculation.

The unrestricted support algorithm above works on exactly this guard without any such assumption. Attaching it to a hard candidate does not provide the old proof. A short support chosen under an efficiency requirement and the existence of a proof admitting separate genuine negatives are different tasks.

## Comparisons and replay

The comparison here used superimposed codes, disjunct matrices, frameproof codes, separating families, combinatorial group testing and linear encoders. [Tran and Scarlett, preprint version 2, Section II-A, equations 3 and 4 and the following construction](https://arxiv.org/pdf/2611.25468v2#page=2) describe the classical Kautz–Singleton use of Reed–Solomon evaluations followed by unit vectors. We grant this construction. Their probabilistic testing guarantee is not used. The distance argument is elementary and applies to all competitors. The extra step is making *genuine negatives* that cover precisely one full group, can be decoded into an assignment, and still support the visited inputs and intermediate gates of a Boolean proof. The [earlier sampling comparison](how-exact-literals-change-the-cost-of-sampling-sat-rows.md) allows hardness assumptions in building laws against many circuits. Here a single always-true circuit is fixed and no such assumption is used. Independent priority remains unassessed.

The [gate replay](../experiments/reading_a_sat_word_from_a_short_negative_support.py) uses direct Reed–Solomon symbols for two small instances. With $`K=\lceil n/p\rceil`$, pack $p$ bits per field element, take $`L=2AK`$ and check $`bL\le 2^p`$. Two distinct inputs agree in at most $`K-1`$ positions. The longer deletion list here uses $`p+1`$ triples. It has 511 or 1,023 entries because these direct symbols are wider than the projected uniform construction.

Both tests use seven SAT variables and 280 physical permissions, check the signed decoding at every position and check the unique witness by all 128 assignments. They evaluate each binary gate, including the complementary rail. The proof union takes all true alternatives at every visited OR, hence tests every proof. Corrupting the stored word and changing the decoded formula with the same word are separate controls.

| Groups | Factor | Field size | Reachable binary gates | Visited names in union | Mandatory names | Maximum other hits observed | Tagged list | Deletion list |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 256 | 781,667 | 264,818 | 210 | 15 | 3 | 511 |
| 4 | 2 | 512 | 2,550,661 | 764,464 | 512 | 6 | 4 | 1,023 |

[ReadingAssignmentsFromSupportedProofs](../lean/ReadingAssignmentsFromSupportedProofs.lean) checks the row capacities from the code agreement, alignment and verifier premises. It proves the weighted bound, the tight case and extraction of a validating row. The Boolean construction, its size, its decoding and the unrestricted support are handwritten. The clean Lean 4.19.0 replay at trust zero uses only `propext`, `Classical.choice` and `Quot.sound`. The signed source snapshot can be replayed as follows.

```sh
set -eu -o pipefail
export PATH=$HOME/.elan/bin:$PATH ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
export LEAN_PATH=$(python3 - <<'PY'
from pathlib import Path
import subprocess
base=Path("../math").resolve()
deps=subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=base,text=True).strip().split(":")
print(":".join([str(base/p) for p in deps]))
PY
)
test "$(git -C ../math/.lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version
here=$(mktemp -d)
git archive 06bab6ed55d7008b89adae9fd2dec2ed6b12f0f2 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in ReadingAssignmentsFromSupportedProofs
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in reading_a_sat_word_from_a_short_negative_support
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
