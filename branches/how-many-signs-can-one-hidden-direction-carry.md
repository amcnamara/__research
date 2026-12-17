# How many signs can one hidden direction carry?

**The cost of the hidden clauses in [BIAS](../OBLIGATIONS.md#claims).** At minimum remaining signed rank, a single binary direction across a program cut can carry an arbitrarily large alphabet. The wholly hidden clauses can have maximum occurrence two, with distinct clauses meeting on at most one name. The ambiguity can be realized by an identity matrix of **actual clause completions**. Even with the visible program supplied, a uniform polynomial time signed advantage on every unique input of this form would suffice for one-sided SAT search. The construction also gives a positive extraction when the crossing alphabets have polynomial product.

Use the [two ranks and cut width](how-two-hidden-literals-shorten-the-address-search.md#the-two-ranks), over the binary field. A program word fixes the visible bits. On the unhit list rows let the signed matrix record each hidden literal separately, and add opposite columns to obtain the unsigned matrix. Write $U$ for the hidden names, $`u=|U|`$ and $F$ for the wholly hidden rows. The width uses all visible occurrences in the list, even those on rows that might be hit. We work on the generating side, with the choice of old formula and program under our control.

## Compiling a relation

Take colors $i$ with domains $`[N_i]`$. Specify relations on one to three distinct colors by explicit allowed tuples. Each color occurs. An empty relation can be declined immediately. The following proper ternaries have exactly one extension per simultaneous solution.

For a color of domain size $N$, take hidden names $`q_0,\ldots,q_{4N}`$ and $`a_j,b_j`$ for $`1\le j\le N`$. The hidden rows are

```math
    (\neg q_{\ell-1},q_\ell,t_\ell),\qquad
    (t_{4j-3},t_{4j-2},t_{4j-1},t_{4j})=(a_j,b_j,a_j,b_j).
```

Use an additional visible block of private triples $`x,y,z`$, one per pad pair, pinned at zero by the seven clauses forbidding the other triples. The list rows $`(\neg a_j,x,y),(\neg b_j,x,z)`$ force both pads to zero. The hidden rows now say that $q$ is nondecreasing.

Make one independent visible block per relation. Pin a local triple $`x,y,z`$ to zero in the same way. At each participating color use one flag $`L_j`$ per symbol. Exactly one must hold. Starting with $`p=x`$, for each flag introduce the next prefix $r$ and use

```math
      (p,L_j,\neg r),\quad(\neg p,r,y),\quad
      (\neg L_j,r,y),\quad(\neg p,\neg L_j,y).
```

Continue with $`p=r`$ and finish with $`(p,x,z)`$. Forbid each unsupported tuple by the disjunction of its negated flags, padding with distinct members of $`x,y`$ as necessary. Thus the explicit program has one local word per allowed tuple. For each flag add to the list

```math
            (q_{4j},\neg L_j,z),\qquad
            (\neg q_{4j-1},b_j,\neg L_j).                         \qquad (1)
```

A true flag requests the unique jump at $`4j`$. The two rows force $`q_{4j}=1`$ and $`q_{4j-1}=0`$. Consequently each color must receive just one distinct request, and that condition suffices. It fixes every hidden value. All auxiliary bits in the blocks are also forced once the tuples are chosen. The size, including rejected tuple clauses and explicit program words, is polynomial in the input with domains enumerated. The degree and intersection assertions concern $F$ alone.

## One direction per crossing color

Write names also for unsigned units, and decorate units with $+$ or $-$ in the signed space. In the unsigned quotient by the rows of $F$, the relations $`q_\ell=q_{\ell-1}+t_\ell`$ leave a basis of $`q_0`$ and all pads per color. These are eliminations in order, giving independent rows. In particular the two requested rows at any symbol both have class $`q_0`$. Once pad rows and one request per color are included the rank is $u$.

The signed core rows together with the negative pad units are independent by unsigned projection. Modulo them, the two requests at $j$ again have the same class, by adding the core row at $`4j`$. But the classes of $`q_{4j}^+`$ for different symbols are **linearly independent**. The functional with ones just at $`q_{4j}^+`$ and $`q_{4j-1}^-`$ kills all core and pad rows and picks out that symbol. Thus for any complete program choice, with $`s_i`$ distinct requests at color $i$, the two remaining ranks are exactly

```math
         r_{\rm unsigned}=u,\qquad
         r_{\rm signed}=u+\sum_i(s_i-1).                          \qquad (2)
```

Every list row outside $F$ meets only one block. At a cut let $I$ and $J$ be the rows attached to its two sides. By the [complement calculation](how-two-hidden-literals-shorten-the-address-search.md) the width is

```math
         r(F\cup I)+r(F\cup J)-u-r(F)
```

using unsigned ranks. It counts precisely the colors requested on both sides. The pads belong to only one side. This computation uses the full list on each side. Even restricting to the rows active at any allowed local choices gives the same unsigned spans.

## Computing which sign occurs

The following algorithm only needs the ternaries, the hidden set and explicit blocks. It does not read the colors, the solution or the original relations. Check that each noncore list row meets just one block and that active unsigned spans together with the core at each block are independent of the local option. Check full unsigned rank on the list. These tests pass by construction.

At a cut write $A$ and $B$ for the two unsigned spans including the core. For each extended prefix, check that the signed span of its active rows including the core maps injectively to $A$. If so there is a unique linear lift on $A$ in that span. Store its values on a fixed basis of $`A\cap B`$ modulo the core, using the same unsigned representatives for every prefix. Keep one prefix per value tuple. These operations use elimination.

Indeed a suffix passing its own injectivity test gives a lift on $B$. The two lifts already agree on the core. They give an injective projection of the combined signed span exactly when they agree on the sampled basis, since then they define a linear map on the sum. A failed partial injectivity test cannot be repaired by adding rows. By (2) two prefixes with equal records therefore work with exactly the same suffixes. Starting with the empty prefix and extending through each block proves the claim by induction.

At the end the signed rank test has selected consistent requests. To recover the hidden bits without decoding any color, express the positive hidden column of each name in the basis of the unsigned columns on the active rows. Read the coefficient at its own name. This is the [single marked determinant](which-hidden-clauses-survive-the-visible-choices.md) since the residual word is unique for that program choice. Verify all original rows.

On the construction, at most the product of the crossing domain sizes is retained. Consistent prefixes choose one symbol per crossing color, determining the lift on the intersection. In fact distinct tuples differ there by the displayed signed functionals. Write $L$ for total length and $w$ for maximum width. The clock is polynomial in $L$ and the maximum product, hence at most $`(\max_i N_i)^{O(w)}\mathrm{poly}(L)`$. A reader can simply cap the number retained by $`L^c`$ for fixed $c$ and decline on overflow. A verified witness predicts the actual measured address. The equality score against a proposed address has signed difference $`1-2^{-t}`$ for $t$ measured bits, with zero score on failure. This score uses the generator data.

For a matching cost of preserving all suffixes, give each of $k$ colors two unrestricted unary requests on domain $N$, one per round. Between rounds the matrix of extendibility is the identity of order $`N^k`$, by (1). Each prefix is necessary for some **legal** suffix. Appending a singleton requirement per color can select any one of those completions uniquely. The identity example itself has many solutions. It gives no lower bound on a reader inspecting the whole unique instance.

## What a general improvement would imply

Consider a bounded score computable on every proposed address with a stated uniform clock on all inputs. Suppose its absolute **signed mean difference** between the actual and independent uniform address is at least an inverse polynomial on every sufficiently large unique source constructed above, using the [actual measurement generator](recovering-the-old-word-from-shifted-address-pairs.md#check-of-the-receiving-comparison). The old block program is supplied. The [Walsh extraction](recovering-the-old-word-from-shifted-address-pairs.md) needs polynomially many calls and polynomial additional work, including all guesses. In particular $`2^t`$ is polynomial in the padded length. Pad by forced variables if necessary, using unary relations. Run both signs of the decoder. The only acceptance test is a verified word, also mapped back and checked on the input. Off the unique promise the calls remain bounded and cannot give a false acceptance. Thus a polynomial clock here would imply $`\mathrm{NP}=\mathrm{RP}`$. Already domain two represents each proper ternary clause by one relation, and isolation below handles arbitrary solution counts.

Here are finer clock consequences. For $k$ colors with maximum domain $N$, independently choose a weight per color-symbol pair uniformly from $`[M]`$, with $M$ the least power of two at least $`2kN`$. For any one pair, fixing all other weights leaves at most one value tying the best solution using that pair with the best avoiding it. Distinct optima would give such a tie for some pair. Hence with probability at least half on a satisfiable input the minimum is unique. Add $`k+1`$ running sum colors with domains from zero to $`kM`$ and ternary relations adding the selected weights in order. Pin the start to zero and try every final sum separately. A success at any sum suffices, and the isolated sum has a unique full extension. A constant number of repetitions of isolation and verified extraction gives one-sided success at least half.

* Group $n$ Boolean variables of a proper ternary formula into $`k=\lceil n/\lfloor\log_2 n\rfloor\rceil`$ groups for $`n\ge 2`$. Use group assignments as symbols, and give each clause a relation on its distinct groups. Unused groups can have unrestricted unary relations. After isolation the length is polynomial in $n$ for duplicate-free input and width at most $`2k+1`$ in any order. A uniform score clock $`L^{o(w)}\mathrm{poly}(L)`$ at inverse polynomial gap would therefore give one-sided $`2^{o(n)}`$ time, since $`w\log L=O(n)`$. This statement assumes a fixed finite exponent at every bounded width.
* Give each of $k$ colors a vertex part, with an edge requirement per pair. The same isolation and verification give randomized fixed parameter tractability of partite clique from score time $`f(w)\mathrm{poly}(L)`$ at that gap. In particular this would decide the promise of [Chen, Laekhanukit and Zheng, December 2026 v1, Theorem 1.1](https://arxiv.org/pdf/2612.22155v1#page=2). Their deterministic reductions preserve a randomized conclusion here. The deterministic class consequence of a deterministic approximation in that theorem does not follow from this randomized algorithm.

These are conditional costs. No exclusion of faster search or uniform advantage at unbounded product has been shown.

## Signed checks

[The implementation](../experiments/a_large_alphabet_in_one_hidden_overlap_at_the_address.py) and [Lean checks](../lean/JumpInAHiddenPath.lean) are at `a28c3efb4`.

* Two requests on both of two colors gave exactly 4, 9 and 16 diagonal successes in 16, 81 and 256 trials. One-color tests reached every rank surplus through $`N-1`$ at $`N=2,3,5,11,16`$. In two rounds the peaks were 32, 125 and 243 records at $`(N,k)=(32,1),(5,3),(3,5)`$.
* A full two-color relation, equality and the graph of a permutation on three digits gave two unique trials and one derangement. Each used 101 old names, 225 proper ternaries, 38 hidden names and 24 core rows. Among 46 extensions there were 32 rank failures in each unique trial and 33 for the derangement. A cap of eight declined before retaining nine. Signs were independently flipped and clauses shuffled. The program was supplied in the renamed coordinates.
* The [reduced printer](../experiments/choosing_several_right_sides_at_the_genuine_address.py) verified both genuine words in each unique trial, with 1,404,828 names and 5,790,240 clauses. At forecasts 22 and 3 the conditioned diagonal parity achieved one, with $`9/16`$ under uniform replacement on 32 addresses. This last parity test uses the layout after the old word has been verified.

The clean archive reproduced the Python output. Lean 4.19.0 and Mathlib `c44e0c8ee` at `-t 0` checked `separates` and `step` for monotone jumps, `period` for the unsigned relation and `kills` and `extract` for the signed probes, using only `propext`, `Classical.choice` and `Quot.sound`. The compilation, rank algorithm and complexity implications are mathematical proofs.
