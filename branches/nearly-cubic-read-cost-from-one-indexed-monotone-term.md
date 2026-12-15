# Nearly cubic read cost from one indexed monotone term

For **each fixed degree** $`d\ge 1`$ and **each fixed** $`\eta\gt 0`$, consider proper public clause activations on $n$ names. Fix any history of length $h$ with $`n-h`$ large. A receiver gets both [public trials](one-uniform-pair-for-all-clause-activations.md#the-public-positions). Each classical reply is any one Boolean polynomial of degree at most $d$ over $`\mathbb F_2`$ in the activation bits, chosen adaptively. Require termination on all inputs and success at least $`p\gt 1/2`$ on every forced bit in the family.

There are four laws on these trials, one for each possible set of extending bits. Under **each law separately** expected reply count is

```math
\Omega_{d,\eta}\left((2p-1)^2(n-h)^{3-\eta}\right).
```

The laws can be the same for every bias. They need not be efficiently samplable. The hard inputs have a uniform direct receiver using $`O_{d,\eta}((n-h)^3)`$ individual variable reads in addition to the public layout. It recovers a complete verified assignment for each live arm. A higher constant degree allows a single randomized reply at accuracy three quarters. All lower bounds here concern classical access. Even with a quadratic reader, the four laws improve on the exponent $`3/2`$ of the [single shared location](higher-degree-queries-at-a-single-forced-choice.md).

## The issue with listing every term

Use Sherstov, [The Approximate Degree of DNF and CNF Formulas](https://doi.org/10.1137/23M1557593). The theorem numbering here follows [arXiv:2209.01584v1](https://arxiv.org/pdf/2209.01584v1). The [shorter author PDF, Theorem 4.15](https://web.cs.ucla.edu/~sherstov/pdf/adeg-dnf-stoc22.pdf#page=53) corresponds to [Theorem 5.8 of the expanded text](https://arxiv.org/pdf/2209.01584v1#page=63). That text's Corollary 4.15 is an intermediate amplification step. Credit the published communication and approximate-degree estimates in full.

The multiparty result gives a monotone constant-width formula with nearly linear randomized communication cost at fixed party count. A generic polynomial list of terms need not fit a linear number of public clause positions. In particular, writing one fresh selector variable per term could change the lower-bound exponent. The useful structure is in [Theorems 3.6 and 3.9 with equation (3.17)](https://arxiv.org/pdf/2209.01584v1#page=34) and [equations (4.61) and (4.62)](https://arxiv.org/pdf/2209.01584v1#page=47). One choice of group and a constant number of positions certify a positive output. The only external list needed to check their color has at most one small integer per position **in one group**, shared across the groups.

The comparisons checked were number-on-the-forehead lower bounds for monotone DNFs, explicit balanced colorings, formula indexing and dense ternary lookup. The published result supplies a hard family. The task remaining here was to charge all the names needed to certify a single positive term in the public input model, including dummy entries and marker signs. The coordinator suggested splitting the table address and carrying one checked bit on the first coordinate.

## An exact ternary lookup

Consider $m$ public words of $b$ bits each with $`m,b\ge 1`$. Use powers of two $`I,J,K`$ whose product is the smallest power of two at least $m$. Set $`s=\lceil\log_2 m\rceil`$, $`t=\lceil\log_2 b\rceil`$ and

```math
i=\max(0,\lceil(s-2t)/3\rceil),\quad
j=\lfloor(s-i)/2\rfloor,\quad
I=2^i,\quad J=2^j,\quad K=2^{s-i-j}.
```

Encode the address by its three binary fields and decode them into three one-hot lists. A binary decoder can produce all flags by sharing prefix conjunctions, costing linear size in its number of leaves. Give distinct constant flags to singleton lists. At a valid address $`(a,c,e)`$, the desired bit at position $r$ is $`Z(a,c,e,r)`$. On addresses past the end fix any chosen default.

Guess the output $y$. For each first flag, output bit and $`u\in\{0,1\}`$ use a separate name for

```math
U_{a,r,u}=[\text{first}=a]\land[y_r=u].
```

Require the gate definition in both directions. For each table entry and bit add a single negative ternary clause on $`U_{a,r,1-Z(a,c,e,r)}`$ and the second and third flags at $c$ and $e$. At the actual address, a wrong bit now loses its row. The right bits pass, since at any other address at least one flag is absent. This uses $`O(mb+b)`$ rows and

```math
O(Ib+J+K+b+\log m)
   = O((mb)^{1/3}+b+\log m)
```

names. When $`s\le 2t`$, both secondary lists have length at most $`2b`$. Otherwise each of $`Ib,J,K`$ is within a constant factor of $`(mb)^{1/3}`$. The main term is sharp for arbitrary tables with fixed address and output ports and a fixed interpretation of the mask. Two different tables require different masks by correctness on the address of disagreement. Hence $`8\binom n3\ge mb`$, and explicit ports already take $`\lceil\log_2 m\rceil+b`$ names.

For a private array of one-bit permissions use three flags and activate their negative clause exactly when permission is zero. The first field may include the marker, selecting one of two arbitrary arrays. This requires one uniformly placed activation per private bit per occurrence. All other clauses are fixed, independent of the private data.

## The exact positive certificate

A stage has $`\theta`$ groups of $s$ input bits, $N$ outputs, width parameter $w$, modulus $`N+1`$ and a list $`z_0,\ldots,z_{s'-1}`$ with $`s/2\lt s'\le s`$. Use zero-based indices. The reserved last color is $N$. A request for output $`j\lt N`$ succeeds if some group contains either

* $`w+1`$ distinct live inputs anywhere in that group, or
* $w$ distinct live inputs in the first $`s'`$ positions with $`\sum z_i\equiv j\bmod (N+1)`$.

This is exactly the positive condition in (4.61)–(4.62) after subtracting one from both sides of the color numbering. The group is common to the children of one node. Two separate requests need not choose the same group.

At a node guess the group $g$ and $`w+1`$ bounded indices in sorted order. Require strict increase through the first $w$ positions. The last either strictly increases or repeats the previous position. In the latter case check that the previous position is less than $`s'`$ and check the sum of the first $w$ colors modulo $`N+1`$. In the former case a short list imposes no restriction. The sum equality can be tested by comparing it with $`j+u(N+1)`$ for $`0\le u\lt w`$. Each child request is at $`gs+i`$. On the repetition branch require a proof of the repeated child again. Duplicating a valid proof is possible. It avoids having any unused subtree whose private clause could accidentally restrict an intended solution.

At a bottom request for position $j$, guess an index $`0\le u\lt G`$. Require permission $`Gj+u`$ from all $k$ owners on the half selected by the marker. Thus the leaf is **negated disjointness**, true when a common entry exists. There is no unique-hit restriction.

Induction now proves equivalence between the requested bit being one and existence of a complete proof tree satisfying all these conditions. For the backward direction each short node is in the colored set of its requested output, and each long node supplies the uncolored alternative. For the forward direction take the indicated positions and duplicate the final subtree in the short case. Aliased leaf occurrences read the same private bit. Neither implication assumes the proof is unique.

Start at index zero of the original dictator. The number of possible request **nodes in one proof**, including repeats, is bounded by a constant once the number of levels and widths are fixed. This differs from the number of terms obtained by expanding all choices. Index and sum comparisons, constant multiplication, binary addition and bounded guesses use polynomially many gates in the bit length of the parameters per node. Use both directions of every gate definition, discard tautologies and expand any one- or two-literal condition over all signs of the missing distinct spare names. These proper ternary clauses impose the same conditions for every value of the spares. Keep the lookup flags on fresh names distinct from the headers and reserve early names for padding. Each private clause uses one output from each of three decoder groups. No gate definition uses all three. The two or fewer spare names for padding may always be chosen among the first four names.

The [compiler](../experiments/naming_a_multiparty_dnf_term_in_public_clause_activations.py) makes the marker the first name after the public history. Both trials use the **same** signed activation mask. In each private copy the zero marker selects the first list and the one marker the second. Changing any single source bit changes only its own permission slots. In particular this replication causes no increase of binary degree under substitution.

## Uniform parameters and the size bound

Here is an integer implementation of the amplification in [Theorem 5.1](https://arxiv.org/pdf/2209.01584v1#page=58). To avoid relying on exact floors of real logarithms or an unspecified explicitness convention, use [Theorem 4.5](https://arxiv.org/pdf/2209.01584v1#page=45) directly. We grant that theorem with the explicit color map in its proof. Its parameters called $`n,m,k`$ there are called $`s,l,w`$ here. Let $K$ be a fixed positive integer and $`\theta_0=t`$ a growing integer. At stage $`i=1,\ldots,K`$ use

```math
\begin{aligned}
\theta&=\theta_{i-1},\qquad \alpha=(2/3)^{i-1},\qquad
 N=\theta^2,\qquad s=\lfloor\theta^\alpha\rfloor,\\[0pt]
l&=\lfloor\theta^{\alpha/4}\rfloor,\qquad
 w=\lceil 200/\alpha\rceil,\qquad \beta=\theta^{-3},\\[0pt]
D&=\lceil\theta^{1-5\alpha/8}\rceil,\qquad
 T=\theta_i=\theta\lceil\log_2\theta\rceil^2.
\end{aligned}
```

Pad the preceding function up to $N$ inputs by ignoring new coordinates. It used at most the previous group's count times its span, hence at most $N$. Padding does not change its approximate degree on weight at most $`\theta`$, in either direction, by restriction to the zero suffix and ignoring the suffix. The initial function reads only position zero.

The checks of (4.44)–(4.48) use fixed $K$ and sufficiently large $t$.

* $`s/2\ge l\gt w`$. The first summand in (4.45) is superpolynomially small. The second is at most $`\theta^{2-200/16+o(1)}`$. The right side is $`\Theta(\theta^{-7-\alpha/2})`$. The chosen $w$ also meets the width needed for the explicit coloring.
* $T$ dominates the fixed multiples of $`\theta(1+\ln\theta)`$ and $`\theta w`$ in (4.46), and $`T\ge D`$. In (4.48) the log of the prefactor is $`O(D\log\theta)`$ by bounding the binomial coefficient by $`(s\theta)^D`$. The subtracted term in that logarithm has magnitude $`\Omega(\theta^{1-5\alpha/8}\log^2\theta)`$. Thus the additional error $`\Delta`$ is smaller than any inverse power.
* Start at error $`7/16`$ with approximate degree one. Each stage reduces this approximation tolerance by $`\beta\theta+2\Delta=o(1)`$, keeping the final tolerance above $`3/8`$. If the preceding degree at weight at most $`\theta`$ is at least $`\theta^{1-\alpha}`$, the bound in Theorem 4.5 is the minimum of $D$ and at least a fixed positive constant times $`\theta^{1-\alpha}\sqrt{s/(2l)}`$. Both dominate $`T^{1-2\alpha/3}`$ since $`2/3-5/8=1/24`$. This proves the induction at weight at most $T$.

Let $`\rho=(2/3)^{K-1}`$ and $`B=\theta_{K-1}\lfloor\theta_{K-1}^{\rho}\rfloor`$ be the final input length before replacing the bits by intersections. Full-domain approximation at tolerance $`3/8`$ is at least as hard as the final restriction. Writing $f$ for this monotone function, we have

```math
\deg_{3/8}(f)\ge \theta_K^{1-2\rho/3}
        \ge B^{(1-2\rho/3)/(1+\rho)} .
```

The explicit integer lists need no search over colorings. For these parameters use the eventual nontrivial case of Theorem 3.6. With modulus $`R=N+1`$, set $`P=\lfloor s^{1/4}\rfloor`$ and $`A=\lfloor\sqrt s\rfloor-1`$. For each prime $`P/2\lt p'\le P`$ not dividing $R$, list the residues $`u+v(p')^{-1}\bmod R`$ with $`1\le u\le A`$, $`1\le v\lt p'`$. These are (3.5) with all nonzero residues at the small prime. The construction applies eventually because $R$ exceeds $`P^2(A+1)`$ and the discrepancy bound in (3.7) tends to zero. Repeat the resulting set as many whole times as fit in $s$ positions. This is the list in Theorem 3.9. The code includes a tiny-size fallback for an empty list. No asymptotic hardness is attributed to that fallback. Integer roots by powering and binary search, a sieve or trial division, and ordinary modular inverses suffice.

For fixed $K$, every $`\theta`$ above is $`t^{1+o(1)}`$, and $`B=t^{1+\rho+o(1)}`$. In particular every list, **even counting all its bits**, uses $`O(s\log R)=o(B)`$ bits. This is why the table lookup fits. It would not follow from the width of an arbitrary monotone formula.

## From the activated term to four costs

Put $`k=d+1`$ and $`G=(2^k k\lceil\log_2 t\rceil)^2`$. With $`M=BG`$ source bits per owner per marker, the single-half predicate is

```math
F=f\circ\neg\mathrm{DISJ}_{G,k}
```

with independent copies at the $B$ bit locations. This uses exactly the composition in Theorem 5.8, allowing a slowly growing group size $G$ so the construction needs no value for the theorem's hidden constant. Apply [Theorem 5.7](https://arxiv.org/pdf/2209.01584v1#page=63) to the function of complemented input bits. Its approximate degree agrees by the affine substitution and its inverse. Use parameters $`3/4`$ and $`1/3`$. The logarithmic multiplier on the degree grows because $`\sqrt G/(C2^k k)`$ tends to infinity for the theorem's fixed $C$. The additive loss is $`\log_2 12`$. Hence the randomized multiparty cost is at least of order $`B^{(1-2\rho/3)/(1+\rho)}`$ for fixed $k$.

The number of names besides the history is $`\Theta(M^{1/3})`$. An individual private lookup uses that many by balanced address decoding. The constant number of smaller color lookups and a number of arithmetic gates polynomial in $`\log M`$ fit this budget. The total number of occupied clause positions is $`O(M)`$. All constants may depend on $K$ and $k$. Every requested length is available up to constant factors. Double $t$ starting from a fixed small power of two. The ratios of successive $M$ are bounded since the recursion depth is fixed. Count the names from the parameters and stop at the first size that does not fit. Use the preceding size and leave extra names fixed to zero by proper clauses. The first overshoot also has polynomial size. The compiler can use a trivial family up to the first fitting size. This gives a uniform polynomial-time layout with $`M=\Theta((n-h)^3)`$ for large $`n-h`$.

Grant the [two-edge stopping argument](higher-degree-queries-at-a-single-forced-choice.md#from-a-communication-problem-to-one-pair-of-hard-laws). Its proof used unique intersection only to lower bound a single yes/no problem on one half. Substitute $F$ throughout. In detail, one half consists of $k$ private rows. Any degree at most $d$ query, after fixing the other half, is an XOR of terms each missing one of those rows. This still holds when several occurrences of the same permission are queried or when the trial offsets are encoded separately per position. One allowed table query can therefore be sent with $k$ bits on the common blackboard. The query threshold for this table is at least the above communication cost divided by $k$.

Ben-David and Blais, [Theorem 4.6](https://cs.uwaterloo.ca/~eblais/assets/pdf/minimax.pdf#page=29), now supply laws on $F=0$ and $F=1$. Place them independently in both halves and map them to the same signed public positions. Each expected cost is at least $`(2p-1)^2/96000`$ times the table threshold, including the two corners where accuracy is free. This requires no representation of the complement of a hard DNF by a small positive certificate. Choose $K$ so that

```math
3\,\frac{1-2\rho/3}{1+\rho}\gt 3-\eta .
```

Since $`\log G=o(\log B)`$, the strict inequality absorbs this factor, proving the claim. A collection of queries fixed in advance, or a decoder probing bits of any fixed-degree encoding with all independent randomness supplied, is covered as well.

## Direct recovery and two ways around the access restriction

The receiver knows the construction parameters and positions. Check the history, consistency of both trials, the common fixed part and equality of the repeated permissions for each private bit. From the ordered ternary deviations reconstruct the two arrays. Constants and the quinary right sides can be checked from the same numbering. Unknown permutations of positions are outside the guarantee.

On each half find an all-ones column for every successful bottom request by one scan. Process stages from the leaves upwards. In a group with at least $`w+1`$ supported positions, the same long certificate works for every requested index. Save that common answer. In a group of exactly $w$ supported positions, require all indices within the list and compute their color. Keep a proof at that single index if it is not the reserved color. Smaller groups give nothing. This yields a sparse map or a universal answer at every stage, without allocating $N$ bits at every level. Only the subset actually used at the next stage needs direct addressing. The number of group positions and the number of stored proofs are $`O(M)`$ over the constant number of stages. Each proof contains a bounded number of indices. The saved choices determine every guess, lookup result and gate of a full witness. Check it on the received clauses. When neither half works, stop and report no word.

This costs $`O(M)`$ indexed word operations with precomputed positions and logarithmic word size. Sorting sparse input or aligning by comparison can add a logarithmic factor. Checking the whole public outer layout, including defaults, takes $`O(n^3)`$ indexed operations. The Python replay with large integers permits quadratic bit work in the number of slots, times logarithmic factors. On an amplified presentation add the public template generation and verification costs of the [fixed construction](one-uniform-pair-for-all-clause-activations.md). The receiver's decision and extraction concern the original assignments. The numerical tests below use the unamplified ordered projections.

First, each complete term checks at most $`k\prod_i(w_i+1)`$ private bits. On a uniformly chosen half take the XOR of the products for an independently uniform subset of all syntactically legal terms. A half without a true term gives zero. If there is at least one true term the result is fair. Predict that half on one, the opposite half on zero, for success three quarters on forced inputs. This single higher-degree polynomial can be produced by expanding all polynomially many terms at a large fixed exponent. Neither its raw evaluation nor the random description is free in a time bound.

Second, in a different model a coherent phase oracle for arbitrary parities with the subset itself as a full-length quantum address reveals the whole activation mask in one query by [Cleve, Ekert, Macchiavello and Mosca, equations (3.8)–(3.9)](https://arxiv.org/pdf/quant-ph/9708016#page=7). That operation supplies an entire input-length address register. The present lower bound counts classical replies and makes no assertion about coherent access to ordinary single slots.

## Signed checks and limits

The [replay](../experiments/check_the_modular_colors_and_both_private_lookups.py) independently reconstructs the full signed alphabet and residues and checks the sparse receiver.

* The 100-name case used 392 fixed clauses and 24 private occurrences. Four complete words passed 1,293,600 signed clause positions each, plus the public pin and domain checks. On dead companions the two old words each lost exactly six positions. Changing just one alias at zero-based offset 1,214,683 was rejected. So were disagreeing activations, reversed pin rows and a changed quinary residue.
* The two-stage 493-name case had 1,962 fixed and 72 private clauses. All 512 triples of three-bit permission arrays agreed on literal term enumeration, subset evaluation and the bottom-up receiver. With the varied input on either side and a control on the other, 1,024 public calls gave 378 dead, 319 forced to each bit and eight flexible. All 654 returned words passed. At width two an independent 128-branch check accepted precisely ten certificates.
* On a false 171-name input, overwriting bit 48 of a color lookup and recomputing every later gate leaves exactly one failed row at zero-based public offset 3,754,618. Omitting it admits that specific word. A separate two-stage test with a two-bit history, non-power-of-two addresses and 864 private occurrences on 1,198 names reached all four outcomes.
* The explicit lists on starting scales 256, 1,024 and 32,768 had lengths 240 and 576, 930 and 2,160, and 31,680 and 37,828. The integer schedule also passed 9,520 address splits. At $`t=2^{120}`$ the final pre-intersection lengths at depths 3, 5 and 9 had 214, 213 and 248 binary digits. The largest color table size including word bits took 128 binary digits at each depth. These were integer profiles. The checks do not build production-sized formulas or verify the hidden constants in the asymptotic theorem.

The [Lean file](../lean/IndexedDemandTerm.lean) verifies `exactRead` and `padded` given the first-flag conjunctions, and `enoughSlots` given the correctness relation. Lean 4.19.0 reported `propext` and `Quot.sound` for all three, also `Classical.choice` for the counting statement. The asymptotic arguments and the communication and stopping transfers are mathematical. The signed archive passed

```sh
python3 -B experiments/check_the_modular_colors_and_both_private_lookups.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/IndexedDemandTerm.lean)
```

This measures a restricted resource for the original decision on both signs. The direct solver itself shows why almost cubic read cost is compatible with efficient search. The step to an extending choice for arbitrary public activations, and the conditional objective assuming $P=BQP$, remain open.
