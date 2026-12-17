# A guess at any reprinted site for the genuine address

December 17, 2026. BIAS, family 947, r1878. This is a second attempt after [charging the hidden restrictions](the-cost-of-selecting-a-restriction-on-the-actual-pair.md). A long honest prefix there could solve the entire system, but a fresh challenge paid for guessing that prefix. Here a different reencoding allows a challenge at **every** old site, including each work bit. The test that sees just the affine consequences fails on this encoding.

## The sufficient hint

Fix any proper ternary formula $F$ with $n$ bits, $m$ clauses and just one solution $x$. Use the random reprint $G$ below with $`N=4n+6+m`$ variables. A uniform polynomial procedure, given $G$, chooses any name $i$ and guesses its bit $b$ in the unique satisfying word $W$. It may also abstain. Ask for an inverse-polynomial lower bound on

```math
  \left|\Pr[\text{right}]-\Pr[\text{wrong}]\right|
  \qquad (1)
```

for every such $F$, averaged over the reprint and its coins. Count all draws and give an abstention zero. The procedure can choose the name after inspecting the entire formula. The reduction can even supply the public transformation data. In the clauses-only version one can shuffle sites and clauses, permute literals, and negate names independently before invoking it, undoing the action on its answer.

**This would suffice for the signed gap on the genuine pair and hence for $`\mathrm{NP}=\mathrm{RP}`$.** In particular a word prediction with expected Hamming distance below $N/2$ by even a fixed inverse polynomial would suffice by selecting a uniform bit of it. A fixed polynomial list of procedures with one successful index per old formula also suffices, by trying each one across the queries. There is no need to recognize the index.

[Sheldon and Young, Theorem 4.2](https://theoryofcomputing.org/articles/v009a022/v009a022.pdf#page=12) reduce a high probability of Hamming agreement with a power-sized surplus to a choice via many copies of one bit. Their randomized success condition and an improvement in expected distance are different. A rare large error can erase a frequent small surplus. The [earlier physical Hamming list](weak-literal-advice.md#approximation-to-a-whole-physical-word-with-rare-success) allows rare success at a larger margin. Here we use the ability to prescribe the law of **one row at any index of a fixed randomized grammar**. There is no suggestion that a hint on unrestricted unique SAT is needed as a new general hardness hypothesis. On all such formulas one could already try to estimate a chosen literal's signed mass and restrict recursively, provided one kept the guarantee on every residual input. Here only the specified random reprints are tested.

## Reprint the old instance

Choose three independent uniform affine rows $R,S,T$ on $n$ bits. Their evaluations on $`X=(1,x)`$ are bits $r,s,t$. Put these three names first, followed by $`a_j=x_j+r`$ for every old site. Additions in the construction are binary. An old signed literal $L$ read on its new name gives $`L(x)+r`$, with the sign left unchanged. For each original clause with new literals $A,B,C$, put in a new site $y$ for

```math
     y=\mathrm{majority}(A,B,\neg r),
      \qquad \mathrm{NAE}(y,C,r).
```

Use the two directions for each pair of majority inputs agreeing, and the two clauses excluding constant triples for NAE. These are eight proper clauses. Majority computes the OR of the first two *old* literals, then adds $r$. NAE now enforces the original clause. Use a fresh output even for a repeated OR.

For each row $U$ among $R,S,T$ start an accumulator with, respectively, $s,t,s$. Add $a_j$ if $U$ uses site $j$ and copy otherwise, in a fixed chain of $n$ fresh positions. At one further position add $r$ if the number of included variables is odd, else copy. The last value equals the starting pad plus the variable part of $U$ evaluated on $x$. Constrain it to equal the pad plus the target name plus the known constant of $U$. Encode XORs by the four forbidden triples. For a copy pad both binary clauses with both signs of a distinct existing name. Every term uses three distinct names, including at the final check where pad and target differ. There are $`8m+12(n+2)`$ clauses.

Despite the cross-use of pads this encoding is parsimonious. In any solution define $`x_j=a_j+r`$. Unrolling the three chains pins $r,s,t$ to their specified evaluations since the pads cancel. The masked clause checks then recover $F$. Conversely any satisfying $x$ fixes all masks and masked inputs, and then every site. This also proves that no solution is introduced on a failed isolation.

## Prescribing one row without knowing the bit

For each site we exhibit an effective row $`M_i`$ and a bit $`c_i(x)`$ independent of **all** row draws, such that

```math
            W_i=M_i X + c_i(x).                              \qquad (2)
```

For the three initial sites use the row itself and zero remainder. For each $`a_j`$ use $R$ with remainder $`x_j`$. For the majority site use $R$ with remainder the old OR. For an accumulator on $U$ let $B$ denote its pad row. Let $L$ be the variable part of $U$ up to the current position, padded with zeros elsewhere and in the constant coordinate. Before the correction let $p$ be the parity of its weight. After correction put $p=0$. Use

```math
              M_i=B+L+pR,\qquad c_i(x)=0 .
```

The offset $`L+pR`$ may depend on $U$ and $R$ but never on $B$. In particular the second mask cannot just start with the first mask as pad. At an odd prefix of the second chain that would cancel its independent row. Using a third mask avoids the cancellation.

In each case to prescribe $`M_i=q`$, sample the two other rows normally and solve once for the distinguished row. With $q$ uniform this is an exact bijection of seed spaces. Neither coin probabilities nor the selected site's remainder need to be estimated. This is where the price of guessing every prefix answer disappears.

## Score at the actual first root bit

Leave $F$ as the old payload of the [original pair construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with unique padding as needed. Write $q$ for the first aggregate root row, restricted to the payload and its constant. Independent fair coefficients outside it on pinned zeros have no effect. For a proposed address use only its first root bit $z$. The reduction constructs $G$ as an auxiliary test using $q$ and independent coins. It does not give the chooser any label for the actual address. For fixed $i$ use the score

```math
           g_i(q,z)={\bf1}_{\text{chooser returns }(i,b)}(-1)^{z+b}
```

where the bit in the expression is the returned bit, and set the score to zero on misses. Its uniform substituted mean is zero for each print. In the actual evaluation $`z=qX`$. Let $`\Delta_i`$ be the signed gap averaged over all coins and the original rows. By (2) and the bijection, the sum

```math
       \sum_{i=1}^N (-1)^{c_i(x)}\Delta_i
            = \Pr[\text{right}]-\Pr[\text{wrong}]
```

holds under arbitrary adaptive selection of the site. Thus for margin $`\eta`$ in (1) some fixed $i$ has $`|\Delta_i|\ge\eta/N`$. Try all indices and both signs with the [verified decoder](recovering-the-old-word-from-shifted-address-pairs.md). For this single-bit score the predictor at challenge $q$ just returns the guessed sign on a hit and a fair sign on a miss. Its correlation with $`(-1)^{qX}`$ is exactly $`\Delta_i`$. Every list is checked on the original input. Use the [isolation and padding argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) on arbitrary instances. The reprint and every coin draw have a polynomial cap, including failed isolations. This auxiliary score runs on the reduction side with the original generator data. It is not a cut claimed to reach the upper constant on the received odd-power instance.

## What the obvious hints yield

Literal counts tie at **every** site because each local encoding uses equal numbers of either polarity of each argument. More generally a procedure ignoring all three random row constants has zero signed gain. At each fixed name the distinguished row's constant is fresh after fixing the other data visible to it. This remains true for a selected index since its selection ignores those constants.

Take all affine equations common to the allowed patterns of each ternary scope, then close by binary elimination. The four scopes using one fresh $y$ each exclude two opposite patterns per scope. The scopes differ because the original three inputs are distinct. They have full affine hull and never coincide with chain scopes. Only the affine mask and copy equations remain. Their solutions are precisely arbitrary $x$ with the prescribed mask evaluation and **arbitrary** majority outputs. This statement follows by the same two chain directions as above, with the clause checks removed.

Consequently a majority output is never fixed by this relaxation. Every other site is affine in free $x$, its variable row uniform by (2), adding the fixed unit row for $`a_j`$. The expected number of forced names is exactly $`(4n+6)2^{-n}`$. No independence between sites is needed. Even always guessing correctly whenever there is a forced name therefore gives exponentially small mass if the procedure abstains otherwise. In fact using just the first name when forced attains $`2^{-n}`$. A procedure allowed to use the rest of the clauses can do better on easy instances.

## Evidence

- [Reprint and one-row reduction](../experiments/choosing_one_masked_site_on_the_genuine_power_address.py), e4187a5b0. [Conditional-row and signed trials](../experiments/checking_one_masked_site_against_all_old_restrictions.py), 9b9cbdf9c. For one three-site clause the checker tests 622,592 readings on 19 names, all eight old words and all 4,096 triples of mask rows. Every target row has 256 preimages at each name.
- On an eight-clause four-bit instance with only payload nine, 20,072 of 32,768 seeds have a forced site. The first site's signed gain is exactly $1/16$. The full forced set was unchanged after transporting through 517 sampled signed shuffles. The two row choices from [the physical check](the-cost-of-selecting-a-restriction-on-the-actual-pair.md#checks-on-the-signed-formula) give no forced site and three forced sites respectively. This last check uses the same payload and measurements with an equivalent small source, and does not read the million-bit prints anew. Enumerating the sixteen original candidates gives score one against zero on both examples and already solves their old formulas.
- [Lean check](../lean/ChoosingOneGenuineMaskedSite.lean), 294e13289. Lean 4.19.0 at trust zero verifies the masked gate, prefix, cancellation, row shift and signed-sum selection, with only standard axioms. The generated grammar, conditional samplers, search and clock arguments remain handwritten.

No procedure attaining (1) uniformly is supplied by the affine tests.
