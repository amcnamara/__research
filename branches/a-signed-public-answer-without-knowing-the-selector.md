# A signed public answer without knowing the selector

December 15, 2026. Family 947, BIAS, r1855. On the original binary history law there is a uniform reader with positive signed correlation if an inverse-polynomial fraction of the words have the following property. Multiplying by a suitable low-degree polynomial exposes an affine space through that word, with at most polynomially more points than the number of actual words. The reader receives **none** of those polynomials, spaces, words or counts. Different words can use different spaces. The proof below specifies exactly what “exposes” requires. The condition can fail even on unique inputs.

## Public interface and comparison

Grant [the layout and mass bounds](one-witness-from-the-average-over-forced-histories.md#one-activated-input). For a proper ternary source on $`n\ge3`$ bits write $M$ for its number of satisfying words. Use

```math
 q=2^{\lceil\log_2(n+2)\rceil},\quad
 t=\max(3,\lceil\log_2(n+1)\rceil^2-1),\quad
 E(x)=(1,x,x^3,\ldots,x^{2t-1}).
```

The powers use the specified binary field. The degree is the next power of two at least $n$, with degree three at $`n=3`$. The first two history integers $`u,v`$ are uniform below $q$. Activate $`m=u`$ of the $`q-1`$ uniform affine rows if $`v\ge4`$, otherwise zero. A survivor satisfies the source and sets every activated row to zero. The uniform mask $h$ and fair bit $z$ ask for

```math
 b=z+h\cdot E(x) \pmod 2 .
```

All history fields are independent. Write $G$ for a nonempty bucket with just one possible answer. Every width has mass at least $`1/(2q)`$. For $`M\gt0`$ we have $`3/(32q)\le\Pr(G)\le18/q`$.

The [reader](../experiments/reading_a_surviving_bit_by_splitting_public_multiplication_maps.py) takes $n$ and the two public signed offset lists. At the prescribed layout it reads the prefix through both primes and finds the active signed clauses on original positions by comparing with the disabled offsets. It regenerates the Boolean body and compares both trials in full. The trial with a duplicated marker fails that check. This is the public sparse presentation with fixed defaults. There is no oracle for membership, forcing or correctness. Charge generation of the layout, parsing, elimination, reconstruction and evaluation of the chosen signed trial. They all take polynomial time on every history for fixed degree limits. At most one fresh fair bit is required. No new untyped matrix recovery is used.

The closest computational-algebra comparison I used is [Mourrain, Telen and Van Barel, Theorems 4 and 5](https://arxiv.org/pdf/1803.07974#page=4) on normal forms for polynomial systems and multiplication matrices. Here it would be costly to require the entire quotient to stabilize. The source can have exponentially many points. The test uses maps **between different degree spaces**, and only needs a single retained direction giving a checked point. It uses no commutation or invertibility assumption on a family of square pencils. The [old cross calculation](which-word-survives-the-mixed-public-hash.md#why-the-old-joint-binary-hash-differs) charges a distinguished point and treats the mixed law separately. On the binary law the reader below can succeed with the distinguished point entirely excluded.

## The spaces to split

Fix constants $`D\ge3`$ and $`0\le k\lt D`$. Use ordinary binary polynomial calculus in the following convention. Reduce squares by Boolean multilinearization. Start from the product of the falsifying indicators for each clause, and any added binary polynomial equations, written with right side zero. Close their span under multiplication by a variable **from degree at most** $`D-1`$. This charges the degree before the new multiplication is simplified. Any cancellation giving a lower-degree element makes it available again. Denote the resulting relation space by $`C_D`$. Eliminate in monomial order by degree with highest pivots first. The rows with pivots of degree at most $`D-1`$ span all eligible multipliers. Queuing their variable multiples on insertion computes the closure.

At this single cap take $`A_j`$ to be the image of the polynomials of degree at most $j$ in the quotient by $`C_D`$. For the calculation include the active hash rows but leave the answer open. With $`J:A_k\hookrightarrow A_{k+1}`$ the inclusion, multiplication by name $`x_i`$ gives a well-defined map $`T_i:A_k\to A_{k+1}`$ by the closure rule.

Start at $`A_k`$. On a current subspace $U$ append bit zero or one by passing to

```math
 U\cap\ker T_i,\qquad U\cap\ker(T_i-J).
```

Drop zero spaces. The two children intersect trivially by injectivity of $J$, so the sum of the dimensions never increases, even when spaces from unrelated parents are counted separately. A round therefore has at most $`\sum_{j=0}^k\binom nj`$ live prefixes. After processing all bits verify each remaining label as a literal word against the source and the activated rows. On any success use the first such word, compute the mask answer and verify its full signed completion. Otherwise toss the fresh fair coin. This handles a flexible bucket without a consistency requirement on its answers. On a dead bucket it always tosses. On forcing it never makes a wrong claim with a receipt and the misses contribute zero in expectation. The success event with a receipt is independent of the polarity.

## The sufficient condition

For at least $`\alpha M`$ words $w$ suppose that, **before hashing**, there is a polynomial $p$ of degree at most $k$ and a binary affine space $L$ through $w$ such that

```math
 p(w)=1,\qquad
 \dim L\le \log_2 M+c\log_2 n,\qquad
 p\ell\in C_D(F)\ \text{for every affine equation }\ell\text{ vanishing on }L.
```

Here $`c\ge0`$ is fixed. There is no requirement for $p$ to single out $w$ on the source, or for every point of $L$ to satisfy it. At the width

```math
 m_*=\min(q-1,\lceil\log_2 M+c\log_2 n\rceil+2)
```

a specified such word survives with probability $`2^{-m_*}`$. Conditional on survival the linear parts are still independent uniform, since the constants were independent fair. With the second choice of width the chance of any other surviving word is at most $`1/4`$ by the union bound. So is the chance of a nonzero vector in the direction of $L$ annihilated by the rows. If the cap $`q-1`$ binds, the linear parts are jointly injective on the entire cube except with probability at most $`2^{n-(q-1)}\le1/2`$. Thus with conditional probability at least half, $w$ is the only survivor and the rows are injective on $L$.

On this event the equations of $L$ and the rows span every affine equation vanishing at $w$. The products of $p$ with the rows are available since $`k+1\le D`$. Hence every $`p(x_i+w_i)`$ vanishes in $`A_{k+1}`$. Evaluation at $w$ witnesses that $p$ remains nonzero in $`A_k`$. Its direction survives the whole sequence of splits. The good singleton events are disjoint, $`M2^{-m_*}\ge1/(8n^c)`$, and a singleton forces every mask. If the returned bit is $a$, the guarantee is

```math
 \mathbb E[(-1)^{a+b}\mid G]\ge
 \frac{\alpha}{16n^c}\cdot\frac{1}{2q}\cdot\frac{q}{18}
 =\frac{\alpha}{576n^c}.
```

The selected width appears only in the analysis. Either forced sign alone has the same bound. Conditional and unconditional costs have the same polynomial upper bound. The splitting calculation works unchanged if the useful direction has a much higher-degree derivation than its final representative, provided the derivation stays inside the chosen cap.

## Two positive families

**Translated crosses.** Take $f$ bit positions $x$ and $l$ exactly-one triples in arbitrary signed polarities. Require that $x$ equals a prescribed string $u$ or that all the triples equal a prescribed choice $v$. This is the proper [cross encoding](which-word-survives-the-mixed-public-hash.md#the-signed-input-and-the-reader). On the arm where the triples equal $v$ and $`x\ne u`$, choose a differing position $i$. The polynomial $`p=x_i+u_i`$ times the missing indicator of each chosen letter is available at degree three by adding the two padded binary violations. To eliminate a different letter multiply that relation by the other letter and the at-most-one violation by $p$, then add. Thus $p$ exposes an affine space of dimension $f$. Here $`M=2^f+3^l-1`$. At $`f=\lceil l\log_2 3\rceil`$ the useful fraction is bounded below by a positive constant. This gives constant correlation on the binary law even though the center's own exposure conditional on forcing is $`\Theta(1/M)`$. No trit hash was used.

**Selecting by a parity.** Take $f$ bits $x$, $r$ further bits $y$ and $`w_{ij}=x_i y_j`$. For each column $j$ require $`H w_{\cdot j}=0`$, with $H$ of full row rank $r$. Use independent prefix names for the parity chains and the usual proper ternary truth tables, padding shorter relations in both signs. Sign changes of arbitrary names just translate the calculations. All extensions are deterministic. The solutions are the union of $`y=0`$ and $`x\in\ker H`$, so $`M=2^{f+1}-2^{f-r}`$. For $`y=0`$ and $`Hx\ne0`$, use $`p=a\cdot x`$ with a row $a$ of $H$ nonzero on $x$. This applies to at least a third of all words when $`r\ge1`$.

In each multiplication table the two padded implications give $`w_{ij}x_i=w_{ij}y_j=w_{ij}`$. Multiply once and use the opposite implication to get the product equation at degree three. Each parity table gives its linear equation by adding the forbidden indicators. Addition along the prefixes and substitution of the products give $`p y_j=0`$. Multiplying by $`x_i`$ and substituting back gives $`p w_{ij}=0`$. The prefix equations now eliminate every prefix name after multiplication by $p$. Again $`D=3,k=1,c=0`$ suffice.

A search for a literal that certifies membership of this arm loses a premise. Let $d$ be the least nonzero weight in the row span of $H$. Fix fewer than $`\min(d,r)`$ individual names of a word on the arm. The pinned $x$ positions extend to a point of $`\ker H`$, since failure of surjectivity on those positions would give a nonzero dual word supported there. Some column $j$ has no pins on its $y$, product or prefix names. Set $`y_j=1`$ and keep the remaining columns zero. This is another genuine completion outside the arm. For instance at $`r=\lfloor f/4\rfloor`$, matrices with $`d\ge f/10`$ exist for large $f$ by a union bound over nonzero row combinations of a uniform matrix and the binomial tail. A specialized parser might of course recognize this source. The reader uses neither its partition nor its checks.

## Checks and remaining burden

The [replay](../experiments/check_a_signed_answer_without_the_selecting_polynomial.py) checks all $`12\,288`$ ordered two-row cases on the small crosses, including constants and repeats. At full cap it verifies every survivor there. The degree-one directions retain the designated noncentral binary word in the $`2\,304`$ checked cases where it is present and the rows distinguish its binary arm. At ten source positions the two signed offsets describe a body with $`17\,845`$ Boolean names. A seven-survivor bucket excludes the center and leaves cumulative dimensions $`(1,5,7,7)`$ at cap three. The receiver using the map from dimension five to dimension seven recovers precisely the single noncentral word on the binary arm, label $`546`$ or $`519`$ in the two signings. The signed tests include both forced answers, flexible answers, a dead prefix and an empty source.

On the parity family with four initial bits and one check the signed marker tests pass, and $`124`$ of $`400`$ sampled six-row systems have a survivor. All $`124`$ give receipts. The sufficient rank-and-selector check alone covers $`44`$. With six initial bits and three checks the separate source-space test uses $`33`$ names and $`150`$ clauses. Four points remain on the other arm, while the sole returned label is the fifth point, word one. This last test omits the public gate expansion. The [Lean file](../lean/PublicBitSubspaces.lean) checks the dimension bound in `split` for arbitrary linear maps with injective inclusion. The reader correctness and probability calculations are mathematical arguments.

```sh
python3 -B experiments/check_a_signed_answer_without_the_selecting_polynomial.py
```

The required universal coverage does not follow. A [product of false switches](when-both-public-trials-have-the-same-ranks.md) prevents even the existence of a surviving direction at these caps. This rules out extending this particular reader by merely choosing a bigger constant cap. A polynomial-time reader using other public information is still open.
