# When renaming only the old clauses recovers the word

December 17, 2026. BIAS, family 947, r1882.

**With the measurement rows, later clauses and physical positions all held fixed, there are two possible outputs.** One is the verified old word. The other is an explicit law on the same printed variables that achieves the reader's promised floor, less any prescribed inverse-polynomial tolerance, simultaneously at **every valid measured address**. Its success at a given address is independent of the old word giving it.

The hypothesis is a polynomial-time reader achieving the floor on the promised inputs in an orbit of old-clause renamings and sign changes. This is a conditional conversion. We have no such reader beyond the known bounds. We can test a reader making actual use of a moving old position this way without an oracle for that position. There is no need even to identify the high field basis or learn the coefficients of the measurements.

## Fixed data and conclusion

Use [the ordinary signed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$, with the ordinary full prefix wiring and separate raw positions, as in [the physical erasure procedure](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). Let $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ be the old length, and $`t=26k`$ the number of measured address bits. Keep the arity and all signed clauses except the proper ternaries of the original unique old formula. In particular the gates measuring its word are never changed. We call this the fixed part. The unknown old word in the physical order and polarities is $`X\in\{0,1\}^n`$.

We assume the following conditions on this fixed part. Their probability on the specified random generator is checked below.

* Old positions can be identified by the cited chain test. The old measurements have full aggregate rank, and the erased projection onto the old coordinates has codimension $t$. All its keys give the two representatives by the cited propagation and verification.
* Every key with a full-weight diagonal change gives a promised pair when used as the measured key of a unique old formula. In particular the two latent endpoints are nonzero there. There is at least one such key. Any extra public-class hypotheses in the reader guarantee must also apply on the orbit where used.
* The packet test below passes for every correction support of size at most $h$, where $h$ is fixed.

The reader may do arbitrary uniform polynomial computation on the whole signed print and its coins and return a parity with a Boolean correction on at most $h$ positions. It has a polynomial cap even outside the promise. Use a default parity on timeouts and malformed answers. Suppose the success probability of the reader on the two actual words is at least $`\tau\in[0,1]`$ for every promised old-clause renaming and complementation of this input. Use one known rational floor for these calls. A guarantee only on the original signing would not suffice.

For $`0\lt\varepsilon\le1`$ with polynomially bounded reciprocal, there is a uniform polynomial-time randomized procedure, given the reader and its clock, with these properties.

1. With probability at least $`1-2^{-k}`$ it returns a verified old word or the simultaneous law above. Its other output can be failure. The procedure gets the numbered signed input, $`\tau`$ and $`\varepsilon`$. It does not get the generating layout or a genuine key.
2. The returned law is a polynomial list with rational probabilities, supports of size at most $h$ and a direct table check of separation at least $`\tau-\varepsilon`$. With ordinary fair coins one can round the distribution within the stated tolerance. Its corrections use only positions invariant under old displacements, defined below. The law applies even if any other old formula is put on the same positions and gives a unique word at a valid key. It can depend on the input used in finding it.
3. Let $G$ be the value of the best mixture of **all** invariant corrected cuts on the fixed part against the worst valid key. It is defined without a bound on the computation of that mixture. If $`G\lt\tau-\varepsilon`$, the procedure recovers $X$ with probability at least $`1-2^{-k}`$. It need not know $G$ or test this strict inequality.

This gives a trigger using a pointwise value of a game. For example suppose a uniform reader has the stated floor and random generated fixed parts meet these conditions and the strict inequality with inverse-polynomial probability for all large sizes for every unique source. Then $`\mathrm{NP}=\mathrm{RP}`$. Generate and try, verifying old assignments after reversing the known old signing. The unconditional mass of these fixed parts is what matters. With independent uniform complements in the old clauses, the true key is uniform. For use only on promised initial prints one can require the valid fraction bounded below, as it is with high probability under the generator. In fact the argument only needs the reprinted calls at valid keys to be promised. Isolation, unique extensions and padding to $n$ as in the [original search reduction](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) apply. Negative inputs cannot yield a verified witness. A single exceptional fixed part with no efficient supply would not justify this class conclusion.

**Comparison.** The [earlier pilot test](charging-a-correction-against-the-same-printed-parity.md#which-hidden-value-survives-all-the-addresses) allows extra constraints on the simultaneous hidden marginals and averages over fresh generators. The [one-challenge transfer](recovering-the-old-word-from-shifted-address-pairs.md) varies actual measurement rows. The [fresh diagonal optimum](a-polynomial-choice-at-the-best-fresh-address-score.md) controls an average over addresses. Here no clause outside the old formula moves. The pilot test pays for the more generous best correction **per observed tape**, but if the test fails to supply a signal it actually returns the common physical law. The permutation step rests on the usual [Goldreich–Levin method](https://crypto.stanford.edu/pbc/notes/crypto/hardcore.html), with a weight-slice calculation and a direct decoder given below. No priority claim.

## Learning the alternatives from the erased clauses

Identify the old names, in increasing physical order. Exactly the original old clauses have all three variables in this set. Erase them temporarily. Compute the binary homogeneous displacement space $K$ by imposing the homogeneous equations of each affine local table and fixing every essential position of the other tables. Every such translation preserves every solution of the erased system. Let $Q$ have as rows a basis of the annihilator of the projection of $K$ on the old names. It can be computed by elimination. The key of an arbitrary old setting $Y$ is $`QY`$. The origin and the basis can differ from those used in the generator.

Every change of the old setting preserving all measured aggregates has a canonical extension in $K$. Move its private prefixes, partial sums and their copies by their induced displacements. Keep all later readings unchanged. Thus under the rank assumptions $Q$ has exactly the aggregate row space. Use an arbitrary linear section of the projection of $K$. For each key $a$ select one old representative $`Y_a`$ and find both corresponding words $`W_a^0,W_a^1`$. For any $Y$ with this key we can transfer these words by the displacement of $`Y+Y_a`$ from the section. The order of the words is immaterial. Use the [incidence test](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses) to recognize the diagonal cells. The keys with change of weight $`2k`$ there are the valid set $V$. The tested tables have $`2^t=m^{26}`$ entries. The parity difference on the two words is fixed at each key, for **every** parity, since a displacement is added to both words.

A site is invariant if its coordinate on $K$ is zero. For our fixed parts the section agrees on readings with the canonical extension. Indeed, a displacement fixing all old positions would have to fix both words at every key or exchange the two at every key. A nonzero displacement cannot fix either word. An exchange at every key is impossible since at least two diagonal changes differ. This follows already from the distinct high vectors in the promise. Thus the projection of $K$ has zero kernel as a map from $K$. In particular the measured aggregate outputs are invariant.

### The packet test

For each packet $J$ of $`j\le h`$ physical positions compute a $`j\times n`$ matrix $`U_J`$ agreeing with the packet motion on $`\ker Q`$. All extensions of each row differ by a row combination of $Q$. Enumerate these $`2^{tj}`$ choices. Require the following two tests together.

* There are expressions $`C_i`$ for $`i\in J`$, each a constant or one invariant physical position with optional complement, such that for every key and both representatives
```math
           W_{a,i}^{d}= C_i(W_a^d)+(U_J Y_a)_i ,
                     \qquad d\in\{0,1\}.                            \qquad (1)
```
Here and below the reading equations are binary. Compare the actual pairs of columns for these tests.
* For every $`\lambda\in\{0,1\}^t\setminus\{0\}`$ and $`\beta\in\{0,1\}^j`$, the binary mask
```math
                M=Q^{\mathsf T}\lambda+U_J^{\mathsf T}\beta
```
has weight $w$ with $`|w-n/2|\le C_h\sqrt{nk}`$ for a sufficiently large fixed integer $`C_h`$. A squared integer test suffices.

Pick one passing choice per packet before generating any trials. By the displacement property (1) now holds on the words at every $Y$ with $`U_J Y`$ in place of $`U_JY_a`$. A cut $A$ on this packet has at most $`2^j`$ public variants. Index them by $`u\in\{0,1\}^j`$. Keep the original parity, substituting $`C_i+u_i`$ in its correction table. Repeated names and constants can be folded into a Boolean function. Thus every variant really is an allowed cut. Write $`s_A(a,u)`$ for its separation at key $a$. In particular
```math
                s_A(QY,U_JY)
```
is the separation of the **original** cut at the words determined by $Y$. Each fixed $u$ gives one variant over the entire table, even for an aggregation prefix whose true reading varies across keys.

### Availability

For the random generator with the cited wiring, the old-name test and full aggregate rank hold except with probability tending to zero, with the bounds of the erasure procedure. The high and low tests and promised core may be taken as in the original generator. At a fixed measured address an initial latent vector is uniform independently of the toggle. Thus the chance of any zero endpoint among the $`2^t`$ entries is at most $`2^{t+1-d}`$, where here $d$ is the latent dimension.

For clarity, codimension $t$ also follows with high probability. At every root there are at least $k$ occupied groups except on the small failure event of the [high-list check](charging-a-correction-against-the-same-printed-parity.md#which-hidden-value-survives-all-the-addresses). At two distinct measured addresses the low labels are independent conditional on the high data. In each occupied group of the second list, expose all but one label there. The missing label has at most one value that could give the same binary toggle as in the first list. Hence the probability of a collision is at most $`L^{-k}`$, with $`L=\Theta(k)`$ the group size. A union bound over $`2^{2t}`$ suffices. A displacement connecting different aggregate values would have to preserve the whole change vector, contrary to this event. This also proves the needed absence of any extra identifications on the erased table. These checks apply to all the keys, regardless of whether they give a promised reprint.

To see why a packet passes, use the original measured bits for the existence argument. In each bit reserve one raw chain whose internal sites, exit and copies have no private tap in the packet. There are $`s+2`$ choices before exclusions, more than $h$ eventually. Use the following extensions.

* Old slots, private prefixes, raw exits and copies use their actual linear parts in $Y$, leaving constants including polarities.
* A partial aggregate containing its reserved exit can instead use the full aggregate bit plus an affine function of just the omitted raw rows, with the known marker convention. Use the linear part of that affine function in $`U_J`$. For a partial aggregate without the reserved exit use just its own linear part. The residual is a constant or the physical full aggregate up to sign.
* Use zero for every other motion, with its own invariant position as the expression.

These choices satisfy (1). No selected linear part in $`U_J`$ uses a reserved coefficient row. Every nonzero combination of aggregate rows uses one entire reserved independent uniform row. Thus each fixed mask in the weight test is uniform on the old coordinates. This assertion is made for predetermined physical types, reservations, combinations and packet choices in the wiring before the draw. It needs no independence of the **selected** packet from the print. There are at most $`2^{O_h(k)}`$ tests for a predetermined reservation convention, since all counts of names are polynomial in $m$. The union bound with the binomial tail $`2\exp(-2C_h^2k)`$ proves the claim. Changing the basis for $Q$ just permutes the combinations. The procedure need not recover the reserved rows themselves.

## The two outputs

Use independent uniform permutations $`\pi`$ of the $n$ old slots and uniform binary shifts $b$. Replace each old name in the old clauses by its new name with the corresponding complement. Leave all occurrences in every other clause alone. With $`(\pi X)_i=X_{\pi^{-1}i}`$ the new old word is
```math
                      Y=\pi X+b .
```
This uses the actual old clauses, without looking up $X$. It merely changes which old word the fixed measurement gates see. Independently run the reader on each such print. The remaining computation can make additional independent calls using new permutations, shifts and tapes. All the key and packet tables were built before any calls. In particular they do not change with $`\pi`$.

Use $l$ pilot calls, producing the ordered list of cuts $`A_i`$. Solve the rational linear program
```math
           \rho=\max_{p_i}\min_{a\in V}
                 \frac1l\sum_{i=1}^l\sum_u p_i(u)s_{A_i}(a,u),
```
where each $`p_i`$ is a probability vector on the variants for that one observed cut. We retain the weight $`1/l`$ of each tape. If $`\rho\ge\tau-\varepsilon/2`$, take those actual variants with the specified weights. This gives the first kind of law claimed, with enough room to round. It works at every key of $V$ by the table test.

Otherwise take a dual probability vector $w$ on $V$ and put zero weight on the other keys. Finite minimax or linear programming duality gives
```math
             \frac1l\sum_i\max_u\sum_a w_a s_{A_i}(a,u)
                              \lt\tau-\varepsilon/2 .
```
The analogous population upper bound is at most $`\tau-\varepsilon/4`$ except with probability exponentially small in $k$. Indeed each summand is in $`[0,1]`$ and is one-Lipschitz in the sum of absolute weight differences. Round the simplex to a grid of denominator $`\lceil 64|V|/\varepsilon\rceil`$ by rounding down and distributing the remaining units. The distance is at most $`\varepsilon/32`$. There are at most $`(2+\lceil 64|V|/\varepsilon\rceil)^{|V|}`$ grid points. Hoeffding's inequality at $`\varepsilon/8`$ and a union bound suffice with
```math
         l=O\left(\varepsilon^{-2}
                    (k+|V|\log(2|V|/\varepsilon))\right)
```
at a sufficiently large constant. This uniform event covers the choice of the dual weights **after** seeing the pilot.

Now fix the pilot. In a fresh call write $A$ for the observed cut, $J$ for its packet. For a key and a possible bit string use
```math
                     f_A(a,u)=2^t w_a(s_A(a,u)-\tau).
```
On each fixed reprint at a key of positive weight the reader's success probability is at least $`\tau`$. Hence $`\mathbb E f_A(QY,U_J Y)\ge0`$. On every other key the true term is zero. For an independent uniform key $Z$, the population bound gives
```math
            \mathbb E f_A(Z,U_JY)\le -\varepsilon/4 .
```
Indeed even the best constant choice of $u$ per observed tape was allowed. Subtract the two expectations. No denominator involves the chance that the original word has a specific key. Zero weight is used also on failed calls outside the valid set, regardless of what the capped reader returned there.

## Retaining one component on a slice

Use the normalized Walsh expansion on the $`t+j`$ inputs of $`f_A`$. Every coefficient
```math
       c_A(\lambda,\beta)
          =2^{-j}\sum_{a,u}w_a (s_A(a,u)-\tau)
                         (-1)^{\lambda\cdot a+\beta\cdot u}
```
has magnitude at most one. The independent key removes precisely the terms with $`\lambda=0`$ in the difference of expectations. For some packet $`J_0`$ and indices $`\lambda\ne0,\beta`$ there is therefore a contribution
```math
 \mathbb E_{\pi,b,A}\,1_{J=J_0}\,c_A(\lambda,\beta)
                    (-1)^{M\cdot(\pi X+b)}
                 \ \ge\ \frac{\varepsilon}{4H},                  \qquad (2)
```
where $`M=Q^{\mathsf T}\lambda+U_{J_0}^{\mathsf T}\beta`$ and $H$ counts all packet and index triples, polynomial for fixed $h$. Use a fixed ordering of each packet. No index need be predicted in advance. A packet mismatch contributes zero.

Try every triple. For a uniform binary challenge $P$ on the $n$ old names give zero unless $`|P|=|M|`$. At equality choose a uniform permutation satisfying $`\pi^{-1} M=P`$ by uniformly matching the ones and the zeros separately. Draw fresh $b$ and a fresh reader tape on this actual renaming. Give the bounded rational answer
```math
             1_{J=J_0}\, c_A(\lambda,\beta)\,(-1)^{M\cdot b}.
```
Its mean product with $`(-1)^{P\cdot X}`$ is precisely the expression in (2) times $`2^{-n}\binom n{|M|}`$. Indeed conditionally on the weight the challenge is uniform on its slice, and every image has the same number $`|M|!(n-|M|)!`$ of permutations. The reader may react to the entire permutation and shift. There is no claim that it only sees a slice point.

The slice mass is inverse polynomial. The central atom is at least $`1/(n+1)`$. In the range of the weight test each successive ratio toward an endpoint is at least $`1-O_h(\sqrt{k/n})`$. There are $`O_h(\sqrt{nk})`$ factors, so the total loss is at most $`\exp(O_h(k))`$. The price of using a different old length from $m$ is included here.

For completeness take any known inverse-polynomial lower bound $`\eta`$ on the correlation for the good triple. Let $g$ denote the mean response at each challenge. For a proposed prefix $p$ of a frequency, the sum of squares of its Walsh coefficients over all suffixes equals
```math
       \mathbb E_{u,v,z} g(u,z)g(v,z)(-1)^{p\cdot (u+v)}.
```
This follows by summing the suffix characters, forcing the same challenge suffix. Use independent response coins in the two calls, even at identical arguments. Estimate by independent bounded samples to additive error $`\eta^2/4`$. Keep prefixes scoring at least $`\eta^2/2`$. On good estimates the desired path survives. At each level at most $`4/\eta^2`$ prefixes survive by Parseval. Cap the list and probe count accordingly. With fresh samples at each node, a union bound over the polynomially many attempted estimates gives total failure as small as $`2^{-k-3}`$. Verify all complete candidates on the actual old clauses. With the verified word one can propagate and verify both full words too.

All planning parameters have polynomial bit cost. The same caps apply on malformed prints, setting a default or reporting failure. To implement the uniform permutations with fair bits and a strict clock, reject out-of-range binary choices for each of the elementary uniform indices only up to a polynomial cap, then report failure. The union probability of hitting any such cap can be made below $`2^{-k-3}`$. Allocate the same failure budget to pilot estimation. There is no repeated sampling until a reprint is promised.

[OldSlice.undo, fold, dual and witness](../lean/ChoosingASliceOfOldClauseRenamings.lean) check sign transport, summation with a constant fibre size, the gap after the dual estimate and retaining one component. Lean 4.19 at trust zero used only standard axioms. The displacement, availability, pilot and decoder arguments here are written mathematics.

## A direct test on the numbered clauses

Run [the signed test](../experiments/recovering_the_old_word_by_renaming_only_its_clauses.py) with Python 3.13. We use the old instance of [the earlier full-cube check](../experiments/a_full_old_cube_before_the_genuine_quadratic_score.py), then seed $`713`$ for the private measurements, $`400`$ for the walk and $`847`$ for signing and shuffling. This is a reduced control. The old word can already be found because these particular old clauses have an odd number of true literals in the planted assignment and their incidence matrix has full column rank. A separate binary search checked that there is exactly one satisfying assignment. We use this special reader to test the conversion.

The arity is $`1\,236\,892`$, with $`5\,118\,749`$ clauses. Public incidence and erasure recover $`37`$ old names and $`222`$ old rows. The quotient has dimension five. We propagated both endpoints at all $`32`$ keys and checked all unchanged clauses. The physical displacement on the kernel was checked against every retained table. The $`31`$ nonzero key masks have weights from $`11`$ to $`26`$. In the two-tap test, position $`2055`$ moves. Its value is the invariant position $`1230795`$ plus a parity on the old word of mask $`120523081426`$ in increasing order. This expression was found by testing lifts, with every nonzero key combination shifted by that parity having weight between $9$ and $`28`$.

Use a uniform diagonal mask and a uniform one of eight diagonal positions. Denote the parity difference of the mask by $`r(a)`$, the selected loop toggle by $`D(a)`$, and the moving reading by $u$. Compute $`z=u+r(a)`$ on the new true word using the reader just described. Return the mask with the correction
```math
                      (1+u+z)\,\text{loop}.
```
It wins whenever the selected loop changes. Otherwise it wins with probability one half. Exactly four loops change, so the floor is $`3/4`$ on all reprints. In the dual calculation use uniform key weights. With $`w(a)`$ now denoting the invariant site, the two variants have separation bits $`r(a)+(w(a)+i)D(a)`$ for $`i=0,1`$, up to swapping their names. Taking the better mean per tape and averaging over the $`2048`$ choices gives $`1225/2048`$. This bounds the game retaining the tape weights and these variants. It is not a bound on the full game $G$.

The test finds loop $`897681`$, key mask $9$ and a combined old mask of weight $`20`$. The weighted character sum on changing-loop keys is $`28/32`$. For the orientation bit $z$ the signed average on the full key table, after removing the hidden linear part and the specified key character, is $`24/32`$. Dropping the invariant shift would predict $`8/32`$. The weight-slice mass is $`7952684355/68719476736`$. For this diagnostic the full sum over $`64`$ key and hidden shifts gives a clean answer at each slice point. Query the base mask and $`36`$ swaps joining its inside to its outside in a tree. This recovers the bits up to complementation. Among those two words just $`110402911947`$ verifies in physical order. The test actually renames the $`222`$ rows on each of the $`2368`$ calls and checks the old assignment. The erased table and the verified displacement supply the extension to all unchanged rows. Both original full words pass a direct check.

The alternative is real here too. [The three-site choice](a-polynomial-choice-at-the-best-fresh-address-score.md#finite-distinction) at $`236706,258033,348630`$ already separates all keys. Adding the product of a loop with the difference of the moving and fixed readings and a compensating bit has a single good variant at every key when the bit cancels that difference. The program checks both orientations and their wrong alternatives. Thus this finite print would be a misleading obstruction to a general law. No claim about all readers follows from the failure of a particular set of pilot variants.

Both files passed from a clean archive of `64b46b0ca`. The finite calculation uses exact enumeration of its small choices and a noiseless swap decoder in the stated test. It supplies no performance estimate for general noisy recovery.
