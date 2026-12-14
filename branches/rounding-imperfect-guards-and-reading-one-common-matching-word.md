# Rounding imperfect guards and reading one common matching word

On the plain guarded SAT matching source, the minimum number of alias disagreements on **one matching** displaying the two old dense bits $(1,0)$ is
```math
                          \min\{\mathop{\mathrm{OPT}}\nolimits(F),2\}.
 \qquad (1)
```
Here $`\mathop{\mathrm{OPT}}\nolimits(F)`$ counts unsatisfied clauses in the best Boolean assignment to the original proper 3-CNF. This holds for arbitrary occurrence degrees. At one allowed disagreement, minimizing the two readings separately gives $(0,0)$ on every input. A single width-two trit query recovers the common-word test on both complete numerical printers. [Guarded construction](dense-physical-gibbs-checks-on-signed-matching-sources.md) · [Earlier local path and exact activation](temporary-alias-disagreements-on-the-guarded-matching-source.md)

There is also a polynomial decoder for **every** received split matching. The number of inactive clause guards and a weighted count of local alias disagreements upper-bound the actual clause loss of its returned original word. Minimizing this cost gives exactly $`\mathop{\mathrm{OPT}}\nolimits(F)`$. At activity $`2^{-256}`$, the resulting positive binary–ternary Gibbs law returns a word passing the strict $3m/32$ verifier on YES with probability at least $`1-2^{1-7m}`$. Acquisition of this law, or of a sufficiently accurate mean of its local indicators, remains the additional computational requirement. [Decoder, budget printer and couplings](../experiments/rounding_partly_active_guarded_matchings.py) · [Independent controls](../experiments/check_rounding_partly_active_guarded_matchings.py)

## An old word from a single imperfect matching

The input is the original signed formula on $n$ used variables with $`m\ge1`$ proper rows, its deterministic indexed compiler and a perfect matching of its split graph. The compiler records the occurrence names. The procedure checks the edge set and returns the assignment and the indices of its failed original clauses. This use of the compiler map applies directly inside the reduction from SAT. Recognition after arbitrary anonymous reindexing would require recovering the map.

Each parent signed exact-one packet contributes an independent $`K_4`$ choice. Each parent name used in three packets contributes a binary six-cycle. Let $u$ be the projected parent word, using the cycle value at each repeated name and the unique occurrence at each singleton. A true literal in a packet is the selected one of its three positions. Let $`J_p`$ count differences between the raw values at its local ports and their projected parent values. Then $`J=\sum_p J_p`$ is exactly the Hamming weight of the alias-disagreement vector. Whenever a projected parent packet fails, $`J_p\ge1`$.

For original variable $i$, let $`d_i`$ be its number of original clause occurrences, including repeated rows. Read its majority over these $`d_i`$ occurrence copies, omitting its additional variable-check copy. Choose zero on ties. Let $V$ count the actual failures of this one Boolean word. Let $B$ count the zeros among the $m$ guard copies at the clause selection checks. Give every parent packet weight $`w_p=1`$, except the occurrence-wire packets for $i$, which get $`w_p=\max(1,\lfloor d_i/2\rfloor)`$. With $`\Delta=\max_i d_i`$ and $`\kappa=\max(1,\lfloor\Delta/2\rfloor)`$, every split matching satisfies
```math
                 V\le E:=B+\sum_p w_p J_p\le B+\kappa J .
 \qquad (2)
```

To prove the first inequality, consider a clause whose guard copy is one. If its five logical packets and its private selection and partial-sum wires all hold at the projected values, it has at least one true literal at its own occurrence values. Indeed the two selection checks choose one of three positions, and its implication check requires the chosen literal to be true. A satisfied private wire has all copies equal since its directed checks imply $`a\le b`$ around a cycle. The private checks for different clauses are disjoint. Thus at most $B$ clauses are lost by inactivity, and each additional failure before majority rounding can be charged to a different clause-private packet with $`J_p\ge1`$.

Rounding can change at most $`\lfloor d_i/2\rfloor`$ occurrences of a mixed variable. Its directed wire has a descent $a=1,b=0$, so its packet $`E(a,\neg b,z)`$ fails at either helper value in the projection. This packet is separate from all clause-private charges. Variables with unanimous clause occurrences incur no rounding changes. The computed assignment can then be rescored on the signed input.

Conversely, take any Boolean assignment $x$. Put every guard at one, use consistent variable copies, and select one true position in each satisfied clause. In a failed clause select any position. Set its implication slack to zero, with the other slacks given by literal truth minus selection. Only the selected false implication has projected truth count two. Both true positions are repeated-site ports. Select one in the split packet and pay one discrepancy at the other. All wire helpers stay zero, $B=0$, and all discrepancies have weight one. This gives a genuine split matching with $J=E=V(x)$, from which the majority decoder returns $x$. Equation (2) therefore preserves the exact optimum in both directions. If requested one may pin all the clause guard bits at one in that optimization.

## The occurrence factor is sharp on connected strong NO instances

For each of $k$ private triples $`(a_j,b_j,c_j)`$ print
```math
                    (x,a_j,b_j),\qquad(\neg x,a_j,b_j).
```
For every nonzero pair value of $`(a_j,b_j)`$, print the two proper clauses forbidding that value with the two opposite signs of $`c_j`$. If the pair is zero, one of the first two rows fails. At any other pair value exactly one of its six remaining rows fails. Consequently **every old word loses exactly $k$ of $8k$ clauses**. The instance is connected through $x$. Print all positive central demands before the negative ones.

Put every clause guard at one. At $`x`$'s variable check and its $k$ positive demands use one. At its $k$ negative demands use zero. Use zero on the private old variables. Every clause now has a true occurrence to select. The single cyclic ascent of the central wire uses a helper one. Its sole descent is repaired by one outer alias discrepancy. This is a full split matching with $B=0,J=1,E=k$. At $`k\ge4`$, $`\Delta=2k`$ and $`k=\lfloor\Delta/2\rfloor`$. Thus the coefficient in (2) is attained even at the maximally flat loss fraction $1/8$.

For a growing bounded-degree family join $b$ such cells by identifying one private $c$ from neighboring cells, using different left and right pairs within every intermediate cell. Each local all-word identity persists and the graph of the old clauses stays connected. For $k=8$ the maximum old degree is 16. The sum over the $b$ mixed central wires gives $B=0,J=b$, whereas every old assignment has $8b$ failures in $m=64b$ rows. The number of old names is $3kb+1$.

## What the two dense bits jointly prove

Write $`A=1\oplus(\sum z\bmod 2)`$ for the first old dense bit, with $z$ over all inner occurrence-wire helpers. The second bit is $`A\oplus h_*`$ where $`h_*`$ is the first variable-check guard. The added zero leaves in the public dense marking stay zero on every split matching.

There is an integer conservation law for the helper count. On a wire packet let $a,b$ be the projected consecutive copies and $`e_L,e_R`$ their two local disagreement bits. The helper is a singleton and its actual value satisfies
```math
                (a\oplus e_L)+z=(b\oplus e_R).
```
Sum this equality around every wire. The projected differences telescope. Each remaining signed contribution has magnitude its disagreement bit and the same parity. If $`J_{\rm wire}`$ counts all disagreements in these packets, then
```math
              0\le\sum z\le J_{\rm wire},\qquad
              \sum z\equiv J_{\rm wire}\pmod2.
 \qquad (3)
```
At $`J\le1`$, the first bit one forces $`J_{\rm wire}=0`$. All copies on every wire are then equal and all helpers vanish. If the second bit is zero, the whole guard is one. At most $J$ logical packets can fail, and each can spoil at most one original clause. Thus the common pair $(1,0)$ with budget one provides an actual old assignment losing at most one clause, independently of $`\Delta`$. The consistent lift of any assignment losing zero or one attains that budget.

For explicit small false signals start from the inactive fallback. Raise only the guard copy at the first variable check and its private companion, leaving every original variable zero. The guard now has one ascent and one descent. Set the ascending helper to zero and repair both boundary packets with a local port change apiece. This gives $(1,0)$ at $J=2$ for every formula. Setting that helper to one pays only the descent and gives $(0,1)$. Placing the same one-discrepancy change at a different variable check leaves $`h_*=0`$ and gives $(0,0)$. Proper ternary inputs have at least three used names. The fallback itself always gives $(1,1)$ at cost zero.

These constructions and (3) prove (1). They also give the full minimum costs for the other three signatures. The minima for $(1,1),(0,0),(0,1)$ are respectively $0,1,1$. Two queries each allowed to minimize over its own matching with $`J\le1`$ therefore both return zero on every formula. The pair from one matching retains a one-error decision gap even when the old degree grows.

## One physical number for a common matching

The budget writer keeps the proper split clauses and adds one exact XOR bit for each alias disagreement. It advances binary threshold flags for prefix counts $`1,\ldots,K+1`$. On a zero input it copies the old flag at the same threshold, and on a one it copies the preceding threshold, using the constant one for threshold zero. A final pin excludes threshold $K+1$. Each update uses four proper ternary multiplexer clauses with the two inputs chosen by the disagreement bit. The constant pads are fixed by seven proper clauses. Given the split word, all auxiliary flags have a unique extension exactly when $`J\le K`$. Size is $O((K+1)R)$ beyond the split clauses, where $R$ is the number of aliases.

In the ordinary physical trit sum measure the two affine rows $`1\oplus A`$ and $`1\oplus h_*`$ with both coefficients one and offset zero. Their integer sum belongs to $`\{0,1,2\}`$, so trit zero is precisely the common target pair. Translate each row with the forced outer zero stencil and move its affine constant past the new counter registers. The fallback has trit one. The least attainable digit is therefore zero exactly when $`K\ge\min(\mathop{\mathrm{OPT}}\nolimits,2)`$. This uses one common witness in the width-two query.

At $K=1$, duplicate every clause of the input before applying the compiler. This doubles the old minimum. A supplied matching with common trit zero then yields a satisfying assignment to the original formula. A uniform bounded-error quantum estimator of the registered numerical category on every such complete print would decide SAT. Its output is separated at the same $`2^{-26}`$ accuracy and $`2^{-256}`$ activity as the parent construction. [Original physical category transfer](dense-physical-gibbs-checks-on-signed-matching-sources.md#reading-the-complete-physical-records)

## Positive pair interactions at the fixed activity

The cost in (2) uses only a product of independent *state spaces* with positive nearest-neighbor factors between the two classes. There are $s=17m+3n$ ternary packet registers and $H=12m+2n$ binary wire registers. At position $i$ of packet $p$, its local raw value is its sign bit XOR the predicate that the ternary register chose $i$. A repeated-site port contributes the disagreement of that value with its binary wire bit, with integer energy $`w_p`$. There are exactly $R=3H$ such pair terms. Each register meets at most three pair terms. The $m$ indicated guard bits also pay one for zero. Thus the Gibbs law proportional to $`2^{-256E}`$ is a finite-alphabet model with explicitly given unary and pair costs. This law is on the split matching source. The preceding numerical construction acts on a complete microscopic printer.

A bound on its entropy at higher temperature avoids any repetition of the whole cost. At exactly $j$ disagreements, record the $j$ discrepant ports, the set of helpers equal to one, and the first copy bit of each of the $1+2n+7m$ original logical names, including private ones. The helper set has at most $j$ elements by (3). The wire equation reconstructs each next projected copy from its predecessor, its helper and the indicated two discrepancy bits. The corrected logical port values now fix every packet choice and all variable cycles. Hence the number of such split states is at most
```math
             2^{1+2n+7m}\binom Rj\sum_{\ell\le j}\binom H\ell .
```
This also prices the auxiliary choices on fully satisfied clauses.

Write $`Z_\beta=\sum_M2^{-\beta E(M)}`$. The same count applies to $`E_0=B+J`$ since both energies are at least $J$. Using $`a=2^{-8}`$ in $`\sum_{\ell\le j}\binom H\ell\le a^{-j}(1+a)^H`$ gives
```math
 \log_2 Z_{32} \le 1+2n+7m+cm,\qquad
 c=\frac{36}{256}+\frac{108}{2^{24}}<0.141 .
 \qquad (4)
```
Here $`n\le3m,\ H\le18m,\ R\le54m`$ and $`\log_2(1+d)\le2d`$. On YES there is a weight-one state at $`\beta=256`$. For the weighted cost, (2) and (4) imply
```math
 \Pr(V\ge3m/32)\le 2^{1-7m},\qquad
 \mathbb E[E] \le \frac{1+(13+c)m}{224}\lt m/15 .
 \qquad (5)
```
For the first bound, reserve $224$ bits of penalty on each state at or above the threshold. For the second apply Jensen's inequality to $`\mathbb E[2^{224E}]=Z_{32}/Z_{256}`$. On a NO input with minimum at least $3m/32$, every split state has $`E\ge3m/32`$.

There is a numerical consequence even without a joint sample. Select one of the unary or pair terms with probability proportional to its integer coefficient. The expected disagreement of this random term is $`\mathbb E[E]/L`$, where its known total coefficient satisfies $`L\le(1+54\kappa)m`$. Its two promises differ by at least $13m/(480L)$. Additive accuracy $`1/[100(1+54\kappa)]`$ in that mean suffices. A polynomial-time Gibbs word constructor accurate in total variation to $1/4$ on every YES input also suffices, using (5) and the original verifier. These are conditional routes to SAT in BQP. The existing deterministic hard sources have a perfect-versus-$`3m/32`$ gap. The bounded-degree randomized lift gives a constant-precision version at its fixed occurrence cap with one-sided reduction error. Under the additional premise $`P=\mathrm{BQP}`$, either uniform acquisition result on the relevant complete family would give $P=NP$. Establishing that acquisition remains open. [Complete native gap and bounded-degree lift](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md)

For the unweighted model the actual thermal observable can give a false positive. On the joined degree-16 flat NO family, $`Z_{256}(E_0)\ge2^{-256b}`$ from the explicit mixed assignment. Substitute $`m=64b,\ n=3m/8+1`$ in (4). This gives
```math
 \Pr(E_0\ge3m/32)\le 2^{3-9m},\qquad
 \mathbb E[E_0]\le [3+(7+3/4+c+4)m]/224 \lt m/15 .
 \qquad (6)
```
Every rounded assignment still loses exactly $m/8$. Thus both the $3m/32$ proxy threshold and the YES upper mean in (5) can be met on a true NO input at the stated activity when the occurrence weights are removed.

A connected full-input reduction gives an explicit exponential passing estimate for the original gap word, even after fixing every site of an appended square. On both promises the square forces exponential full moment for native tensor trees. A polynomial quantum proposal with polynomial reverse moment on this family exists exactly when SAT is in BQP. [One common guard, native cuts and isolation sampler](full-gap-hard-sat-inputs-for-the-native-matching-guard.md)

A later construction recovers the full threshold $`\mathop{\mathrm{OPT}}\nolimits(F)\le k`$ for arbitrary $k$. It evaluates the guard and the simultaneous absence of wire discrepancies on one matching. The sharp raw row count at fixed $k$ is $`\Theta_k(N^{\lfloor k/2\rfloor/2})`$. Exposing the existing first threshold at a reordered wire prefix gives two rows at every positive cap. [Cost of both measurement interfaces](binding-bounded-wire-errors-with-one-physical-trit.md)

Checking spaced positions on the clause guard and on high-frequency old variables instead permits harmless disagreements. The resulting raw trit already certifies the strict old verifier with polynomial width at logarithmic budgets. [Sharp cost for actual passage](one-ternary-check-for-original-passage-with-harmless-wire-errors.md)

The entire histogram of signed term neighborhoods can agree through radius $`c\log m`$ across the promise gap in (5). An exact conditional on a pinned finite tree is computable, and the oscillation over unobserved boundary assignments remains positive on the growing covers. [Local means and the ordered guard](local-gibbs-means-on-signed-covers-of-the-guarded-matching-source.md)

On even regular covers the binary variable-check gates alone give an original assignment of loss at most $2E$ without reading the incidence map. Their high Gibbs passing probability transfers an information bound to the complete indexed split-register law. [Public gate readout and its sharp example](coherent-incidence-access-and-verified-passage-on-guarded-covers.md#a-complete-positive-law-consequence-with-a-public-readout)

## Exact controls

The independent counter fixes a discrepancy port and sums the resulting signed local tables. Cutting its affected occurrence wire at the changed literal leaves an ordered binary path with at most one ascent. It enumerates these possible values, then sums each clause's private choices conditional on its actual exterior occurrences. The four fixtures covered 1,260 single-defect locations and all 75,296 matching words at exactly one disagreement. For the eight-corner input of optimum one there are 2,304 such words with signature $(1,0)$. On the doubled sixteen-row input of optimum two there are none. Its other three single-defect counts are 161, 2,000 and 2,834 for $(1,1),(0,0),(0,1)$.

The rounding suite prices 880 split matchings and the degree-weighted two-site terms from their actual chosen edges. At $k=4$ it exhausts all 8,192 old words of the flat input. The joined $k=8$ control has 49 old sites and 128 rows, and attains 16 original failures at two disagreements. Integer elimination of the positive pair factors at $`\beta=256`$ gives $`2^{256}\mathbb E[E]`$ about 50.083 on one satisfiable clause, and $`2^{256}(\mathbb E[E]-1)`$ about 217.271 on the eight-corner NO formula.

The budget, affine rows and both proper nested predicates passed 5,650,830 literal clause checks. All 54 complete finite records, covering both side-thirteen printers, read back their two query-mode marker bits and met the registered numerical tolerance. Their microscopic clause counts were 2,578,216,704 and 3,392,390,400. The finite writer uses the known source and its verified broad and narrow Boolean truth values to exercise the two native categories. The general reduction uses the published gap compiler.

Run `python3.13 -B experiments/check_rounding_partly_active_guarded_matchings.py` and `python3.13 -B experiments/check_temporary_disagreements_on_guarded_matching_sources.py` from the repository root.
