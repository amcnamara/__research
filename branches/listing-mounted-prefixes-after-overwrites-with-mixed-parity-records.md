# Listing mounted prefixes when a reset leaves mixed parity records

The decisive quantity for the following estimator is how many discarded records remain possible **given one old word and the selected prefix**. Computing the probability of that class in the initial state is unnecessary.

* With deterministic records, even many resets can cost no extra factor. For affine classes with $h$ unknown record bits the second moment costs a factor at most $`2^h`$. The calculation allows a coherent memory throughout the sweep.
* In a connected signed control with eight resets, retaining six mixed parities reduces the second moment from 256 to four. With all eight bits ambiguous it is 256 again. For one draw that prices an individual signed term, even the optimal proposal has second moment at least $289/4$ in the last example. The example itself has an elementary classical solution.
* Giving the two branches arbitrary signs realizes **Forrelation on the ambiguous bits** in one output probability. The classical sign-query cost at constant accuracy is between order $`2^{h/2}/h`$ and order $`2^{h/2}`$. This is a promise-oracle comparison. The input formula can contain useful structure, and a list containing both possible final words requires no such estimate.

## A triangular control

Take two $m$-bit registers $r,w$ and a public binary matrix $G$. Arithmetic on bit strings is over the binary field. Send

```math
                  |r,w\rangle\longmapsto |0,w\rangle |r+Gw\rangle
```

and discard the last register. This is a reversible linear mix and a swap into a fresh register. At each fixed $w$ the channel resets the first register regardless of $G$. Now take the Walsh transform on $w$. Start with $r=0$ and uniform superposed $w$. The all-zero outcome has probability

```math
          2^{-2m}\sum_g |\{w:Gw=g\}|^2=2^{-s},
             \qquad s=\mathop{\mathrm{rank}} G.
```

Indeed each label contributes its squared amplitude. The previous [unrestricted diagonal proposal](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md#estimator-and-sharp-second-moment) has second moment $`2^{m-s}`$. Its independent opposite word is uniform on both registers. Its scaled score is $`2^m`$ if the opposite reset word is zero and the two labels agree, zero otherwise.

Given the original draw, choose $`w'`$ uniformly and set $`r'=r+Gw+Gw'`$. The new score is one if $`r'=0`$, zero otherwise. Its second moment is $`2^{-s}`$. The first test in 40 seconds gave probabilities $1,1/2,1/256$ at $m=8$ with ranks zero, one and eight. This particular improvement is triangular inversion. Equivalently one could first change the computationally tractable input coordinates and leave the mixed label untouched. Neither method supplies a conditional input state. In general such a state could cost exponentially many independent trials to obtain by rejection.

## Reversing inside the compatible class

Grant the [model and bounded weighted estimate](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md#model-for-the-general-comparison) at `e1ccadf5`. The input has computationally tractable amplitudes $a$ on the source and memory of dimension $D$. Each target bit is processed once, with arbitrary controls on the other source bits, and all extra recorded labels are subsequently left unread. The calculation uses the actual action in two different contexts. The initial state need not be flat. Identical channels at each fixed context can have different mixed actions.

Fix a prefix $z$ of length $k$, an old untouched suffix $s$ and an old index $i$ consisting of the other old bits and the initial memory index. Let $P$ denote the effect for that prefix at this suffix, with entries $`P_{il}`$ and diagonal $`p_i`$. As before we can compute any one entry by matched backward transfers on the memory. This sums over every discarded label coherently on two paths with that same label.

Choose some of the discarded data as a record $e$, possibly retaining other garbage outside the record. Let $`P^e`$ be the subeffect for observing that record in its specified basis as well as $z$. Require efficient backward transfers also with that record fixed. Then

```math
            0\preceq P=\sum_e P^e\preceq I.
```

For the moment include every discarded label. Fixing one particular sequence gives a contraction at each step. Indeed the block from all target and memory inputs into one chosen output bit, record and all new memory values is a row restriction of an isometry. Thus the reverse trace rule with fixed label returns index $l$ with unconditional probability $`P^e_{ll}/D`$. Failure consumes the trial. More generally allow the conditional trace factors $`c_j`$ of the previous comparison for the remaining labels. Use $`C=D\prod_{j=1}^k c_j`$ in place of $D$, with public bounds uniform over the chosen records.

Suppose for every $i$ we can draw uniformly from a public class $`S_i`$ of $B$ possible records, containing every record with $`P^e_{ii}\ne 0`$. At this fixed prefix and suffix any two such classes must be equal or disjoint. They may depend on the output prefix as well as the complete old index. For example use the known solutions to

```math
                       H e = b(z,s,i)
```

with $H$ of rank $r$ on $m$ label bits and $`h=m-r`$. Check consistency, compute a particular solution and a kernel basis by binary elimination, and use $h$ fair bits. This costs cubic binary work in the total dimensions, plus computing the data. Then $`B=2^h`$. An impossible old contribution can be identified and scored zero separately. A known invertible final change of discarded basis can be undone in the description before fixing the records. A rank statement alone would not determine the correct classes. The circuit or its verified construction must imply the containment for every relevant input.

Draw $`(i,s)`$ from the **ordinary** initial diagonal. Draw $e$ in $`S_i`$. Run the reverse procedure for that record. The unconditional probability of $l$ on this second draw is

```math
             \frac{1}{BC}\sum_{e\in S_i} P^e_{ll}
            =\frac{p_l}{BC}[S_l=S_i].
```

If the classes differ, every mixed entry $`P^e_{il}`$ is zero by positivity, hence so is $`P_{il}`$. For equal classes use $`q_{il}=|a(i,s)|^2p_l`$ and return

```math
     BC\ \frac{2\Re(\overline{a(i,s)}P_{il}a(l,s))}
                   {q_{il}+q_{li}},
```

with zero on failure or zero denominator. Use the **whole** effect here, including for a record drawn by just one of the two indices. Forget the sampled record before pricing. The proposal and its reversal now agree on which pairs are allowed. Symmetrization gives the prefix probability. The proof of [the second moment bound](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md#estimator-and-sharp-second-moment) applies with $BC$ throughout, since restriction to equal classes does not change $P$ and $`P^2\preceq P`$. In particular $`\mathbb E H^2\le BC`$ for the returned score $H$. Arbitrary overlapping lists would not give this normalization.

At threshold $`\rho`$ and failure parameter $`\delta`$, the [capped list](testing-connected-witness-moves-across-mounted-copy-cycles.md#what-the-list-proves) costs

```math
       O\!\left(\frac{n}{\rho}\ \max_{\rm prefixes}(BC)\ \rho^{-2}
                         \log\frac{2n}{\delta\rho}\right)
```

trials for $n$ measured bits. Each trial pays for the initial draw, the class calculation, the reverse branch and a constant number of mixed entries. Require a public uniform bound over all attempted prefixes. The [earlier finite-precision analysis](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md#access-error-and-transfer) uses a cutoff on tiny trace nodes. Apply its node calculation conditional on the drawn record and the class. For the final ratio use the same bound on the number of triples and replace the scale by $BC$. This only adds logarithmically many guard bits in the scale and number of trials. When $B,C$ are polynomial there is a total polynomial clock even on NO. As in the earlier [isolation argument](testing-connected-witness-moves-across-mounted-copy-cycles.md#what-the-list-proves), a verified uniform inverse-polynomial success guarantee on every newly isolated formula in this class would give SAT in RP. Under the external premise $`\mathrm P=\mathrm{BQP}`$ that would imply $`\mathrm P=\mathrm{NP}`$. We do not have the required constructor.

## Mixed parity records that prevent exact inversion

Here is a sharp growing family for the price $B$. Use an even number $m$ of overwritten bits $r$ and a control bit $c$. Let $`M=2^m`$. Use the involution $A$ over the binary field that adds the overall parity to every bit, so each new bit is the parity of the other $m-1$ bits. Let $`q=Ar`$. Fix an even $`0\le h\le m`$ and put $`B=2^h`$.

1. When $c=0$ emit the record $`|r\rangle`$. When $c=1$ emit $`A U A |r\rangle`$, where the two copies of $A$ denote basis permutations. On the low $h$ bits, $U$ is a normalized Walsh transform, optionally conjugated by a sign $`(-1)^{q_1+q_2}`$ on the first pair when $`h\ge2`$. The higher bits pass unchanged.
2. In either case set the $m$ old sites to zero. Finally apply a Hadamard to $c$ and read that bit.

These instructions are an isometry. Compute $A$ in place, apply the controlled gates to individual sites as they are transferred to fresh record bits by swaps, and apply $A$ on the record. The first basis permutation is part of input preparation, preserving tractability because it has an efficient inverse. The second is independent of the context and can be dropped for tracing or inverted for analysis. This takes polynomial time, for instance quadratic binary work for the linear parts. The controlled gates use only single-bit Walsh transforms, signs and reversible controls. At every **fixed** context the channel on all overwritten bits is exactly the same reset to zero.

In the coordinates before the final record permutation, the $m-h$ high bits agree with the high bits of $q$. Use them as the class. For an intermediate prefix of transferred bits take the corresponding sublist, at a loss of at most $h$ bits. If the current old control is in the untouched suffix, that value is known as well. After the final control bit the classes have exactly $B$ possible records each. There is no persistent memory, so $C=1$.

One cannot improve the deterministic retained label by a different choice of record basis. Within each class, each $c=0$ record has nonzero inner product of magnitude $`1/\sqrt B`$ with **every** $c=1$ record. Two records with different deterministic labels would be orthogonal, even allowing a general measurement with perfect discrimination. Connectivity forces a common label on that class. The same argument forces dimension at least $B$ for its support since the zero-control side already contains $B$ orthogonal records. This excludes full triangular inversion at positive $h$ under the common-label premise.

### Both terminal signs and a direct comparison

Start $c$ uniformly superposed and give every old $r$ the sign

```math
          f(q)=(-1)^{\sum_j q_{2j-1}q_{2j}}
```

with flat magnitude. This is a quadratic Boolean phase, computable directly from the public bits. On two bits the sign $`(-1)^{ab}`$ is a Walsh eigenvector with eigenvalue one. Multiplying by $`(-1)^{a+b}`$ changes that eigenvalue to minus one. Thus for ordinary $U$ the two emitted wavefunctions coincide, and for the conjugated $U$ they differ by an overall minus sign. The final bit is respectively zero and one with certainty. Dephasing $c$ before its Hadamard gives a fair bit. The simple two-bit calculation already solves both signs classically, including at full ambiguity. No useful SAT instance is hidden in this phase.

Let $`v_i`$ denote the emitted unit vector for the basis input $`i=(r,c)`$. For a particular final value $y$, after including the zero reset outputs,

```math
       P_{il}=\tfrac12(-1)^{y(c_i+c_l)}\langle v_i,v_l\rangle ,
       \qquad p_i=1/2.
```

The reverse proposal conditioned on the class is uniform among its $2B$ old indices, starting from the uniform diagonal over $2M$. The score has absolute value $`B |\langle v_i,v_l\rangle|`$. Each row of this Gram matrix has squared sum two. The second moment is exactly $B$ even at the output of probability zero. The original unrestricted reverse estimator instead samples all $2M$ indices and pays second moment $M$. With $h=2$ the cost drops from exponential to constant, including the literal reduction $256$ to four at $m=8$.

For an individual signed contribution $t$ to the probability, consider any proposal of mass $q$ returning $t/q$ on that index pair. Require support on every nonzero contribution. The mass may include an additional failure symbol. Each Gram row has absolute sum $`1+\sqrt B`$. The total absolute mass of the ordered contributions is $`(1+\sqrt B)/2`$. Cauchy–Schwarz gives

```math
    \sum_{i,l} \frac{t_{il}^2}{q_{il}}\ge\space
       \left(\sum_{i,l}|t_{il}|\right)^2
       =\frac{(1+\sqrt B)^2}{4}.
```

Take zero at a zero term of zero mass. Proportional sampling by absolute mass attains this bound. This limitation prices one ordered contribution at a time. It need not hold if a procedure estimates a sum by reusing evaluations or changes the decomposition.

## How much sign access actually suffices

Use arbitrary flat input signs on $q$ conditional on $c$. This means an efficient diagonal sample and ordinary point evaluation of a sign, or coherent sign access for the quantum preparation. In the public circuit model generating and reversing both phases must be charged. Take the untwisted transform. Write $`f_d,g_d`$ for the two signs restricted to high part $d$. The final probability is

```math
 \Pr[0]=\frac12\left(1+\mathbb E_d\Phi(f_d,g_d)\right),\qquad
 \Phi(f,g)=B^{-3/2}\sum_{u,v} f(u)(-1)^{u\cdot v}g(v).
```

Here $d$ is uniform on the retained high bits and $u,v$ have $h$ bits each. The [earlier two-phase return](the-two-phase-walsh-return-on-a-public-sat-word.md) uses the same Forrelation functional but restricts the actual signs and measures a specified return. The [projected list at d2900762](listing-projected-sat-witnesses-from-forward-phase-tables.md) assumes a specific first sign linear in one register and a bound on the large fibers of its coefficient map. Neither property of an arbitrary sign oracle is given here. In our general calculation the known affine information constrains records inside the computation.

For signs available only by ordinary point queries, [Aaronson and Ambainis, Theorem 1](https://arxiv.org/pdf/1411.5729#page=3) give the lower bound $`\Omega(\sqrt B/\log B)`$ for distinguishing $`|\Phi|\le 1/100`$ from $`\Phi\ge 3/5`$ with bounded error. Simply repeat the same signs at every $d$. The corresponding zero probabilities are at most $0.505$ and at least $0.8$, so additive error $0.1$ would suffice. This is an oracle promise bound, including in the presence of the ordinary uniform diagonal sampler. It has no lower-bound implication for a solver allowed to inspect a public formula. The output has only two possibilities, so even a perfect two-element list need not distinguish these laws.

For completeness the order $`O(\sqrt B)`$ query comparison at constant accuracy also follows for one slice from the degree-two case of [their Theorem 4](https://arxiv.org/pdf/1411.5729#page=4). Here is a direct calculation with the cost of reusing signs. Choose one high part uniformly. Take two independent lists of $t$ independent uniform low parts each, sampling with replacement. Query each row and column sign once and average the $`t^2`$ values

```math
        \sqrt B\, f_d(u)(-1)^{u\cdot v}g_d(v).
```

On this slice the mean is $`\Phi`$ and the variance of the average is

```math
           \frac{B-\Phi^2+2(t-1)(1-\Phi^2)}{t^2}.
```

The second moment of a single term is $B$. Two terms sharing a list position have product mean one by Walsh orthogonality. All other distinct positions using disjoint draws are independent, including possible accidental equalities of values. Taking $`t=\lceil\sqrt B\rceil`$ gives constant variance also after adding the variance of the slice mean, which is at most one. For additive error $`\epsilon`$ at fixed confidence, average $`O(\epsilon^{-2})`$ independent repetitions. This uses $`O(\sqrt B/\epsilon^2)`$ sign queries and $`O(B/\epsilon^2)`$ individual terms with $`O(h+1)`$ work per term, besides index construction and evaluation. This saving in queries does not make the full-rank calculation polynomial in $m$.

## Original verification and checks

For the [three signed inputs](testing-connected-witness-moves-across-mounted-copy-cycles.md#connected-example) use four erased sites, a final control and a sixth site initialized at zero. In the image after the sweep the control is the only possibly nonzero bit. Express both outputs as actual candidate assignments using the two public path extensions, with first bit equal to the control. This can be done by permuting the control to the front and adding the prescribed cumulative edge parities and the first bit into every other site. This affine output operation is reversible on all words and injective on the two outputs. The list can be mapped forward directly. Verify the complete original formula and the [canonical mounted word](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#the-public-input-and-three-different-registers). No private assignment or uniform station representation is supplied.

At $h=2$ the plain and conjugated outputs have losses $`(6,0)`$ on the unique input, $`(0,0)`$ on the two-solution input and $`(12,6)`$ on the NO control. Each loss counts all 577,080 physical clauses. Thus direct terminal success is respectively $`(0,1)`$, $`(1,1)`$ and $`(0,0)`$. Dephasing the control averages the two entries. Under the [two padded time laws](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) multiply by $1/T$ or $1/2$ with common polynomial padding to $T$ snapshots. All arms pay for the actual writer, phase preparation, label transfer, remounting and verification. The circuit with no rotations can check both path extensions directly. Claiming a SAT advantage from the favorable control would therefore be unwarranted.

At `709f8c4cd` the [experiment](../experiments/pricing_a_prefix_at_mixed_parity_resets.py) checks widths four, six and eight at zero, two and full ambiguous ranks. It verifies the full record Gram matrix, the diagonal proposals and both terminal signs, and checks all 256 sign pairs at four addresses against the rectangular mean and variance. The signed archive with `--physical` also checked every candidate on all three tapes against the archived `6c3ed0f0` writer hashes. The [Lean argument](../lean/SingleHistoryPrice.lean) checks the second-moment lower bound given the contributions and a proposal with the stated support. The matrix identities, operation counts and transfer are outside that declaration. [Original obligation](../metrics/lean-search-benchmark/captures/the-price-of-a-single-history-in-a-reset-prefix.json)

```sh
python3 -B experiments/pricing_a_prefix_at_mixed_parity_resets.py --physical
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SingleHistoryPrice.lean
```

Use Lean 4.19.0 and `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean archive reports `propext`, `Classical.choice` and `Quot.sound` for `single_atom_price`.
