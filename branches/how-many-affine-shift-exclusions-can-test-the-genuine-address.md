# How many affine shift exclusions can test the genuine address?

December 17, 2026. BIAS, family 947, r1882. Use the [chosen cut comparison](charging-a-correction-against-the-same-printed-parity.md).

A possible source of public symbol preferences is the uniqueness of the old word. Every nonzero displacement of the word violates some constraint. Sometimes this gives a known forbidden pattern of linear measurements, even with no knowledge of which constraint fails. Test enough such patterns to try to beat the [weighted symbol price](when-distinct-measurement-rows-give-the-same-advantage-for-every-symbol.md).

**Obstruction.** With high probability on the original uniform measurement rows, every proposed address still works after any $`o(\sqrt n/\log^2 n)`$ such tests, for $n$ old bits. All affine ranks are allowed. The tests can be chosen after seeing the rows. This conclusion even keeps the unknown early values needed for evaluating the cut, in the precise sense below. The competing assignments satisfy the selected consequences. They need not satisfy the old formula. A proof using that full formula has more information.

## The tests

Write $`V=\mathbb F_2^n`$ and let $X$ be the unique old solution. Use any map $`F:V\to W`$ to a finite binary vector space with unique zero $X$. For example take the vector of violations of the old clauses, or a quadratic system on the old names. The map must be fixed independently of the challenge rows. We even allow a fixed polynomial-size menu of such maps. There is no computation bound on the following obstruction.

For each nonzero $d$ such that
```math
          \Delta_d F(x)= F(x+d)+F(x)=b_d+B_dx
```
is affine, require
```math
                             b_d+B_dx\ne0 .                    \qquad (1)
```
This is necessary at the true word. One test excludes a whole vector of affine equations. If $`b_d\in\mathrm{im}\,B_d`$ and the rank is $r$, a uniformly chosen nonzero linear projection on that image disagrees with the forbidden answer with probability $`2^{r-1}/(2^r-1)`$. This gives a real signed gain for small rank on the distribution of those projections. We have to charge which masks receive it.

We can also start by fixing some known readings to their true values, so the remaining argument belongs to $`X+K`$ for a subspace $K$. It is enough to have affineness of the difference on this coset. The shifts may even leave the coset. The equality being tested is always between the two evaluations of the same map. We do not assume that an arbitrary coordinate projection of its output still has a unique zero.

## How many distinct projection spaces?

Take $K$ fixed and one map $F$. For a shift that is still relevant write
```math
          \Delta_d F(X+k)=c_d+B_d k,\qquad k\in K,\qquad
          0\ne c_d\in W_d=\mathrm{im}\,B_d.
```
A constant outside the image already prevents equality throughout the coset. Let $`R_d\subseteq K^*`$ be the row space of $`B_d`$. Group the shifts by their cosets modulo $K$. The following argument is within one group.

First, for a selection $A$ of these shifts put $`D=\mathop{\mathrm{span}}\nolimits A`$. Then
```math
            \dim D\le 2\dim\sum_{d\in A} W_d.                   \qquad (2)
```
To see this, enlarge $K$ to $`K+D`$. If necessary this adds just one coset. The difference at shift $d$ is invariant by translation by $d$. Thus on the enlarged space its formula extends affinely, with linear part zero on $d$ and the same image as before. For $`d\in K`$ that vanishing follows from the same invariance. Now use
```math
             \Delta_{u+v}F(x)=\Delta_u F(x)+\Delta_v F(x+u).
```
The linear part on the enlarged space, hence also its restriction to $K$, is linear in the displacement on $D$. In particular evaluating at a sum of basis shifts puts $`F(X+x)`$ for $`x\in D`$ in the sum of the images. In binary basis coordinates it is a polynomial of degree at most two. Indeed each added basis direction contributes its bit times an affine expression in earlier bits.

The zero indicator on $D$ is the product of one plus each component in a basis of the summed image. Its sum modulo two is one by uniqueness. A polynomial of degree less than $`\dim D`$ sums to zero there because every monomial omits a bit. This binary Chevalley–Warning argument proves (2).

Fix a rank bound $`r\ge1`$ for now. Consider any family in the group with $`1\le\dim R_d\le r`$ and with every at most $L$ row spaces in direct sum, where $`L\ge2r+1`$. Set $`t=\lfloor L/2\rfloor`$. If the number of shifts is $M$, then
```math
                   M\le 2L\;2^{\sqrt{2n(r+1)/t}}.                \qquad (3)
```
This includes arbitrarily chosen subfamilies. For instance the spaces may be in the masks of distinct Reed–Solomon symbols. Evaluations at any $L$ distinct sites are independent linear projections on $L$ unconstrained field coefficients by interpolation. This last specialization requires the full binary space of those coefficients, before any extra restrictions. For small fixed $r$, $`L=n/w`$ and $`w=O(\log n)`$ field bits, only $`n^{1+o(1)}`$ distinct sites can occur in one group.

Here is the proof of (3). In a current family of size $`m\ge 2L`$, call a shift active for a binary functional $`\lambda\in W^*`$ when $`\lambda B_d\ne0`$. There is a functional with at least $`m/4`$ active and at least $`m/2^{r+1}`$ inactive.

Indeed every $L$ of the shifts are independent, since the linear parts depend linearly on displacements and the nonzero row spaces are in direct sum. Thus by (2) their images span more than $r$ dimensions. With the uniform functional the mean inactive fraction is at least $`2^{-r}`$. The functionals with inactive fraction at least $`2^{-r-1}`$ have density **strictly greater** than $`2^{-r-1}`$, by bounding their contributions by one and the others by $`2^{-r-1}`$. If none of these functionals activates a quarter of the family, this set is closed under addition. The active fraction of a sum is at most the sum of active fractions. It would be a subgroup, and strict density would give annihilator dimension at most $r$. Fewer than $L$ images could lie inside that annihilator. On each other image at least half of the subgroup acts nontrivially. This forces mean active fraction at least a quarter, a contradiction.

Keep just the inactive family. The map $`d\mapsto\lambda B_d`$ on the span of the current shifts vanishes on the new span. It has rank at least
```math
          \log_2\binom{\lceil m/4\rceil}{t}
                \ge t\log_2\frac m{4t}
                \ge t\log_2\frac m{2L}.
```
Indeed each active vector lies nontrivially in its own row space. Sums on different $t$-subsets are distinct because their symmetric difference has size at most $L$. Use $`\binom jt\ge(j/t)^t`$ for $`j\ge t`$, by the product formula.

Repeat until fewer than $`2L`$ remain. Each step decreases the positive part of $`\log_2(m/(2L))`$ by at most $`r+1`$, and costs at least $t$ times that positive part in dimension. The dimension costs sum to at most $n$. For a drop from $x$ to $y$ of those positive parts, $`x^2-y^2\le 2(r+1)x`$. Summing proves (3).

## One short list of masks

Let $`s=\mathrm{codim}\,K`$. Over all cosets a set of at most
```math
                 2^{s+O(r\sqrt n+r^2)}
```
nonzero masks on $K$ meets every relevant row space of rank at most $r$. To construct it, use a maximal family as in (3) with $`L=2r+1`$ in each of the $`2^s`$ cosets. Include the nonzero masks in sums of at most $`2r`$ of the selected spaces. There are at most $`(1+M2^r)^{2r}`$ choices per coset and $`M\le(4r+2)2^{2\sqrt n}`$. Any omitted shift would either meet such a sum or extend the packing.

There is a distinction between meeting a row space and **witnessing** the exclusion. For example, rejection of the binary corner $`00`$ at $`01`$ is not witnessed by its first bit. We can ensure that a single list of at most
```math
                      2^{O(rs+r^2\sqrt n+r^3)}                 \qquad (4)
```
masks on $K$ supplies, for every relevant shift of rank at most $r$, one mask $`\eta`$ such that
```math
          F(X+k+d)\ne F(X+k)\quad
               \text{whenever } k\in K,\ \eta(k)=0.            \qquad (5)
```

For each of the masks meeting a row space, branch to the kernel of the mask inside the current space. Repeat through depth $r$, keeping the same actual word. For a particular shift follow choices in its row space. Each restriction drops the rank by one since its nonzero functional factors through the current linear part. Stop as soon as $`c_d`$ lies outside the restricted image, which must happen by rank zero. A functional on $W$ killing that image and taking value one on $`c_d`$ exists by linear algebra. Composed with the original $`B_d`$ it gives a mask as in (5). It is in the span of the chosen masks lifted arbitrarily back to $K$, since it vanishes on their common kernel. Include every nonzero mask in every such span. The depth is at most $r$, the codimension is at most $`s+r`$ along a path and each span has size at most $`2^r`$. This gives (4). The lists can use the actual solution in the proof. No efficient enumeration is asserted or needed.

## Every tested address survives

Return to the [uniform measured rows and signed public input](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at $`c=1`$. Thus $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$ and the number of measured bits is $`t=26k=O(\log n)`$, reusing $t$ outside the packing calculation. Denote the aggregate affine map by $Q$. Fix any good contradictory core. Let $h$ be fixed and take
```math
          1\le b=o(\sqrt n/\log^2 n),\qquad
          r=t+\lceil\log_2 b\rceil+1.
```
Use one fixed system or a polynomial-size menu as above.

**Claim.** Except with probability $`2^{-n+o(n)}`$ over the original affine measurements, the following holds simultaneously.

* Choose a packet of at most $h$ correction positions, anywhere on the print. Reserve by wiring one untouched share per measured bit for this packet. Choose up to $b$ further old positions to keep at their true values.
* Choose up to $b$ tests (1) of **any** rank from the fixed systems. The shifts can be arbitrary functions of the print, the proposed address and even the true word.
* For every proposed $t$-bit address $a$, some old assignment has aggregate $a$, passes those tests, keeps the specified old values and, after gate evaluation, gives exactly the substituted cut readings on this packet. On a fixed measured print, this last statement applies both to the readings at $a$ and to the whole substitute table as the reserved answers vary.

Here is the proof. For a fixed packet the [reserved evaluation](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines) leaves at most $h$ needed hidden parity readings, in addition to the proposed address. A tap on a private affine prefix rules out reserving that share. A tap on a partial sum can be written using only unreserved terms if it precedes the reserved answer, and using the aggregate and the omitted unreserved terms if it follows it. The markers and private guard names have their fixed behavior. Old names, aliases, signs and constants are included. The later address gates are determined by the aggregate, the generator and the choice of endpoint. Only array positions and their copies can contribute to the dense difference, so its support does not count against the packet.

Condition on the unreserved rows and on the fixed layout. The $h$ masks are now fixed while the aggregate has independent uniform linear rows. Use a common reserve if evaluating several cuts together. Individual reserves chosen inconsistently on the same XOR chain would not justify this argument. Start with $`K\subseteq V`$ keeping the hidden readings and the further named old bits, that is, directions along which they do not change. Its codimension is at most $`h+b`$. The argument also works for differences affine just on this initial coset, since they remain affine on every smaller one.

For up to $b$ steps build a tree using (4) on the current space, for all the systems. A branch adds just the one condition $`\eta=0`$ from (5) on the displacement. This construction is independent of the reserved coefficients. The number of spaces over all paths is at most
```math
            2^{O(b(r(h+2b)+r^2\sqrt n+r^3+\log n))}
                        = 2^{o(n)} .
```
Every space has dimension at least $`n-h-2b`$. On any fixed space of dimension $D$, failure of the linear part of $Q$ to map onto the address space has probability at most $`(2^t-1)2^{-D}`$. Take a union bound over the tree, all choices of the $b$ old positions and polynomially many possible packets. This proves the simultaneous probability bound. The reservation only needs the types and positions of the inspected gates, fixed by the layout before sampling coefficient values. The reader can use the whole print to choose them afterwards.

On this event follow a path for the chosen tests. Ignore shifts whose constant is outside the current image. This remains so under further restriction. Whenever a remaining test has current rank at most $r$, choose its witness (5) and descend once. It stays discharged. After at most $b$ descents, every undischarged test has rank at least $`r+1`$. Now sample an assignment uniformly on the final coset with $`Qx=a`$. This fiber is nonempty by surjectivity. Conditioning on the $t$ bits can raise the probability of any remaining forbidden equality to at most $`2^{t-r-1}`$. Their union has probability at most $`b2^{t-r-1}\lt1`$. Thus some assignment works.

The same proof can keep the truth of any $`O(b)`$ specified old clauses by preserving their coordinates, with only constant factors in the exponent. For every alternative evaluation the ordinary gates, markers and the contradictory core at guard zero can be filled correctly. It is only the untested old requirements that need not hold. Full distance and nonzero endpoints at any retained address agree with the substituted evaluation, since they are determined downstream. Intersecting with genuine promise success of constant probability preserves the exponentially small exceptional bound.

## Consequence for the score

For example, on a fixed tape let $S$ be the signed cut score, with zero on absent readings, and $A$ its mean under fair replacement of the reserved answers. Suppose an upper estimate $`S\le u`$ on the genuine assignment is justified for *every* old assignment passing the selected tests and keeping the named values. The estimate can use the same retained hidden readings. Then it also gives $`A\le u`$ by the claim. In particular a positive lower bound on $`A-S`$ justified this way is impossible on the simultaneous event. For a full-distance-only assertion use the mean restricted to the very same retained addresses, whenever nonempty. The argument also applies to any packet statistic evaluated with one common reserve. Bounded estimates on exceptional draws have exponentially small effect in expectation.

This gives a converse for that **certificate** of a signed preference. It does not say that all screened shifts are useless as computational inputs. Reconstructing the whole word, proving an inequality only after cancellation over tapes, programming the system using the challenged row, or imposing many more requirements can avoid this argument. In particular it does not impose a degree or time bound on an arbitrary reader.

## A projection mixture on genuine pairs

Take one old bit $s$ and an even number $v$ of further old bits $x$. Use a public translation $z$ and a quadratic $q$ summing the products of disjoint pairs of coordinates. Let $B$ interchange the two coordinates of each pair. The system
```math
            F(s,x)=\big(s,\ (1+s)(x+z),\ q(x+z)\big)
```
has unique zero $`(0,z)`$. For a nonzero shift $`(0,u)`$ the difference has rank two. The forbidden corner is
```math
           s=1,\qquad (Bu)\cdot x=q(u)+(Bu)\cdot z.
```
Shifts with first coordinate one give constant one in the first component. Hence even **all** shift tests permit every $x$ at $`s=0`$.

For each of the three nonzero pairs $`(\alpha,\beta)`$ use measurement $`\alpha s+\beta(Bu)\cdot x`$ and predict
```math
              1+\alpha+\beta(q(u)+(Bu)\cdot z).
```
The three signs of correct prediction at the true word, in order $`(1,0),(0,1),(1,1)`$, are
```math
                1,\qquad -(-1)^{q(u)},\qquad (-1)^{q(u)} .
```
Thus equal weighting gives bias $`1/3`$. The first projection alone supplies it. For a uniform nonzero measurement mask, the first projection gets weight only $`1/(2^{v+1}-1)`$. The other two cancel exactly under matched weights, and their separate mean magnitudes for uniform nonzero $u$ are $`1/(2^{v/2}+1)`$ by the two-bit sum. The translation is public, so another predictor could solve this example immediately.

The [signed test](../experiments/which_shift_exclusions_hit_a_genuine_affine_address.py) takes $`v=4`$, $`z=9`$. It checks the zero, the allowed set under all $`31`$ shifts, and the three sign sums $`15,-3,3`$ over nonzero $u$. At $`u=3`$ it prints each projection in the first measured bit, using a signed copy of the selector at the first constant slot when required. The original four unit pins are replaced by the conditional clauses, the selector is pinned and the two translated products are constrained equal. The prediction is a public clamped bit. On arity $`1110940`$ and $`4614865`$ signed clauses each, the [diagonal correction](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#a-physical-correction) uses the same signed literals $`422125,-1085342`$ on all three prints. They are fixed in the rule before it gets the clause list. All public tapes are tested. The genuine probabilities are $`17/32,17/32,15/32`$. Invert the constant contribution of one untapped share, recompute all early and later gates, and average with the genuine reading. Each fair-bit baseline on the unchanged print is $`1/2`$. The example illustrates the projection weighting. It is too small to apply the asymptotic probability bound.

[ShiftExclusions.split and telescope](../lean/PackingShiftExclusions.lean) verify the strict-density split and the telescoping rank charge with Lean 4.19 at trust level zero, using standard axioms. The binary expansion, packing, conditioning and use on the signed layout are proved above. This leaves the unrestricted signed comparison open.
