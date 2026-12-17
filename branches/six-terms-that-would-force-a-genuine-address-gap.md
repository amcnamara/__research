# Six terms that would force a genuine address gap

December 17, 2026. BIAS, family 947, r1878.

[Masking just the individual sites](a-guess-at-any-reprinted-site-for-the-genuine-address.md) left a hint to find. Adding pairs in the **same clause** would force a hint or give a word directly. One pair can even lack a fresh row. But demanding these rows from ordinary local gate constructions fails. In the regime below it would give a low-degree proof of a forced old bit where one is known to be impossible. I also get an unconditional signal from an old ternary on the genuine pair. Its size is only $`24\cdot 2^{-3n}`$ for $n$ old bits.

## What to construct

As in the [one measured row test](a-guess-at-any-reprinted-site-for-the-genuine-address.md#score-at-the-actual-first-root-bit), fix a proper old formula $F$ with unique word $x$ and let $`X=(1,x)`$. Use the first aggregate root row of the [original generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with the known zero padding suppressed. The other rows can be ignored. A proposed first address bit is either the actual measured value $qX$ or an independent uniform bit.

Independently describe a randomized auxiliary construction on $F$ with seed $`\omega`$. It produces a proper ternary formula with polynomially many numbered clause slots. It has a satisfying extension $`W_\omega(x)`$ and any satisfying word permits decoding and checking an original answer. Only the analysis sees the extension. There may be unused slots. Assign active clauses to one of two types below, or leave them aside. This assignment and all orderings of slots and literals are public, and may depend on the seed. Pad the clock, slot count and randomness by polynomial bounds on all inputs.

For a literal of the auxiliary construction use its truth bit on $`W_\omega(x)`$. A term is one such bit or the XOR of two such bits. Call a term $U$ accessible at a slot and type if, on its active seeds,

```math
             U_\omega(x)=P_\omega X+b_\omega+c(x)                 \qquad (1)
```

over the binary field. Here $b$ is public, the bit $`c(x)`$ is fixed as the seed varies, and $P$ is a uniform row **before** checking activity. Require an exact bounded public sampler for the seed conditioned on $`P_\omega=q`$, for any $q$. Inactive seeds receive zero weight. The bound below also works with a polynomial list of disjoint tags, each with its own such representation. Charge the list in the search and in the counting bound. We give the single-tag version.

Each accessible sign, with any publicly computable weight $`a_\omega\in[-1,1]`$ zero off its activity, can be priced on the real pair. Sample the seed given $q$ and at a proposed bit $z$ return $`a_\omega(-1)^{z+b_\omega}`$. Its substituted mean is zero. Its true mean is $`\mathbb E_\omega a_\omega(-1)^{U_\omega(x)}`$ up to the fixed sign $`(-1)^{c(x)}`$. Thus any fixed inverse-polynomial magnitude suffices by [verified search](recovering-the-old-word-from-shifted-address-pairs.md). This uses generator information at the reduction. It does not supply the true bit to a public algorithm.

## Demands on clauses

1. For a clause with literal truth bits $A,B,C$ and all six singleton and pair terms accessible, demand an **odd** number true. This is a linear equation. On any satisfying input,

```math
 (-1)^A+(-1)^B+(-1)^C+(-1)^{A+B}+(-1)^{A+C}+(-1)^{B+C}
             =-2{\bf1}_{A+B+C=0\bmod 2}.                        \qquad (2)
```

The only possible even count is two. The identity follows by checking counts one, two and three. If the demand fails with probability $p$ including the activity test, some term has absolute signed mean at least $p/3$.

2. Suppose $`A+B=b_\omega+c(x)`$ instead, and only $A,C,A+C$ are accessible. Demand $A+B=1$. On failure $A=B$ and $A,C$ cannot both be false. Thus

```math
                    (-1)^A+(-1)^C+(-1)^{A+C}=-1.                \qquad (3)
```

Try the two possibilities for $`c(x)`$ once each. Weight each term by activity and the publicly computed event of agreement under this guess. For the right guess failure mass $p$ again gives a term of magnitude at least $p/3$. Guessing a different value on each decoder query would not give this conclusion.

Write $`D_\omega`$ for all the demanded linear equations. They imply their clauses regardless of whether the word is an extension. When consistent, project their solution space onto the names occurring in the clauses set aside, and let $h$ be the affine dimension of this projection. Unconstrained bits on which the residual does not depend cost nothing. If $h$ is logarithmic, enumerate the projected words by elimination, test the residual clauses and lift any success by elimination. With no clauses set aside take $h=0$.

**Sufficient comparison.** Suppose that with probability at least a fixed inverse polynomial $`\rho`$, the equations are inconsistent or consistent with $`h\le H`$ for a fixed logarithmic bound $H$. If at least $`\rho/2`$ of all seeds in this event have the true extension satisfying all demands, ordinary draws give a verifiable solution by the enumeration just described. Otherwise the probability of some failed demand on the true extension is at least $`\rho/2`$. With $M$ slots, one slot and type have failure mass at least $`\rho/(4M)`$. The corresponding term search costs at most a factor $`12M`$ in inverse advantage. Try both methods, all slots and both signs. No correctness promise on random trials with multiple old solutions is required in the [isolation and padding step](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word).

## A local obstruction even with residual freedom

Here are extra assumptions used **only** to obstruct a construction. Use the Boolean cube of old payloads $y$, with no requirement that it satisfy $F$.

- Every wire of $`W_\omega(y)`$ has degree at most $d$ as a binary multilinear polynomial. The identities for the terms, including (1) and the exceptional pair in (3), extend to every payload with the same public maps. The remainder can be an arbitrary function of the payload fixed across seeds.
- Each printed clause has a public choice among at most $L$ old sublists. Each such sublist touches at most $v$ old variables. If $y$ satisfies the selected sublist, its formal extension satisfies that printed clause. A clause holding identically can use the empty sublist. This is a locality condition on **why the clause is true**, independent of the number of input names the wires themselves read.
- For the degree transfer, assume that one specified old bit is read by an affine function of the formal extension at every $y$, and that this function reads its correct value on any actual satisfying word. It can depend on the seed. The first mask construction reads each old bit as an XOR.

Define

```math
                    \epsilon=12M\sqrt L\,2^{v+d-n/2}.           \qquad (4)
```

Except with probability at most $`\epsilon`$, every demanded equation evaluated at $`W_\omega(y)`$ holds for **all** $y$ satisfying its own old sublist. This conclusion is simultaneous over clauses and payloads.

To see this, consider a fixed slot, type and sublist. Let $B$ denote their joint selection event and write $`\beta=\Pr(B)`$. For any one accessible sign and any weight of magnitude at most one supported on $B$, form its expectation as a vector indexed by all $y$. Its squared Euclidean norm is at most $`\beta`$. Indeed the pointwise fixed sign in (1) does not change that norm. Condition the weight, including the public sign, on the variable part of $P$, absorbing the constant bit into the sign. The vector of expectations is the normalized Walsh transform of these conditional means. Orthogonality and conditional Jensen give the bound. In particular this argument allows selection based on the whole row.

On the set of $y$ satisfying the sublist let $p(y)$ be the probability of $B$ and failure of the demand at that payload. By (2) its Euclidean norm there is at most $`3\sqrt\beta`$. For (3), split payloads according to the two possible values of the remainder in the exceptional pair. For each class the agreement test has a single public weight, so the norm over both classes is at most $`3\sqrt{2\beta}`$.

For a fixed seed, the failure indicator is an affine equation evaluated on the wires and hence has binary degree at most $d$. If it occurs anywhere on the allowed set, fix the touched old variables to those values. A nonzero function of degree at most $d$ on that subcube is one on at least a $`2^{-d}`$ fraction. For example take a monomial of highest degree, then sum over its variables modulo two for each fixing of the others. Thus at least $`2^{n-v-d}`$ payloads fail on such a seed. Summing $p(y)$ and applying Cauchy–Schwarz bounds the probability of $B$ and any such failure by $`3\sqrt{2\beta}\,2^{v+d-n/2}`$. Sum over sublists, using $`\sum\sqrt\beta\le\sqrt L`$ at each slot and type, then over both types and all slots. This proves (4).

### The degree paid by a surviving print

Take a seed outside this exception with $`h\le H`$. The true extension satisfies the demands, so inconsistency is impossible. Work over the binary field modulo the Boolean equations. By static cost $k$ for a polynomial we mean a sum of products of old clause violations with polynomials, each product charged the multiplier degree plus the original violation degree, at most $k$ before Boolean reduction.

A function of degree at most $d$ that is zero whenever a sublist on $v$ variables holds has static cost at most $d+v$. Split by the exact pattern on those variables. For each failing pattern factor out the violation of one failed old clause from its indicator. The other pattern literals multiply the function restricted to the pattern. The bound follows term by term. In particular every demanded equation's discrepancy has this cost. The actual violation of a clause set aside has cost at most $3d+v$ by the same argument. For a single old owner clause, a nonzero function supported on its forbidden corner already factors into that clause's violation times a polynomial in the other variables, preserving the degree. In particular degree at most two cannot give a nonzero discrepancy there at all.

Choose $h$ residual names $Z$ as independent coordinates of the projection on the demanded affine space. For every $`z\in\mathbb F_2^h`$ let $I_z$ indicate that $`Z(W_\omega(y))=z`$. This has degree at most $hd$. On the slice given by the demands and $Z=z$, every residual name is fixed. Call the affine readout of the old bit minus its true value $U$. We claim that the function $U(W_\omega(y))$ has static cost at most

```math
                          (h+3)d+v+1.                          \qquad (5)
```

On a slice satisfying all residual clauses, $U$ vanishes there, so it is a linear combination of the demand discrepancies and the coordinates of $Z-z$. After substitution multiply by $I_z$. The latter coordinates drop out and the cost is at most $`(h+1)d+v`$.

On a slice failing a residual clause, its three false-literal indicators all equal one throughout the slice. Thus one minus each is a linear combination of the same equations. Write $V$ for the product of those three indicators. After substitution and multiplication by $I_z$, the telescoping expansion of $1-V$ uses at most two extra wire factors per demand discrepancy. Both $`I_z(1-V)`$ and $`I_z V`$ therefore have cost at most $`(h+3)d+v`$. Adding gives $I_z$ at that cost. Multiply by the substituted $U$, which is the old bit minus its true value on every formal payload and therefore has degree one. Summing over slices gives the stated cost for the old pin. The calculation can use exponentially many terms and asserts only a degree upper bound.

### Contradiction on a unique old input

Take one [hard activation block](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance) with no fillers. Use its [three-matching graph](what-a-rejected-prefix-proves-about-the-unfinished-clauses.md#a-live-source-hiding-an-impossible-branch). Relax the one collision missed by the specified assignment with a new literal $a$, and require that assignment by implications when $a=1$. Pad every binary clause by the two opposite signs of another existing name. This has one solution with $a=1$, which is easy to write down. Setting $a=0$ removes the implications and leaves the functional pigeonhole contradiction. If the readout above is for $a$, its static pin certificate restricts to a refutation. If a padding literal remains, absorb it into the multiplier, which does not increase the charge. Multilinear products can be expanded and multiplied one variable at a time within that cap.

[Mikša and Nordström, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) excludes polynomial calculus degree at most $`2u/15`$ here, since the left degree is three and the boundary expansion at least $4/5$ through $u$ pigeons for $u$ linear in the number of holes. There is no onto requirement. Thus the construction cannot have $`\rho\gt\epsilon`$ and $`(H+3)d+v+1\le2u/15`$ on this input. For example polynomially many local choices, constant degrees and locality, and logarithmic residual dimension are excluded. This is a failure even on an easily solved input. It places no restriction on a sampler that solves the old formula and verifies both actual words.

## Direct calibration and failure on the masked grammar

Use one old clause on the first three bits, forbidden at zero. Draw three uniform affine rows. When their variable parts span exactly the three old coordinate forms, orient the three readings so the all-zero old corner gives three zeros. The clause on the readings is then true on every solution. This is exactly the event that the allowed old subcube complement has a smaller image than the full cube under the three rows. Indeed an entire fiber must be fixed to the three forbidden bits. Its direction kernel must annihilate those bits, forcing the row space. The event has probability $`168\cdot2^{-3n}`$ by counting ordered bases.

For any of the six terms prescribe its row to be the actual first root row, sampling the two free rows and solving for one. Use the oriented sign of the proposed root bit on the event and zero otherwise. Conditional on the event the three true readings are uniform nonzero, so the signed gap is $`-24\cdot2^{-3n}`$ for each term. This is real, but far too small. The [checker](../experiments/asking_for_odd_truth_at_a_genuine_address.py) at dab2ee862 verifies all 32,768 draws per term at four old bits. There are 1,344 hits and 576 even counts per legal old word. For the [two checked physical rows](the-cost-of-selecting-a-restriction-on-the-actual-pair.md#checks-on-the-signed-formula) the respective means at fixed row are $`-3/32`$ and $`3/32`$. The gap after averaging over all rows is $`-3/512`$.

In the [three-mask attempt](a-guess-at-any-reprinted-site-for-the-genuine-address.md#reprint-the-old-instance), every XOR scope already has odd literal count on each of its clauses. Copies can demand opposition of the first two signed literals. The structural majority and NAE clauses use a common mask. Each complementary pair has exactly one even count. The singles average to zero while the pair signs, which lose the common mask, account for all of (2). Keeping only the affine chain demands leaves every old payload and every majority output free. On the four-bit example the 30-site, 136-clause tests have 32 even clauses and 4,096 residual classes on each of three seeds. The checker also exhausts the 65,535 nonzero four-bit functions for the one-owner support comparison.

[Lean 4.19 at trust zero](../lean/SixSignsOnTheGenuineClause.lean), b9a43eefe, checks (2), the two-bit identity in (3), squared norm under an orthogonality hypothesis and the six-term Cauchy–Schwarz bound, using only standard axioms. Conditional sampling, the static proof transfer and the general search remain handwritten. The open operation is acquiring sufficient fresh signs outside this local low-degree obstruction.
