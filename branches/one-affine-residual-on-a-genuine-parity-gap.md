# One affine residual on a genuine ordinary gap

A single stored parity can change the size of a named-bit refutation from exponential to linear on a connected family satisfying the original ordinary loss promise. On its negative instances every word loses at least $7/64$ of the proper ternary clauses. The family is recognizable from the signed rows and has a polynomial-time SAT decider. The short proof queries only individual source bits, stores at most one non-coordinate affine equation per state, and verifies every transition by ordinary binary linear algebra. The longer lower bound allows the literal-cube proof states to merge and forget.

Linear clauses and resolution over parities are established proof-complexity models. Efremenko, Garlík and Itsykson study a regular variant in their STOC 2024 paper, originally ECCC TR23-187. Here the comparison fixes the queries to individual bit names, charges the support of the stored equation and retains the original ordinary loss threshold and both native printers. It gives a counterexample to transferring this project's literal-cube lower bound through a change of state representation. [Authors' report and revisions](https://eccc.weizmann.ac.il/report/2023/187/)

## Building and pricing the promise

Take the compressed connected scopes of the eight-row-join construction. Write $m$ for their count and $q$ for the used raw sites. They have bounded occurrence, growing incidence girth before reprinting, $`q/m\le1/510`$, and small-set expansion of at least $15/8$ sites per row through $`\lfloor\beta n\rfloor`$ rows. For **any** assigned parity right sides they support degree-$`2k`$ Boolean moments for $`k=\lfloor\beta n/32\rfloor=\Omega(m)`$, satisfying every parity equation with admissible multipliers. Every positive atom on $`j\le k`$ raw sites has probability at most $`2^{-7j/15}`$. These statements use expansion of the compressed check system. [Original construction, signed moments and atom estimate](linear-degree-zero-loss-on-the-printed-five-row-gap.md)

For each scope $C$ choose a fair independent bit $`b_C`$. Print four proper signed ordinary clauses, one for each forbidden raw corner of parity different from $`b_C`$. An assignment failing the parity loses exactly one of those four rows. Conditional on the entire scope system, any fixed word fails $`\mathop{\mathrm{Bin}}\nolimits(m,1/2)`$ parities. Hoeffding's bound and a union over all raw words put the probability of an assignment losing fewer than $7m/16$ at most $`2^q e^{-m/128}=o(1)`$. Thus with probability tending to one the ordinary input of $s=4m$ clauses has minimum loss at least $`7s/64>3s/32`$. For a positive comparator choose $`b_C`$ from any raw word. All its four-clause groups are satisfied. The literal source is connected with bounded occurrence. The four clauses sharing one scope introduce incidence four-cycles. The growing-girth assertion applies only to the compressed scopes.

Every ordinary clause of a group has the same odd-literal equation, exactly the requested parity. The signed small-set functional therefore satisfies all its forbidden-corner localizations. Apply the known affine substitution separately to the private names of each literal block at a fixed common anchor. It preserves the degree on either actual native printer, including the four distinct blocks per parity scope, and preserves the raw atom bound. The pointwise native minimum is the ordinary minimum. Consequently the hypotheses of the distinct-residual-cube theorem hold here. For $`d\le(1-\delta)k`$ its literal pin-cube refutations require $`\exp(\Omega(s))`$ distinct states. The certified restarted-query and aggregate-noise versions have the same exponential order under their respective degree and edge conditions. [Distinct literal states](distinct-residual-cubes-in-named-bit-sos-refutations.md) · [Noisy query scope](noisy-certified-transitions-in-named-bit-refutations.md) · [Native pointwise theorem](../lean/FiveRowLoss.lean)

## A uniformly generated short proof

Group the input by the three absolute variable names. Check that each group contains precisely four distinct corners of one wrong parity, allowing arbitrary row and literal orders. This recovers a binary linear system $Ax=b$. Gaussian elimination either returns a raw solution, or returns a contradictory dependency of $`r\le q+1`$ distinct rows with

```math
             A_1+\cdots+A_r=0,\qquad b_1+\cdots+b_r=1 .
```

For example, keep source-row provenance with each pivot and combine only the current row with linearly independent inserted rows. All computation is polynomial in the signed input size. A recovered word on the positive side extends through either actual printer by the explicit local attaining section.

Before checking row $j$, a proof state contains just

```math
       (A_1+\cdots+A_{j-1})x=b_1+\cdots+b_{j-1}.
```

Starting at the empty equation, query the three raw names of row $j$ one at a time. The two-bit prefixes retain the incoming equation. For each of the four wrong corners, go to a leaf retaining only those three literal pins. Its own ordinary clause is false. On either native print a level-20 local law on the clause block under the three pins precludes zero loss. For each right corner the incoming equation and the three answers imply the new prefix equation by addition over $`\mathbb F_2`$. All such continuations use the same next node and can discard the answers. At the last step the next equation is $0=1$, whose empty affine solution set is directly verifiable. This terminal cannot be reached by a consistent assignment.

There are $1+2+4$ query states and four failed-corner leaves per row, followed by the empty-affine-set leaf, for **$`11r+1`$ states**. Every arc can be checked by solving the predecessor equations plus its answer and the negation of each successor equation. This tests literal implication over the whole Boolean cube. It does not assume the input has no satisfying word and never queries the value of a dense parity. The dense equation is the stated meaning of the proof node. The code emits and independently checks that meaning. [Recognizer, compiler and verifier](../experiments/one_affine_residual_in_a_parity_refutation.py)

The contradiction has $`r>\lfloor\beta n\rfloor`$ by small-set expansion of the compressed system. At a prefix of $`j=\lfloor\beta n\rfloor`$ dependency rows, in **any** ordering, at least $3j/4$ sites have odd multiplicity. Indeed at least $`2|V|-3j\ge3j/4`$ used sites have degree one. The stored prefix mask at this stage has linear support.

## The amount of affine information required

Allow a state to specify any consistent system of affine equations on the named bits. Remove individually forced coordinates by substitution. Omit free coordinates occurring in no remaining equation. On the $w$ remaining coordinates let the system have rank $p$, and put $`\nu=w-p`$. Its state is the union of exactly $`2^\nu`$ literal cubes obtained by enumerating the allowed assignments there and retaining the forced coordinates. A literal-only state has $`\nu=0`$; a single parity on $`w\ge2`$ remaining sites has $`\nu=w-1`$.

For this comparison assume named-bit transitions are affine inclusions after adding the answer. An empty state is verifiable by elimination. A nonempty leaf must supply, for each expanded cube, a degree-$`2d`$ refutation under those pins; in particular the short proof's reached leaves use only a falsified original clause. Expanding an internal state gives at most $`2^\nu`$ ordinary nodes. A consistent expanded parent cube and answer just pins named coordinates. A parity equation holding on that entire cube cannot involve an unpinned coordinate, since flipping it changes the parity. Thus the branch determines all the coordinates used by the child's equations and belongs to one of its expanded cubes. This is a valid literal-cube proof with at most $`\sum_v 2^{\nu(v)}`$ nodes. Empty successor cases can be pruned as inconsistent answers.

Writing $B$ for the finite literal lower bound from the random restriction theorem gives $`\sum_v 2^{\nu(v)}\ge B`$ and

```math
               \max_v \nu(v)\ \ge\ \log_2 B-\log_2 N
```

for $N$ original states. Hence any polynomial-size proof in this richer model must encounter $`\nu=\Omega(s)`$ on the growing negative family at the indicated leaf degrees. In particular one affine equation of sublinear support per state, alongside any number of literal pins, cannot realize the short proof. The explicit dependency scan attains linear maximum support using only **one** such equation. This resource bound concerns the coordinate-pin expansion of the stored affine sets. A general SAT decider need not furnish any of these proof states.

## Finite original-promise fixture

A 32-vertex cubic prism with one odd charge shares exactly one site with all 560 ternary scopes on 16 sites with fixed seeded signs. The joined input has 63 raw sites and 2,368 ordinary rows. Exact Walsh enumeration on all 65,536 dense words gives minimum 231 with either value of the shared bit. The odd prism must lose one parity, and for each shared bit every one of its 32 vertices can absorb the sole defect, as checked by elimination. The joined optimum is therefore **232**, above its promised cutoff **222**. Both anchors on both native prints attain 232 on the two optimizing words, checked across 416,768 printed rows. Its 353-state proof passed 1,536 independent affine-containment and leaf checks. This is a separate finite fixture with short incidence cycles. The asymptotic gap and distinct-state lower bound above use the expanding compressed family.

Six prism lengths through 256 check vertices produced 4,208 combined states and 18,336 containment and leaf tests. On additional shuffled signs and ports the checker verified 14,880 proof tests, 992 negative query paths, 25 satisfying recovered words and 112 malformed groups. The genuine one-forbidden-corner high-girth formula does not enforce its stronger parity row from each ordinary clause; the dependency scan relies on that inference. [Reproduce all finite tests](../experiments/check_one_affine_residual_in_a_parity_refutation.py)
