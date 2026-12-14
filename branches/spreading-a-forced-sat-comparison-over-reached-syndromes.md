# Spreading a forced SAT comparison over reached syndromes

**Absolute min-entropy can be linear in the full file length and still carry a forced SAT answer.** On the [unchanged regular cubic compiler](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md), both arms of the comparison have at least $0.063N$ bits each. With a larger field, longer chains and a wider public padding they have at least $0.13N$ bits each. Every row and column still has exactly three ones. The delay remains exactly $t=N/8$. The marker changes just one displayed sign.

Two computational results hold at either stated entropy floor, on the corresponding publicly generated family.

* Suppose a uniform polynomial quantum operation on a supplied syndrome register implements the protected phase to trace distance at most $1/10$ on every supported state of that min-entropy, allowing a retained reference. Then $`\mathrm{SAT}\in\mathsf{BQP}`$.
* The same follows for a uniform polynomial private disclosure compiler correct to that accuracy on high-entropy callers alone. Entropy here means the min-entropy of the **ideal** common prefix in the syndrome basis, immediately before the choice of class. It suffices to require the continuation that reads the entire file, for both classes. The lower direction requires written circuits with controlled inverses of their purifications, as in [the original interface](what-it-costs-to-switch-an-affine-prism-file-in-private.md).

Ordinary quantum SAT suffices for both operations even without the entropy promise. Thus each restricted existence assertion is equivalent to $`\mathrm{SAT}\in\mathsf{BQP}`$. The analogous exact assertion uses $`\mathsf{EQP}`$ in the parent's exact gate convention. Under the external premise $`\mathsf P=\mathsf{BQP}`$ either efficient bounded-error operation would imply $`\mathsf P=\mathsf{NP}`$. This does not establish either existence assertion.

These are **absolute** entropy floors. In the original layout the [typical-syndrome reader](the-protected-phase-on-uniform-reached-syndromes.md) tolerates a small loss from the log of the entire reached set. The distributions constructed below are much smaller. For example the pair-reduced ball bound there gives more than $0.54N$ bits for the uniform law on distinct reached syndromes, on the large original layouts.

## Public weights and the first packet

Write $M$ for the printed matrix of size $N$, $p$ for its mark, $`\sigma`$ for the announced SAT syndrome, and $`w=M^\top x+h\mathbf e_p`$ for the file given a uniform seed $x$ and class $h$. At a satisfiable forced step the parent supplies the following facts.

1. A selection has a physical lift $e$ of syndrome $`\sigma`$. Its dense word is an encoded pure cube, of weight at most $B/8$, $B=Q^6$. The lift is short and $`e_p`$ is the forced bit. The computation knows $`\sigma`$ without knowing $e$.
2. The dense component of any solution of that syndrome is a normalized encoded tensor, hence nonzero. The component at syndrome zero is homogeneous. The marker is protected, so $`f(Mu)=u_p`$ on all words of weight at most $t$. As before, skip a zero or row-space offset by direct elimination. After this check the marker has a nonempty odd kernel fiber.

Recall the exact counts. Each original bit has $R$ copies per core, and the remaining running parities and mark number $A$ per core. Put $G$ equal to the number of five-place groups and $D=2(RB+A)+5G$. The original chain length is $`k=\lceil128D/B\rceil`$ and $N=kB+8D$. Each included dense position has $k$ chain copies. The omitted $B/Q$ positions are the zero forms in the first mode. The circulant pad length is $P=kB/Q+7D$. The construction has $`RB\ge128A`$, $`D\ge32B`$ and $`k\ge4096`$.

The two cores together use weight at most

```math
 RB/4+2A\le17D/128.
```

Consequently $`t-|e|\ge111D/128`$. The circulant kernel satisfies $`u_{i+2}=u_i+u_{i+1}`$, so every word has period dividing three. For length divisible by three the rank is $P-2$. Otherwise the only cyclic solution is zero and the rank is $P$. In either case the first $P-2$ columns are independent. Thus one preliminary choice is to take any $`\lfloor111D/128\rfloor`$ of those columns and shift by their sum. Distinct choices give distinct shifts. The two arms are disjoint because the public nonzero right hand side lies outside the pad. There are more than $`2^{0.027N}`$ choices by the binomial mode bound, using $`P-2\ge7D-2`$ and $`N\le(136+1/32)D`$. The following construction uses more of the file.

## Both arms with one translated pattern

Write $K=k+2R$. Reserve $k$ pad slots for each omitted position, so all $B$ positions have $K$ copies. This is a bookkeeping convention for the two relevant fibers. On either fiber the omitted bits vanish in both cores and in the displayed lifts. Elsewhere on the pad, reserve the last two slots to remain zero in all translations. Leave the $2A$ auxiliary core positions untouched, including both markers. Among the five places of a zero group allow its three forced taps and one of its two equal free bits. This gives

```math
 J=N-KB-2A-G-2
```

available helper slots where each genuine lift is zero. In each block of length $K$ independently choose $`b\lt K/2`$ slots, and in the $J$ helpers choose $c$ slots. Write $a$ for the resulting binary shift. If $v$ is the number of ones in the dense word, the translated weight on the blocks is **exactly** $Bb+(K-2b)v$. The costs on both arms therefore satisfy

```math
 |a|=Bb+c,\qquad
 |a+e|\le KB/8+3Bb/4+2A+c.
```

We choose $b,c$ to make the latter at most $t$. This is a simultaneous guarantee for every real selection. It uses no prediction of a true block.

Take the two syndromes $Ma$ and $`Ma+\sigma`$. They have marked bits zero and $`e_p`$ respectively. All these addresses, across both arms and all ranks, are distinct. Indeed a difference of translations giving syndrome zero or $`\sigma`$ must vanish on the circulant since its last two pad positions are zero. In the other positions it must repeat a dense bit on each length-$`K`$ block by the endpoint and core equations. This holds also for the omitted positions because the dense solution is in the tensor image. But fewer than $K$ positions per block can differ. The dense part is therefore zero, impossible on the normalized arm. At syndrome zero the core is now zero, the tapped bits are forced and the unused member of each pair pins the other. Hence the shifts were identical.

Use a power-of-two sublist independently in each block and the helper region. With $`d(n,i)=\lfloor\log_2\binom ni\rfloor`$, the number of uniform bits per arm is

```math
 m=B d(K,b)+d(J,c).
```

Prepare the $m$ coins coherently and retain them. Unrank subsets by comparing with the number of completions that include the next site. Pascal counts and all working integers have polynomial length. The announced checks and the printed layout determine the two syndrome addresses reversibly. The classical list is never materialized.

### Finite floors and size of the enlarged instance

For the original counts choose $`b=\lfloor7K/800\rfloor`$ and $c=0$. We need $`3Bb/4\le D-RB/4-2A`$, whose right side is at least $111D/128$. The left side is at most $(3/4)(7/800)(129+1/32)D$. Write $`h_2`$ for binary entropy. We have $`b/K\ge0.0085`$ and $`(1+\log_2(K+1))/K\le14/4096`$. The binomial mode bound yields

```math
 m/N\ge(16/17)\big(h_2(0.0085)-14/4096\big)>0.063 .
```

For the wider version let $Q$ be the least power of four at least $65536L^2$ for $L$ labels. This retains the original field encoder and triple orbits. The [marked cubic bound](protecting-a-forced-prism-sign-with-three-tensor-indices.md) gives relative weight at least

```math
 d_*=(9/32)(1-L/Q)^3
```

for any odd dense kernel word. Take $k=B^2$ and $`t=\lceil d_*KB/2\rceil-1`$, $N=8t$. Keep the regular core, chains and zero groups and use the final circulant to reach exactly this length. Both cores repeat the dense bits, so the physical marked distance is at least $`d_*KB>2t`$. An odd kernel direction still lifts. The sizes are polynomial, with $`B=O(L^{12})`$ and $N=O(B^3)$.

Here $`4d_*>1.12491`$ and $`1.1249\le N/(KB)\le1.125`$. For explicit overhead bounds, at most $B$ nonempty independent checks and one offset give $`A\le2B^2`$, $`R\le300B`$ and $`G\le RB+A+B+B/3`$. Hence $`D\le3000B^2`$. At $`B\ge64^6`$ there is room for all the omitted slots, the two pad reservations and every term of $D$. In particular $`2A/(KB)<10^{-5}`$ and $`0.1248\le J/(KB)\le0.125`$. Take $`b=\lfloor0.01985K\rfloor`$, $`c=\lfloor0.0055J\rfloor`$. The excess cost divided by $KB$ is bounded by

```math
 (3/4)0.01985+0.125(0.0055)+10^{-5}<0.1249/8.
```

After flooring, $`b/K\ge0.0198`$ and $`c/J\ge0.00549`$. The two mode and rank-rounding penalties together are below $`10^{-4}KB`$, since $`K\ge B^2`$ and $`J\ge0.1248KB`$. Thus

```math
 m/N\ge
 \frac{h_2(0.0198)+0.1248h_2(0.00549)-10^{-4}}{1.125}>0.13 .
```

## Why the comparison returns the ordinary answer

Let $z$ denote the retained rank string, $`a_z`$ its mask, and $`\beta=e_p`$ the hidden answer. At the instant of phase application take a supplied state

```math
 2^{-(m+1)/2}\sum_z |z\rangle
 \big(|0\rangle|Ma_z\rangle+|1\rangle|Ma_z+\sigma\rangle\big).
```

Every address is reached. Its syndrome measurement has min-entropy $m+1$, and each arm conditioned on its control has min-entropy $m$. This assertion concerns the distribution in that basis, without conditioning on the retained rank. The circuit computing these addresses uses just $M$, the generator parameters and the public target. On the ideal output uncompute the addresses. The control has relative phase $`(-1)^\beta`$ for every rank. A Hadamard measurement returns $`\beta`$. A trace-distance perturbation of at most $1/10$ loses at most $1/10$ success probability. A common unknown global phase cannot erase the relative sign.

### The private circuit need see only a legal prefix

The supplied state above and the unknown implementation's private memory are separate registers in separate models. In the private model use the ideal uniform file seed and measure the entropy promise at the cut in its Walsh basis. The circuit must work for every such caller, including polynomial-size caller circuits containing a fixed classical schedule as data. In particular a caller may retain its rank register and a control qubit. All active queries use minus answers, padding to $t$ with plus answers as needed. For the comparison use the schedules $`a_z`$ and $`a_z+e`$ controlled coherently by this qubit. Their ideal syndrome distribution is exactly the one just counted. The latter schedule is used only in the **correctness argument** for the private circuit. It may contain a fixed real lift $e$. We do not generate it in the ordinary decision algorithm.

Let $`\Phi_0,\Phi_1`$ be the states of the rank and private system on these two branches of the actual common prefix, with any randomness purified. Keep the branch qubit outside those states. Generate addresses and responses unitarily and undo their preparation on each query. In particular the two isometries use the same outer registers. The procedure may keep all response work on the caller side, and use a fresh response ancilla on every query, making no assumption that a faulty implementation restored it. In the ideal experiment the controls are the only branch record besides the phase. Unused and returned ancillas have their fixed initial states after undoing preparation.

For each class $h$ let $`V_h`$ be the independently purified continuation that reads the full file in order. Solve $`Ml=\sigma`$ once by ordinary elimination. No weight limit is placed on $l$. On the disclosed file apply

```math
 D_h(w)=(-1)^{l\cdot w+h l_p},\qquad U_h=V_h^\dagger D_h V_h .
```

On an honest file the exponent is $`x\cdot\sigma`$. In particular the correction $`h l_p`$ is needed even when the representative is long. The two scheduled file characters have product $`(-1)^{x\cdot\sigma+h\beta}`$ for every rank. Multiplying by the corrected character eliminates the file seed. Equivalently, measuring the external control in the Hadamard basis and multiplying its sign by the corrected character has ideal value $`(-1)^{h\beta}`$. This observable is on the caller and its received bits. The assumed full trace guarantee therefore implies

```math
 (-1)^{h\beta}\mathop{\mathrm{Re}}\nolimits\langle\Phi_1|U_h|\Phi_0\rangle
 \ge1-2\epsilon .
```

Pad suffix work to a common space. The [two-disclosure interference argument](protecting-a-forced-prism-sign-with-three-tensor-indices.md#recovering-one-sign) now uses just the known schedule $`a_z`$. Generate $`\Phi_0`$, apply the two controlled $`U_h`$ and measure their control in the Hadamard basis. The probability of $`\beta`$ is

```math
 \left\|\frac{U_0\Phi_0+(-1)^\beta U_1\Phi_0}{2}\right\|^2
 \ge (1-2\epsilon)^2 .
```

This is at least $0.64$ at the stated accuracy. Both suffixes are explicit polynomial-size reversible circuits. Their ordered reads, inverses, control, ancillas and the linear solve all count. The unknown private state need not represent a literal syndrome. No black-box inversion of an external device is used.

For either model follow the [forced-bit reduction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md). Rebuild the instance after each input choice. Forced steps have the stated success bound. At a flexible step either answer preserves satisfiability even if the distance promise is violated. Use total polynomial clocks on every input, with fixed defaults on malformed instances. Amplify forced steps by $`O(\log(2+v))`$ independent trials for $v$ variables to keep the probability of the first lost extension below $1/4$. Check the final assignment literally. An impossible instance never passes. Exact operations need one trial. Conversely, ordinary quantum SAT suffices for the short-word predicate and a clean phase by the original proof, even on the enlarged generated layout.

## Optimality for shifts keeping every lift short

Here is a narrower optimality statement which allows **arbitrary** supports of the translations. Require that each proposed physical shift $a$ keeps $a+e$ within weight $t$ for every standard real selection lift $e$ of the same input. The shift itself must also fit. An address attained by some unrelated short representative imposes a weaker condition. This upper bound does not cover that weaker test.

Use both orientations of the [forced four-vertex example](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md). Append a growing list of freely choosable primary inputs, with their consecutive two-label blocks. Circuit inputs can be unused. The [signed constructor](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py) with a positive input count and empty added formula realizes these variable blocks. A real assignment extends by every string of these bits. Extend the false normalized tensor by using one fixed label in each new block, namely substitute the old common block sum for this label and zero for its sibling. This preserves conflict zeros and all block sums. The marked kernel therefore stays nonempty. Use systematic checks for the original layout and retain the public label order before encoding.

Put $`\nu=\log_2 Q`$. Given a uniform free input string, a scalar encoder row at field point $u$ with binary functional $j$ is an affine bit in that string. Its free coefficients are

```math
 \left(j\big(u^a(1+u)(u^2)^i\big)\right)_{0\le i\lt s},
```

where $a$ is the first free label position and $s$ the number of free inputs. At all sufficiently large sizes $`s\ge\nu`$. Outside the proper subfields the first $`\nu`$ arguments form a binary basis. Indeed squaring is an automorphism and the leading multiplier is nonzero. Thus the largest atom of the coefficient vector over a uniform encoder row is at most $`1/Q+\nu/\sqrt Q=o(1)`$, including the possible proper subfields. For three independent rows the probability of dependent free coefficients is at most seven times the largest atom by exposing them successively. At each independent triple the three actual encoded bits are fair and independent as the free inputs vary. Consequently all but $o(B)$ of the dense positions have activation probability exactly $1/8$ over these **real** selections.

One may compress each pair of identical tap-helper columns to their parity, reducing the weight on every translated genuine lift. The $2A$ auxiliary positions, the two reserved pad positions and the exceptional dense blocks account for $o(N)$ places on the two layouts below. Count any reduced mask by its densities $`\lambda`$ in the $KB$ repeated positions and $`\mu`$ in the $J$ helper positions. Averaging the weight bound over real selectors yields

```math
 (3/4)KB\lambda+J\mu\le N/8-KB/8+o(N).
```

There are polynomially many density pairs. At a pair the number of possible masks, hence distinct syndrome shifts, is at most $`2^{KB h_2(\lambda)+J h_2(\mu)+o(N)}`$. This bounds min-entropy by log support even for a nonuniform sampler. The matching construction uses $b$ and $c$ approaching the same rates from inside the feasible region. Choose the finite parameters by maximizing the actual rank bits subject to the simultaneous cost test, trying at most $(K+1)(J+1)$ integer pairs. Integer rounding and each independent dyadic truncation lose $o(N)$ bits since $K$ tends to infinity.

For systematic checks the [actual core asymptotics](the-protected-phase-on-uniform-reached-syndromes.md) give $(KB,J,N)/(RB)$ tending to $(898,53,952)$ with translated slack in these units tending to $27/4$. For the wider layout $(KB,J,N)/(KB)$ tends to $(1,1/8,9/8)$ with slack $1/64$. The limiting maximum of

```math
 \frac{Xh_2(\lambda)+Yh_2(\mu)}{Z},
 \qquad (3/4)X\lambda+Y\mu\le C
```

has $`\lambda=v^3/(1+v^3)`$ and $`\mu=v^4/(1+v^4)`$, by strict concavity and the cost ratio. Take the unique $`0\lt v<1`$ giving equality. The two limits for $(X,Y,Z,C)$ as above are **0.076523285069…** and **0.130775231331…** bits per printed position. These limits concern the choice of translations preserving every real lift on this input family. They do not bound a general phase algorithm, a different representation of the syndrome, or an encoding that changes the dense code.

## Literal checks

[Public rank map](../experiments/packets_of_translated_protected_sat_syndromes.py) and [checker](../experiments/check_packets_of_translated_protected_sat_syndromes.py), signed b958d4e7. Run the checker with Python 3 and NumPy. Its clean archive and the earlier uniform-syndrome and inner-product checkers all passed. The miniature uses the [two-bit linear-form control](reading-inner-product-from-one-protected-regular-syndrome-bit.md) with exact marked dense weight 18 out of 64. It exercises actual translated syndromes and disclosures, including a longer physical chain. It does not expand the asymptotic SAT encoding.

| Printed checks | Allowed calls | Marked distance | Rank bits per arm | Known calls | Comparison calls at signs zero and one |
|---|---|---|---|---|---|
| 1,130,296 | 141,287 | 299,846 | 86,049 | 10,630 | 141,270 and 141,272 |
| 4,721,176 | 590,147 | 1,180,298 | 615,113 | 86,142 | 589,902 and 589,904 |

The two public targets on the miniature come from the announced final check positions, before computing either hidden lift. A separate comparison verifies reach with the corresponding true word. Each run uses one rank string per target for the literal replay. The count of all ranks uses exact binomials. Two linear representatives, both choices of class and three seeds at each target gave 48 character comparisons. Omitting the correction caused twelve errors. The archive also checked 2,673 lexicographic ranks, every pad word through length fifteen starting at three, and exact triple counts for four field widths. At degree eight, 265,231,916,236,800 of 281,474,976,710,656 triples had independent free coefficients. Rational interval checks bracket both entropy optima to $`10^{-12}`$.

[Lean](../lean/TranslatedPrismPackets.lean), signed 6fea5665, verifies the block price in `perSlot`, `blocks` and `simultaneous`, the exclusion of a full difference block in `noAlias` and the long-representative identity in `relativeSign`. Use the pinned Lean 4.19.0 in a clean directory with `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` on `ShortParityBoundary` and `TranslatedPrismPackets` in order. The five new reports use at most `propext` and `Quot.sound`. The embedding in the regular layout, the entropy comparison and the reversible circuit argument remain separate.
