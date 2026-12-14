# Reading a mounted witness after a sweep with shared quantum memory

A qubit reused throughout the ordered sweep can make the verified success exponentially higher than replacing it by fresh coins. On the tested connected family classical propagation gives the exact same output distribution.

More generally **logarithmic coherent memory still permits classical listing of every heavy output word**. At each step allow arbitrary controls reading all other source bits. Allow the step to mix the current bit and the entire shared memory coherently, repeatedly within the step. The memory can finish entangled with the answer. Even a separate discarded label at every step is allowed under a trace bound below. The initial joint state must be computationally tractable. The model and the required public data matter.

## Exact interference on the original source

Use the [connected signed formulas and the same canonical lift](testing-connected-witness-moves-across-mounted-copy-cycles.md#connected-example) at `938d3185` with $`n=2m`$ bits in alternating order. Let $`h_j`$ be the prescribed XOR across consecutive positions $j$ and $j+1$. Include all other edges and the two final clauses in verification.

Initialize the first bit in $`|+\rangle`$ and the rest to zero. Start a single work qubit in zero. At each position except the last, perform a Hadamard on the work qubit, then apply the sign $`(-1)^{b(x_j\oplus h_j)}`$ at work value $b$. At the **next** position first apply a Hadamard to the same work qubit and exchange it with the current zero input. Then use this new source bit to start the next link, if any. Grouping operations this way touches each source bit in just one step. The two paths to transmitted bit $u$ have total amplitude

```math
 \frac{1}{2}\sum_{b=0}^1(-1)^{b(x_j\oplus h_j\oplus u)}
   =[u=x_j\oplus h_j] .
```

The work qubit is zero after each exchange. Replacing it between the Hadamards by a fresh fair bit or dephasing it there makes each transmitted bit independently fair. Dephasing just the first input leaves the original transmission law intact. Direct classical propagation from a single coin reproduces the clean law. It can check both roots instead to decide these formulas.

The following are terminal probabilities. Use $A$ for the number of satisfying source assignments. All solutions satisfy the spanning path.

| Input | Reused qubit | Dephased work or fresh coins | No move on this initial state |
| --- | ---: | ---: | ---: |
| Unique | $1/2$ | $`2^{-n}`$ | 0 |
| Two | 1 | $`2^{1-n}`$ | 0 |
| Inconsistent edge | 0 | 0 | 0 |

The no-move pair fails already on the unchanged tail, which contains an edge requiring unequal bits. Equivalently the first two columns are $A/2$ and $`A/2^n`$. The first comparison took 26 seconds from claim. At ten variables each of the two surviving words collects 512 signed histories.

On the physical machine extract the source using its positive data anchors and clear the canonical stations, apply the step and remount, resetting the extraction wires. Keep only the specified shared register and intended discarded records. The [physical clock comparison](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) applies verbatim with a new common polynomial padding. Unconditional verification in the uniform history multiplies the first table by $1/T$ for $T$ snapshots. The second time law multiplies it by $1/2$. The direct terminal trial has no time loss. All trials pay for initialization, controls, tape movement, clock and the entire verified word. There is no acceptance on NO.

## Model for the general comparison

Order $n$ source bits from one to $n$. The memory has dimension $D$, polynomial in the public input length. Its initial pure joint state with the source has amplitudes $a$ with efficient point evaluation and efficient sampling of their squared magnitudes, as in [Van den Nest, Lemma 3](https://arxiv.org/pdf/0911.1624#page=11). Entanglement is allowed. A quantum proposal must also prepare the state. No additional probe into a private register is supplied.

At step $j$ fix the other source bits to a context $c$. The joint operation on the target and memory is an isometry into target, memory and a fresh discarded register, without changing those controls. The discarded register is never accessed again. Denote by $`K^c_{y,b,e}`$ the block from old bit $b$ to new bit $y$ with discarded value $e$, suppressing $j$. This is a $`D\times D`$ matrix. For every pair of contexts and choices of bits, require efficient evaluation on a supplied matrix $B$ of

```math
 L^{c,c'}_{y,b,b'}(B)
      =\sum_e(K^c_{y,b,e})^\dagger B K^{c'}_{y,b',e}.
```

This uses actual amplitudes in a **common label basis**. Explicit matrices with polynomially many labels per step suffice. A polynomial-length sequence of gates on the current bit and shared memory with fresh discarded channels also works. Move the matrix backwards through those gates at the two contexts, then take the indicated input block. A large arbitrary temporary quantum computation need not supply that algorithm.

For each $j$ give a public polynomial-bit rational upper bound $`c_j\ge 1`$ with

```math
  \sum_{b,e} K^c_{y,b,e}(K^c_{y,b,e})^\dagger \preceq c_j I
   \qquad\text{for every context and output bit.}
```

In particular $`c_j=1`$ works for unitaries and for channels preserving identity in every fixed context. Measuring and forgetting a register in a fixed basis, or copying a Boolean control to a fresh label without erasing the control, is permitted. For a prefix of length $k$ write $`C=D\prod_{j=1}^k c_j`$. The running time below is polynomial when this quantity stays polynomial. All access and cost bounds must be uniform.

Sequentially coupling an ancilla to initially uncorrelated qubits has a [matrix product description due to Schön and coauthors](https://doi.org/10.1103/PhysRevLett.95.110503). Here the controls can read all untouched bits and the input can already be entangled. [Markov and Shi, Theorem 4.6](https://arxiv.org/pdf/quant-ph/0511069#page=12) remain available for low circuit treewidth. The [fresh oracle memory comparison](finding-distinguishing-oracle-addresses-through-a-small-quantum-memory.md) requires a different promise on every bank and excludes the accessible external entanglement used here. We require the actual ordinary step descriptions.

## Reverse diagonal sampling

Fix an output prefix $z$ and an untouched suffix $s$. An old index $i$ consists of the $k$ old bits and the initial memory basis index. For this suffix let $P$ be the effect of observing $z$ immediately after step $k$. It is the isometric pullback of the prefix projector, so $`0\preceq P\preceq I`$. Later steps preserve the prefix. The overall probability is

```math
   \Pr[z]=\sum_s\sum_{i,l}\Re\big(\overline{a(i,s)} P_{il}\,a(l,s)\big).
```

The same suffix occurs on both sides because it is unchanged and traced out at this cut. Different old memories and old prefixes can interfere.

**One entry.** Start with $B=I$ on the final memory. At steps $`j=k,\ldots,1`$ the two contexts are known. Both see the same earlier part of $z$. Each sees its own later old bits, then the same suffix $s$. Use the two old bits at $j$ and the specified $`z_j`$ in $L$ and replace $B$ by the result. Read the final entry at the two old memory indices. This gives $`P_{il}`$ by expanding the common discarded labels backwards. There is no sum over intermediate values of the old bits at earlier sites. They have already reached their specified output when a later gate runs. Memory indices are summed coherently.

**One draw.** Write $`p_i=P_{ii}`$. Starting again at identity, work backwards, this time drawing each old bit as it becomes necessary. At a nonzero positive matrix $B$ form both children $`B_b=L^{c,c}_{z_j,b,b}(B)`$. Use probabilities

```math
                   \frac{\mathop{\mathrm{tr}} B_b}{c_j\mathop{\mathrm{tr}} B}.
```

Return a failure symbol with any remaining probability. The trace hypothesis, cyclicity and positivity show this is a subdistribution. Continue with the selected child. At the end sample the old memory index proportionally to the diagonal. Traces cancel. Each old index $i$ has unconditional mass $`p_i/C`$. For the unitary case the matrix may instead begin at the projector onto a uniform final memory basis index. Each update then applies the adjoint block to a vector. Summing the resulting probabilities over the sampled final index gives the same law. This is the part that replaces the scalar reverse row at [938d3185](testing-connected-witness-moves-across-mounted-copy-cycles.md#reversing-the-row-of-an-ordered-pass).

## Estimator and sharp second moment

Draw $`(i,s)`$ from the initial diagonal. For that suffix draw $l$ by the preceding algorithm. A failure returns score zero **without retry**. For a success abbreviate $`a_i=a(i,s)`$ and set

```math
 \begin{aligned}
    q_{il} &= |a_i|^2 p_l,\qquad t_{il}=\Re(\overline{a_i}P_{il}a_l),\\[0pt]
    H_{il} &= C\,\frac{2t_{il}}{q_{il}+q_{li}} .
 \end{aligned}
```

Take the quotient as zero at zero denominator. Positivity gives $`t_{il}^2\le q_{il}q_{li}`$, so $`|H_{il}|\le C`$. The proposal mass is $`q_{il}/C`$. The score is symmetric. Averaging that mass with its transpose shows that the expectation equals the desired probability, including all suffixes.

A better cost follows from contraction. The same symmetrization gives

```math
 \frac{\mathbb E H^2}{C}
  =\sum_{s,i,l}\frac{2t_{il}^2}{q_{il}+q_{li}}
  \le\sum_{s,i,l}\frac{v_i+v_l}{2}|P_{il}|^2
  =\sum_{s,i} v_i(P^2)_{ii}
  \le 1 ,
 \qquad v_i=\frac{|a_i|^2}{p_i}.
```

Set $v_i$ to zero at a zero diagonal. Its entire row vanishes by positivity. For positive diagonals divide numerator and denominator by $`p_i p_l`$ and bound the harmonic mean of $`v_i,v_l`$ by the arithmetic mean. The last inequality uses $`P^2\preceq P`$ and normalization of the initial state. Thus $`O(C\eta^{-2}\log(2/\delta))`$ draws suffice for additive error $`\eta`$ at failure probability $`\delta`$. Use a median of independent means with constant group failure below one quarter by Chebyshev's inequality.

**Sharpness for these trials.** Swap $k$ uniform superposed old bits with $k$ initially zero memory bits and query the zero prefix. Here $`D=2^k`$. The final prefix is certain. On the initial memory-zero subspace the effect is identity, each diagonal one. The reverse draw samples a uniform old string and returns memory zero. The score is $D$ precisely if the two old strings agree, zero otherwise. Its second moment equals $D$. With $`o(D)`$ independent draws the empirical mean is usually zero. At $`k=O(\log n)`$ extend by idle source bits. For a one-dimensional memory and a new discarded label resetting each bit to zero, take $`c_j=2`$ at each reset. The same example has $`C=2^k`$. It becomes an exponential cost for this estimator when $k=n$. Both outputs are known by direct inspection. This shows no lower bound for an arbitrary classical algorithm.

## Access, error and transfer

The off-diagonal action matters even for two bits. Initialize the first at zero and the second in $`|+\rangle`$. The first step fixes its target. Depending on the second bit it may do nothing, copy that bit to a discarded label, or apply that bit as a sign. At each fixed context all three reduced channels on the target are identity. Apply a Hadamard to the second bit. The probabilities of $00$ are respectively one, one half and zero. Fixed-context channel descriptions alone could not identify the correct answer. Given the public controlled computation, the pair of contexts gives the two sides of the actual transfer.

One entry uses $k$ such transfers. With at most $r$ explicit blocks per step for the fresh labels, dense multiplication costs $`O(krD^3)`$ scalar operations plus context evaluation. A draw uses two transfers per bit along one branch. Direct sums of all old prefixes or discarded strings do not enter the runtime.

Here are worst-case precision details for $`0\lt\eta,\delta\lt1`$. Assume input sampling to variation error $`2^{-b}`$ and amplitude and transfer evaluations to additive error $`2^{-b}`$ in polynomial time in $b$ and the instance length. For transfers take operator norm on inputs of norm at most two. Explicit blocks permit this by ordinary entrywise precision with logarithmic guard bits in the dimensions and list length. Each exact transfer is a contraction in operator norm, since it has the form $`V^\dagger (I\otimes B) W`$ with two restrictions of isometries. Keep the matrices unnormalized. Errors accumulate at most linearly in the number of transfers, and the trace costs another factor $D$.

Let $S$ bound the total draws for one estimate at half the error and failure targets. Take

```math
  B_0=(n+2) 2^{2n}D^2,\qquad
  w=\delta/(100 S B_0).
```

There are at most $B_0$ successful triples $`(s,i,l)`$ and at most $B_0$ partial reverse nodes including the suffix. Each node with trace below $w$ has unconditional probability at most $w$ by the telescoping rule, also averaging over the first input. Triples at score denominator below $w$ likewise have probability at most $w$ each. Exclude these events by a union bound over draws. On the other paths the trace and the score denominator can be compared to $w/2$ safely. At smaller estimated values output zero. For example compute all individual trace and scalar quotient inputs to additive error

```math
       \frac{w\delta\eta}{10^4 S(n+1)(D+1)(1+C)^2}.
```

On the retained paths ratio errors are at most four times this number divided by $w$ for the probabilities and for the unscaled score, since true numerators are bounded in magnitude by the denominators. Clip negative probabilities and normalize, including the stop symbol. Rounding the resulting list to a dyadic grid of at most this mesh costs at most the list length times the mesh in total variation by rounding cumulative sums. Use initial variation error at most this mesh as well. The sum of the resulting coupling failure probabilities over all steps and trials, plus the two excluded events, is below $`\delta/2`$. On agreement, clipping the score to the specified interval and multiplying by $C$ costs less than $`\eta/2`$ including arithmetic rounding with the same precision. The bit count is polynomial in the ordinary input, $`\log S,\log(1/\eta),\log(1/\delta)`$. All tiny-branch decisions and random draws have fixed caps. The table above uses exact signs and Hadamards. For inexact quantum trials deduct at most the sum of isometry errors from the promised success before setting the listing threshold.

Grant [the capped listing and isolation transfer](testing-connected-witness-moves-across-mounted-copy-cycles.md#what-the-list-proves), [the earlier projected readout](listing-projected-sat-witnesses-from-forward-phase-tables.md) and [Schwarz and Van den Nest, Theorem 10](https://arxiv.org/pdf/1310.6749). At inverse-polynomial threshold $`\rho`$ use $`O(n/\rho)`$ prefix estimates to accuracy $`\rho/4`$ with a union bound on failures. Stop a level on overflow above $`2/\rho`$. This costs polynomial time also on NO and arbitrarily ambiguous input. The measured bits are the normalized source. All memory and recorded garbage are already summed out. Even the $`2^{6M}`$ routing multiplicity per satisfied board does not enter as we use one deterministic physical lift. A later unrestricted decoding of the measured bits would require another proof. In particular there is no general sparse-output premise here.

If every unique formula admitted uniform preparation of this form with polynomial $C$ and inverse-polynomial verified success, redo normalization, gates and lifts after each [isolation](https://doi.org/10.1016/0304-3975(86)90135-0). The list would recover the isolated answer with high probability. Check all original clauses after restriction. This gives SAT in RP and would imply $`\mathrm P=\mathrm{NP}`$ assuming externally that $`\mathrm P=\mathrm{BQP}`$. The preparation guarantee remains unproved.

## Verification

At `a180491f3` and `0ec41b76c` the [exact experiment](../experiments/sampling_a_prefix_through_shared_coherent_memory.py) ran in clean archives.

```sh
python3 -B experiments/sampling_a_prefix_through_shared_coherent_memory.py --physical
```

The three 48,090-station files regenerated from the public clauses match the hashes of the `6c3ed0f0` writer. We scored every output of the dephased law, hence all clean outputs as well, through the actual clauses. This totals 192 complete words and 110,799,360 clause evaluations. The sums of the losses are 1056, 864, 1056 in the order unique, two, none. Clean losses in lexicographic order are $`(6,0)`$, $`(0,0)`$ and $`(12,6)`$. At ten variables the test is on the source clauses only.

An independent forward state with every environment bit retained agrees with the reverse estimate on 44 prefixes across 8128 weighted terms, with and without discarded labels, at $`(n,D)=(3,2),(2,4)`$. We exhausted the reverse probabilities and exercised individual random paths. All second moments satisfy the bound. The swap and reset equality checks run through dimension 256.

[SharedMemoryEffect](../lean/SharedMemoryEffect.lean) verifies the bounded score, weighted symmetrization and scalar inequality for the second moment. In `moment_charge` use the two $v$ values, the squared effect entry and the real mixed term divided by the geometric mean of the two diagonals. The matrix contraction and access arguments are outside Lean. [Initial goal](../metrics/lean-search-benchmark/captures/recovering-a-prefix-with-a-shared-memory-and-discarded-labels.json)

From `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b` with Lean 4.19.0 run

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SharedMemoryEffect.lean
```

The three declarations `pair_bound`, `weighted_effect_swap` and `moment_charge` depend on `propext`, `Classical.choice` and `Quot.sound`.
