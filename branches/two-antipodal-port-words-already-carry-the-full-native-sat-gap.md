# Two antipodal port words already carry the full native SAT gap

Even with only two complementary port words in each nontrivial signed Horn region, constructing a strictly passing native word on every satisfiable input at calibrated fixed parameters is equivalent to SAT in BQP. Every exterior request is a signed exactly-one triple. Every interior gate is a signed ternary all-equal relation, and all port patterns are recovered in polynomial time. The hard step is solving the Boolean formula on the recovered orientations. Its q-Horn case and its bounded weighted deletions have an input-derived constructive solution. [Mode recovery and native words](reading-two-hidden-nomination-patterns-from-signed-horn-regions.md)

## A literal reduction and its cost on every word

Start with a proper ternary SAT formula $F$ with $`m_0`$ clauses and exactly five occurrences per variable. Use the standard perfect-versus-$`\alpha m_0`$ gap at a fixed $`\alpha>0`$. For each old clause $`(\ell_1,\ell_2,\ell_3)`$ create private selector bits $`z_1,z_2,z_3`$ and private slack bits $`d_1,d_2,d_3`$. Make four exactly-one requests,
```math
 (z_1,z_2,z_3),\qquad (z_i,\neg\ell_i,d_i)\quad(1\le i\le3).
```
A true old literal can be selected in a true clause. Complete each slack bit to satisfy its request. A false clause can select its first slot and pay one failed request there. Conversely, whenever the old clause is false, its four requests incur at least one failure, for every selector and slack assignment. These sets of four requests are disjoint between clauses. [Fixed occurrence gap source, Feige, JACM 1998, §2.1, Proposition 2](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=7)

Print a distinct nomination port for each position and five actual forbidden-corner clauses for its exactly-one triple. For any logical name, its signed port readings should all equal that logical bit. For two readings add a signed all-equal ternary table with a private third site. For $`d\ge3`$ readings use a chain of $d-2$ ternary all-equal tables, whose two ends each accommodate two readings. A name used once has a free port. An all-equal table with allowed corners $000,111$ is Horn, has six forbidden corners and fails symmetric exchange. Neighboring tables share only their single chain wire, with consistent signs. Thus the projection of each nontrivial region consists of exactly two antipodal points. It is recognized without the original logical names. Every work site meets at most two scopes, and the maximum number of work-clause occurrences is twelve. [Signed printer](../experiments/nonlinear_two_mode_gates_on_signed_clause_nominations.py)

Given an arbitrary work word, round each name to the majority of its signed port readings. Each nonconstant group pays at least one failed all-equal gate. At most $`\lfloor d/2\rfloor\le2`$ nominations change in such a group, since old names have degree five, selectors have degree two, and slack names have degree one. Every changed port affects just one exterior request. Writing $`L_W`$ for total work-clause loss, the number of failed requests on the rounded word is at most the original exterior loss plus twice the interior loss. Hence
```math
                    L_F(\mathop{\mathrm{read}}\nolimits(Y))\le 2L_W(Y).
```
On the other side any assignment of $F$ has an extension to the work clauses with exactly its old loss. The copy bits can then be kept consistent in both later reductions.

There are $`3m_0/5`$ old names with three interior gates each and $`3m_0`$ selector names with one gate each. Thus $`e=|W|=20m_0+6(9m_0/5+3m_0)=244m_0/5`$. Apply the direct exact-five copy splitter to get $S$ with $10e$ rows. A mixed work-copy cycle already incurs one padded implication failure, so rounding it to its majority changes at most six old work occurrences. This gives $`L_W\le6L_S`$ pointwise. Print the consistency ring $`\widehat S`$ with $200e$ raw rows. Its pointwise decoder gives $`L_S\le2L_{\widehat S}`$. The pad cycle connects the resulting split even when $F$ has multiple components. Therefore a gap NO satisfies
```math
             \frac{\mathop{\mathrm{OPT}}\nolimits(\widehat S)}{200e}
             \ \ge\ \frac{\alpha m_0}{24\cdot200e}
             \ =\ \frac{\alpha}{234240}.
```
These inequalities count literal clauses, including the actual multiplicities through the direct split. [Consistency-ring decoder](variable-consistency-rings-in-two-and-three-clause-scopes.md) · [Direct work splitter and bound](a-fixed-native-sat-gap-for-each-extra-ternary-table.md)

Fix the complete strict folded native reduction for this constant NO gap, with its hard Pauli width and sufficient fixed repetition. On YES a passing named word is a directly verifiable certificate. On NO the established complete soundness excludes an accepted putative pass on the sound output of the reduction. Amplify the randomized reduction and the proposed producer as in the earlier opposite-polarity theorem. Conversely, SAT in BQP gives amplified witness search on the explicit bounded verifier. This proves the equivalence for a bounded-error quantum constructor. Under the external premise $`P=\mathrm{BQP}`$, such an unrestricted constructor would give $P=NP$. An algorithm for arbitrary orientation formulas remains open. [Complete native soundness at the hard width](the-xor-of-repeated-strict-two-qubit-lines.md) · [Earlier two-bank gap](opposite-polarity-nominations-at-the-signed-horn-region-boundary.md)

## Pointwise checks

The checker used two exact-five inputs of 80 clauses. Both yielded 288 nontrivial two-point regions, 3,904 work clauses and 780,800 actual signed raw rows. Every component's recovered pair was complementary on every exposed coordinate. Constructed extensions incurred one and zero raw failures, respectively. Across the two inputs, 480 arbitrary work assignments obeyed the majority charge. Twelve perturbation levels on full raw assignments obeyed each of the three decoder inequalities. The unsatisfiable finite control has the stated literal loss on its displayed extension. The constant asymptotic NO fraction follows from the five-occurrence gap and the pointwise proof. [Independent costs and complete raw replays](../experiments/check_antipodal_region_gap_on_signed_ternary_requests.py)
