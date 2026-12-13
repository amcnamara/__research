# Kernel checking the hidden addresses in three-device clause signatures

Lean 4.19 checks the finite signature step of the three-device SAT reader on its original distribution. For any two lists of at most three answers, differing signatures disagree at **at least three of the 27 hidden addresses**. Given a proper numbered three-literal, five-occurrence incidence system, exactly one of 125 choices of the second question repeats the first one at every fixed hidden address. Thus the mean same-question signature error \(e\) of a device pair obeys \(e\le1125\delta\), where \(\delta\) is the actual pair-test rejection probability. This formal result permits arbitrary joint answer laws depending on the ordered questions. Its coefficient is attained by a two-party no-signalling example. The quantum devices of the reader permit a smaller coefficient through a separate variance argument. [Original sequential measurement argument](reading-a-reusable-sat-table-from-three-quantum-clause-responders.md)

## The finite statement and its interface

For quantum devices the projected-answer variance gives the sharp pair coefficient 18 and averaged triplet coefficient 27/2. Exact antisymmetric strategies attain both values on a growing connected family. [Quantum improvement and literal attainments](sharp-same-question-agreement-for-three-quantum-clause-devices.md)

A local atom assigns a Boolean triple to each of three numbered clause copies. At address \(a\) select the requested slot in each copy. The signature at \(a,t\) is the parity of the number of atoms mapping to the selected three-bit answer \(t\). The Lean definitions construct those pushforwards directly. All 27 addresses remain present when the same clause is requested in multiple copies. Treating the copies separately also covers different words on the same underlying clause.

In a binary three-cube, zero parity on each pair marginal means the two ends of every edge agree. Hence a nonempty set with zero pair marginals occupies all eight points. For two short lists the concatenated parity support has weight at most the sum of their lengths, at most six. At an address where it is nonempty, some pair marginal must be nonzero. This marginal is invariant as the slot of the omitted clause varies. The entire three-address line therefore disagrees. The proof works whenever the total length is less than eight. At lengths three and five the eight combinations of one changed bit from each of the three clauses can leave a single differing address. The other two bits in each affected clause may include a permanently true literal. [Concrete cube, address lists and line-count theorem](../lean/ThreeDeviceSignatureSeparation.lean)

The second module uses mutually inverse maps between numbered clause slots and numbered variable occurrences. Distinct slots on each single clause must name distinct variables. From the first clause and its slot the maps compute the other clause and its actual slot for each of the five incident choices. Their three independent copies have 125 choices. Among these the original clause tuple occurs exactly once and uses all the original slots. Properness and the inverse maps are the only incidence hypotheses.

For any table of joint responses to ordered question pairs, the kernel proves the coefficientwise integer inequality
```math
     3375\,{\bf1}_{\text{different signatures at }(q,q)}
       \ \le\ 1125\,\#\{\text{rejecting trials starting at }q\}.
```
Each first question has \(27\cdot125=3375\) equiprobable trials. Because the incidence map is a bijection, uniform first clauses and slots give the original uniform variables and uniform incident clauses. Arbitrary correlations between the two answers on one question pair are allowed. One may independently pre-sample the response to every ordered question pair for this expectation argument. Averaging the pointwise bound over that table and the uniform first question gives the stated probability inequality. The Lean declaration permits any monotone average of the integer coefficients, hence covers irrational answer weights as well. The table sampler must be independent of the hidden addresses given the two right questions. [Numbered sampler, original pair coefficient and weighted statement](../lean/ThreeDeviceSignatureSampling.lean)

## Attainment and a change of cap

Use five distinct proper clauses on the same three named variables, all accepting both \(001\) and \(101\) in the displayed site order. For example take any five of the six sign choices having a true literal on the last two bits \(01\). Every site has degree five and the formula is connected. The baseline list consists of the single atom \(001\) on every copy. The alternate list consists of the three nonzero combinations of flipping the first named bit in the first and second copy. All its atoms satisfy their named clauses. Only the three addresses seeing the first named bit in both of these copies distinguish the lists.

For a two-device conditional distribution, use a fair bit to select the first device's list. Use the same list on the second device when the two complete questions differ and the opposite list when they agree. Each marginal is uniform on its two legal lists at every question, independently of the other device's question. Coordinate reroutings on the five clauses preserve agreement of the named projected bits. The same-question signatures always differ. The original rejection mass is exactly \(1/(125\cdot9)\). This establishes sharpness over two-party no-signalling laws. For cap five without a quantum assumption, the analogous cube split of sizes three and five gives a sharp coefficient \(125\cdot27\).

## Kernel scope and reproduction

The main declarations are \(\texttt{ThreeDevice.nonempty_zero_marginals_full}\), \(\texttt{ThreeDevice.three_bad_addresses}\), \(\texttt{ThreeDevice.same_question_quota}\), \(\texttt{ThreeDevice.original_pair_count}\) and \(\texttt{ThreeDevice.averaged_original_pair}\). The concrete sharp three-address witness reduces in the kernel with no axioms. The finite statements use standard propositional extensionality and quotient soundness as reported by the checker. They have no proof placeholders. The formalization covers the sampler and its coefficientwise input to sequential extraction. The Born rule, sequential disturbance estimate and preparation of shared devices are separate mathematical or computational inputs.

The independent checker found precisely the empty and full masks among all 256 zero-marginal candidates. It compared 4,096 pairs of legal short lists with the packed signatures in the original reader. On a fixture with separately permuted slots it checked 843,750 literal hidden-port trials, with exactly 750 rejected under the attaining no-signalling law. The pinned kernel replay also matched 40 independently computed address counts. [Finite checks and kernel harness](../experiments/check_hidden_addresses_of_three_device_clause_signatures.py)

~~~sh
python3.13 -B experiments/check_hidden_addresses_of_three_device_clause_signatures.py --lean "$(command -v lean)"
~~~

