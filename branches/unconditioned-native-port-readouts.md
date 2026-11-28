# Reading an unconditioned occurrence port on the doubled incidence reduction

On the original doubled incidence image one can choose a port using the printed clauses alone so that its **mean over this choice** is at least \((1-0.55^N)/4\) on YES and at most \(3\lambda+[1.01(1+\zeta)/16]^N\) on NO. There are no raw pins. A second test works at *any* specified occurrence port. For that test take the average of two unconditioned bit probabilities on two explicitly related inputs. On YES the average is within \(1/64+O(e^{-cN})\) of one half, and on NO it has the same upper bound as the first test. Both statements use the original fixed compiler strengths and allow every legal physical layout. [Doubled incidence construction](two-conditional-updates-on-the-full-spin-reduction.md) · [Underlying physical separation](interior-selector-marginal.md)

## A random port on one unchanged input

Let \(m\) count old clauses before the incidence lift. The original choice of variable signs makes the zero assignment fail \(v_0\ge m/8\) of these clauses. Every literal in those clauses is positive in the resulting coordinates. Choose uniformly from the distinct first-copy occurrence ports in precisely those clauses, before any repetition used to pad short clauses. There are between \(v_0\) and \(3v_0\) choices. This rule uses the same numerical bit read by the physical model.

For any raw word with \(f\) failed doubled source clauses, at least \(v_0-f\) of those previously false clauses are now satisfied by their first-copy ports. Each such clause contains at least one port equal to one. Different clauses have disjoint ports. It follows that the mean of the chosen bit at this fixed word is at least \((v_0-f)/(3v_0)\) when \(f\le v_0\).

Write \(M_s\le14m\) for the doubled clause count, \(g=\min(\gamma,1/32)/7\) for the published doubled NO gap, and \(N\) for the selector count. On YES the unconditioned physical raw law has \(f<gM_s/2\) with probability at least \(1-0.55^N\). Since \(gM_s/2\le m/32\le v_0/4\), the conditional mean over the port choice on every such word is at least \(1/4\). This gives the stated YES bound, including the fluctuations of selectors, gates and physical spins. [Complete-image passing probability](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

On NO the active selector-majority probability is at most \(a_N=[1.01(1+\zeta)/16]^N\). Within passive majority each individual port has odds at most \(3\lambda\), even after fixing the other raw bits. To recall why, condition its pin selector and its three gate selectors to be passive. Their joint agreement has probability at least \(7/8\) at either fixed value of the port, by the minority-component estimate. The pin then costs \(\lambda\) for a one. Every passive gate table lies between \(1+\lambda^2\) and \(1+\lambda\) regardless of signs. Cutting and restoring the at most \(32a\) bridges incident to these four roles costs at most \(\rho^{32a}\le2\) in the odds comparison. The total upper factor on \(\lambda\) is at most \((8/7)2[(1+\lambda)/(1+\lambda^2)]^3<3\). Averaging over the other bits preserves the probability bound. Thus every port, including a random choice from the false clauses, has probability of one at most \(3\lambda+a_N\) on NO. [Single-port comparison](a-short-window-of-native-port-queries.md#one-port-likelihood-at-original-strengths-on-every-layout)

## Two queries at any designated port

Select an occurrence port \(y\) anywhere in the doubled source. For the second query complement every literal on \(y\) in the printed **raw source clauses**, including its old port test and both of its consistency implications. Preserve every other literal, the order of the slots, the source-to-selector allocation, the physical wired order and the default physical pin \(t_y\lor\neg y\). This is a signed incidence encoding. Complementing \(y\) bijects raw assignments with identical source rejection counts across the two inputs, so both have the same promise. The full compiler on the signed encoding has the same constants and separation theorem. Passive port odds still obey the preceding upper bound because the passive gate-table comparison permits arbitrary literal signs.

On the event \(t_y=1\), complementing the physical Boolean site \(y\) and keeping **all** other variables fixed is an exact weight-preserving bijection between the two models. The physical raw pin is true in both, and every ordered compiler row sees identical literal values. Thus the two probabilities of a numerical one, conditioned on that event, sum exactly to one. This microscopic identity holds with any correlations induced by the physical ring.

Let \(\alpha_i=\Pr_i(t_y=1)\) in query \(i\), and let \(\mu\) be the fair average of the two unconditioned probabilities of \(y=1\). The matching conditional laws give
\[
       \tfrac12\min(\alpha_0,\alpha_1)\ \le\ \mu\ \le\
                   1-\tfrac12\min(\alpha_0,\alpha_1).
\]
For example, lower-bound each unconditioned probability by its contribution from \(t_y=1\) and use the smaller of the two event probabilities. Apply the same argument to the zero outcome for the other inequality. The two full partition functions can differ.

On YES the passive majority has probability at most \(p_N=[1.01(1+\zeta)(1+\lambda)^2/2]^N\). Conditional on active majority the named pin selector agrees with it with probability at least \(31/32\), in both queries. Hence
\[
       |\mu-1/2|\le \tfrac1{64}+\tfrac{31}{64}p_N .
\]
On NO each query has numerical-one probability at most \(3\lambda+a_N\). An independent fair choice of which unconditioned query to make realizes \(\mu\); evaluating both probabilities and averaging works as well. The first construction preserves the original signs and chooses where to read. The second preserves the chosen site and uses a literal switch as one of its two inputs. Neither requires postselection. [Uniform minority bound on any named selector](interior-selector-marginal.md)

A uniform quantum procedure that estimates either mean with additive error \(1/16\) and bounded failure on both promises would give SAT in BQP. For the unchanged image, a deterministic polynomial estimator for each selected port can be run on the polynomial list and averaged. For the signed queries two estimates suffice. A deterministic estimator with this accuracy therefore gives \(\mathrm P=\mathrm{NP}\). The low-loss word theorem verifies an entire word on YES; a single-bit estimate here must distinguish both cases. The full-law port estimator remains open.

The finite control checks the repair inequality across small signed incidence formulas and a 128-clause example with three failed clauses below the doubled threshold. It compares exact literal 341/342 ring masses on the smallest three-role port and checks the slot-by-slot bijection after shuffling the physical order on a doubled ternary source. Run `python3 -B experiments/unconditioned_native_port_readouts.py`. [Exact checker](../experiments/unconditioned_native_port_readouts.py)
