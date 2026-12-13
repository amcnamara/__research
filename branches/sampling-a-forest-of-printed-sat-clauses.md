# A uniform satisfying word of a clause forest misses the free-copy threshold

There is a connected satisfiable sequence on the proper bounded-occurrence frontend of the augmented free-copy construction for which the random clause-forest proposal passes the old verifier with probability less than \((7/10)^k\) per draw. The instance has \(m=12k\) printed old clauses. Every order for which the algorithm greedily retains *whole* clauses while keeping their variable–clause incidence graph acyclic obeys the bound. The draw given those clauses is exactly uniform over their satisfying words on all old center sites, including the private padding sites. Polynomially many attempts still have exponentially small success probability. [Free-copy verifier](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

## A literal image of occurrence splitting and ternary padding

Start on a cycle \(x_1,\ldots,x_k\), \(k\ge3\). For each edge print both signed implications \(x_i\to x_{i+1}\) and \(x_{i+1}\to x_i\). The two constant words are perfect. Every variable occurs twice positively and twice negatively. Apply the actual frontend preprocessing. Replace its four occurrences by four distinct clones, and tie them by a directed four-cycle of implications. The resulting \(4k\) clones carry \(2k\) original binary clauses and \(4k\) consistency clauses. For each of the \(6k\) binary clauses \(C\), print \(C\lor p_C,C\lor\neg p_C\) on its own fresh padding site. This gives \(10k\) old variables and \(12k\) distinct proper ternary rows. Each clone occurs six times and each pad twice. The printed incidence graph is connected. The ordinary compiler gauge only complements some variable values. Under that bijection incidence forests, uniform satisfying words and the number of failed clauses all correspond exactly. [Specified proper frontend and zero gauge](passive-and-no-sampling-on-the-augmented-port-window.md)

For each binary clause that fails, exactly one of its two ternary rows fails for *either* padding bit. The total native loss at every full printed word is therefore the number of false underlying binary clauses. In particular, a nonconstant four-clone group has a failed internal implication. Its failed row belongs to that group alone.

At most one row from a padding pair can occur in an incidence forest. Both rows share all three sites. When the first member of that pair is considered, it is retained exactly when its two clone endpoints are still in different components. Its pad can join only through this pair. Thus the retained underlying edges are a spanning tree of the connected clone graph, and the finished forest has exactly \(4k-1\) clauses. The proposal omits \(8k+1\) native obligations. With uniform random clause order the first priorities of the distinct pairs have exchangeable independent continuous representatives, obtained by giving each row an independent uniform rank and taking its pair minimum.

## What exact tree sampling does to the clone cycles

Fix the forest and **sum all padding sites before conditioning on other clones**. A selected pair contributes two choices of its pad if its binary clause is true and one if it is false. An unselected pair always contributes two. Removing the common factor \(2^{6k}\) gives the exact clone weight
```math
            2^{-\#\{\text{selected underlying binary clauses that fail}\}}.      \tag{1}
```
This formula includes every variable in the uniform forest draw. It is independent of which of the two padding signs was retained.

Condition on all clones outside one group. Let its bits in directed cycle order be \(u_1,\ldots,u_4\), and let \(I\) denote the internal edges present. Its conditional weight up to a common factor is
\[
 \prod_{j=1}^4 r_j^{u_j}
       2^{-\sum_{j\in I}u_j(1-u_{j+1})}.                                      \tag{2}
\]
At the two positive original occurrences \(r_j\) is 1 or 2, and at the two negative occurrences it is \(1/2\) or 1. Each clone has exactly one incident original binary clause. Its local field is neutral if that edge was omitted or the other endpoint satisfies the retained edge. The internal cycle has at least one missing arc.

The two constant words together have conditional probability at most \(5/22\). Adding a missing internal arc leaves both constant weights fixed and can only lower the other weights. It suffices to keep three consecutive arcs, with the fourth omitted, and rotate the numbering to suit. For fields \(r\), set \(v_1=(1,r_1)\) and apply the recursion
\[
       v_{j+1}(0)=v_j(0)+v_j(1)/2,\qquad
       v_{j+1}(1)=r_{j+1}[v_j(0)+v_j(1)] .
\]
The constant probability is \((1+\prod_jr_j)/(v_4(0)+v_4(1))\). Maximizing over the sixteen on/off field assignments for each placement gives the following rational table.

| Positive positions | 1, 2 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 4 |
|---|---:|---:|---:|---:|---:|---:|
| Largest constant probability | \(5/22\) | \(5/22\) | \(5/23\) | \(5/23\) | \(20/97\) | \(1/5\) |

Thus each group is nonconstant with probability at least \(17/22\), conditional on *any* previous group observations by averaging the full-complement bound. For their total \(S\), successive conditioning gives \(\mathbb E[t^S]\le(5/22+17t/22)^k\) at every \(0<t<1\). The printed incidence copy used in the verifier has \(s=7m\) clauses and \(g=\min(\gamma,1/32)/7\), so \(gs\le m/32=3k/8\). A pass requires \(S<3k/8\). With \(t=3/17\), Markov's inequality proves, uniformly in the forest,
\[
 \Pr\{\operatorname{loss}<gs\mid\text{forest}\}
 \ \le\ \left[\frac4{11}\left(\frac{17}{3}\right)^{3/8}\right]^k
 \ <\ (7/10)^k.                                                              \tag{3}
\]
The eighth power of the bracket is \(321978368/5787689787\). Averaging (3) covers the joint forest and spin draw. A union bound covers retries, including attempts whose choice of forest depends on previous failed words and which draw a fresh uniform word on that forest. [Incidence gap and original loss](anchoring-one-port-array-on-the-complete-reduction.md)

The same count gives a Hamming repair bound. Changing one emitted site can make at most one nonconstant group constant. To pass after at most \(\delta k\) edits requires \(S<(3/8+\delta)k\). For every fixed \(\delta<17/22-3/8=35/88\) the same generating-function inequality bounds that event by \(e^{-c_\delta k}\). This allows the edit rule to inspect the entire original formula and the proposed word.

On the actual augmented ring the true second-center marginal passes even the \(gs/2\) test with probability at least \(1-8\,2^{-3N/64}\) on YES. Consequently any full proposal completing the forest center law has relative second moment at least
\[
             (1-8\,2^{-3N/64})^2(10/7)^k
\]
by Cauchy–Schwarz on the verifier event for all sufficiently large inputs. This holds independently of its completion of the new expander, original selectors and all other physical coordinates. [Full physical event](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

If maximum occurrence exactly eight is desired, attach a fresh variable \(z\) before splitting with the two clauses \((z)\) and \((z\lor x_1)\). Print all four sign patterns on the unit's two private pads. The unit clone has occurrence eight. The result has \(12(k+1)\) proper rows, and the \(k-1\) groups at \(x_2,\ldots,x_k\) retain all the bounds in (2). The threshold is at most \(3(k+1)/8\), so the exponential conclusion follows with the same asymptotic rate and a fixed prefactor.

## Two executable controls on the same clauses

The forest sampler uses integer messages on the retained incidence trees. Each variable's count at a value is the product of the incident child-clause counts. A clause sums the child-variable products over assignments satisfying it at the parent value. Choose root bits and then each tuple of child bits with these integer weights. Their conditional probabilities telescope to the reciprocal of the total satisfying count at every satisfying full word. Isolated variables receive independent fair bits. The forest and the message arrays have linear size and each integer has polynomial bit length.

The original rows also admit a deterministic perfect-word control from the printed input alone. Group identical unordered scopes, and when the varying literal signs realize every sign pattern on their columns, retain their common literals as a single clause. On these inputs all groups collapse to binary clauses, with one additional unit in the decorated version. Build the implication graph and solve by its strongly connected components. Its solution with arbitrary values on the eliminated pads scores zero against all \(12k\) printed rows. The control works after any site gauge, row permutation or permutation of literals within rows. On this family the complementary clauses encode precisely the obligations lost by the incidence forest.

When the sampler performs the binary implication contraction before selecting the forest, both signs of the common class give perfect cycle lifts. A separate connected input has exponentially small passing probability even after that contraction and exact grouping of equal scopes. Its paired ternary clauses yield a perfect word after eliminating their shared third bits. [Quotient-forest test and exact positive controls](sampling-clause-forests-after-signed-implication-contraction.md)

The exact-arithmetic checker enumerates 1,440 local four-clone field and edge tables and verifies the six maxima. It checks every message-generated atom on nine small forests. On a short ring with two parallel initial links, all 384 possible underlying spanning trees are integrated with their exact random-order probabilities. Its joint perfect-word probability is \(0.0210238482\) to the digits shown. On the proper three-site base cycle the checker sums all 8,112 priority-tree outcomes. The perfect probability is \(0.0023172744\), and the chance of losing fewer than \(3k/8\) native rows is \(0.0168140366\). On the \(k=64\) ordinary gauge its last seeded draw retained 255 clauses, satisfied each of them and failed 75 of the 768 original rows. Even at its largest allowed threshold the strict verifier accepts at most 23 failures. [Forest sampler, printed SCC control and reproducer](../experiments/sampling_a_random_clause_forest.py)

    python3 -B experiments/sampling_a_random_clause_forest.py
