# When do two live branches have the same future?

Take any CNF $F(x)$. Introduce a selector $t$ and a bypass $b$, and form

$$
G(t,b,x)=(\neg t\lor b)\land\!\bigwedge_{C\in F}(b\lor C(x)).
$$

The first branch, $t=0$, accepts exactly when $b\lor F(x)$ holds. The second, $t=1$, accepts exactly when $b$ holds. Both accept the same explicit all-true completion. A suffix distinguishes them exactly when it sets $b=0$ and satisfies $F$. Thus determining equality of their accepted suffix sets answers UNSAT. The second set is always contained in the first, so their existential union is available immediately on every instance. A solver that needs only that union can keep the first child. [Construction and packed-coordinate proof](../PhysicalPnp/ClauseFrontierSemantic.lean) · [Finite residual sets and union](../PhysicalPnp/ClauseFrontierSemanticDecision.lean)

The reduction acts on the original binary SAT files. It reserves numerical name 2 for the selector, zero for the bypass, and sends each old name $i$ to $2i+1$. The selector appears once as the first literal, which also makes it the first coordinate in the dense parser. A malformed file produces a valid equal-branch instance. For $L$ input bits the writer produces at most $4L+18$ bits. With $u=6L+22$, its single-head native deadline is $1+(u+1)(2u+2)$ transitions. [File and length proofs](../PhysicalPnp/ClauseFrontierSemanticCodec.lean) · [Native writer](../PhysicalPnp/ClauseFrontierSemanticNative.lean)

A polynomial-time reader that tests equality on **this promised family** exists exactly if P equals NP. The converse uses one SAT query on the emitted board with the bypass pinned false. A polynomial native verifier for equality on the family exists exactly if NP equals coNP. For two arbitrary explicit residual CNFs $A,B$, non-inclusion has a separate SAT encoding. It keeps $A$, selects at least one row of $B$, and forces every literal of each selected row false. If a record counts one clause header or one literal, the cost in records is exactly $|A|_{\mathrm{records}}+1+\#\mathrm{rows}(B)+3\#\mathrm{literals}(B)$. The general compiler has a checked output-length bound. The single-head reduction theorem applies to the promised family. [Native decision equivalence](../PhysicalPnp/ClauseFrontierSemanticDecision.lean) · [General counterexample file and certificate equivalence](../PhysicalPnp/ClauseFrontierSemanticWitness.lean)

Bryant’s reduced ordered decision diagrams identify equivalent subfunctions through a canonical graph. Here the reader starts with a raw clause list and would first have to compute such a representation. The completeness argument uses the repository’s native reduction to SAT. [Bryant, 1986](https://people.eecs.berkeley.edu/~russell/classes/cs289/f04/readings/Bryant%3A1986.pdf) · [Cook, 1971](https://doi.org/10.1145/800157.805047)

The executable check covers all 9,724 ordered two-variable CNFs with up to three clauses of width up to two. It also checks 1,025 raw spellings and runs the native writer’s typed single-head table on six controls. Run it with `lake env lean --run scripts/CheckClauseFrontiers.lean`. [Reproduction script](../scripts/CheckClauseFrontiers.lean)
