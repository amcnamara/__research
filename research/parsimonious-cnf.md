# Counting accepting certificates with Boolean histories

The original history formula had 64 satisfying assignments for a device with one accepting certificate. The new formula gives that certificate one assignment. More generally, for a verifier that halts by time $t$ on every certificate of length at most $w$, its full Boolean models are in bijection with its accepting certificates. The bijection also identifies those models with the zero-energy histories of the thermal construction. This makes the number of zero-energy configurations comparable across the two representations. Valiant connected accepting computations and satisfying assignments in 1979. The contribution here is a checked correspondence for this repository’s finite device, variable-length certificates and Boolean variable numbering. [Lean proofs](../PhysicalPnp/ParsimoniousCNF.lean) · [Ground-state count](../PhysicalPnp/GroundCount.lean) · [Valiant, section 3, Fact 1](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf)

## How the bijection works

An absent certificate position now forces its data bit to zero. At each cell inside the observer’s past cone, one negative binary clause per pair of distinct state labels prevents them from both being true. The old transition clauses already force the actual label to be true. Every variable assigned to a cell outside the cone is fixed to false. Clearing these exterior labels preserves the transition clauses. Whenever all three predecessor labels are true, even the rightmost predecessor is inside the cone, which puts the successor inside it as well.

To recover a certificate, count its presence flags and read the corresponding data bits. To build its model, write its flags and data, evolve the local rule, and mark its unique label at each interior cell. Lean proves that the two maps are mutual inverses on the entire assignment, including unused certificate slots and exterior cells. The formula generator uses the public input, fixed device tables and two bounds. It can produce every clause before a witness is available. The proofs cover the empty certificate and the case where every available position is present. [`modelsEquiv` and `verifierModelsEquiv`](../PhysicalPnp/ParsimoniousCNF.lean)

## Size and executable controls

For $k$ local states and observation deadline $d=2t+1$, the formula retains all $v=2w+(d+1)(2d+1)k$ Boolean variables. The additional clause headers plus literal occurrences are bounded by $3w+(d+1)(2d+1)(3k^2+2k)$. For every language in the repository's NP, `np_has_counted_cnf` gives a fixed verifier whose binary SAT instances preserve membership and its accepting-certificate counts. Clauses, literal occurrences, and serialized bits have polynomial bounds in the public input length. The time required by a tape transducer to emit these clauses remains an open implementation bound here. [Original generator and encoding](history-cnf.md)

The first two runs repeat the original right-neighbor device with empty public input and deadline one. The third uses the same loader and an observer that always returns true at deadline zero. Every word of length at most two is then accepted, including the empty word.

| Device | Certificate bound | Variables | Clauses | Literals | Serialized bits | Models |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Copy right | 0 | 12 | 20 | 48 | 403 | 0 |
| Copy right | 1 | 14 | 23 | 57 | 532 | 1 |
| Accept all | 2 | 6 | 5 | 9 | 68 | 7 |

To reproduce the first two exhaustive counts, use the previous note's `rightBit` and `counts`, import `PhysicalPnp.ParsimoniousCNF` and qualify the call to `encode` as `ParsimoniousCNF.encode`. For the third, use `{rightBit with read := fun _ => true}`, supply witness bound two and use deadline zero in both the formula and variable count. [Executable reference example](history-cnf.md)

## What a physical sampling bound measures

With $A$ accepting certificates, the fraction of uniformly random full assignments that satisfy the clauses is exactly $A/2^v$. A test restricted to independent hit-or-miss trials that distinguishes this rate from zero with error at most one third needs $2mA\ge 2^v$, where $m$ counts trials. The clock-padding theorem shows that extending an already sufficient runtime from $t$ to $u$ preserves every accepted certificate and divides the hit probability by $2^{v(u)-v(t)}$. [`uniform_hit_rate`, `shots_times_certificates` and `clock_padding`](../PhysicalPnp/ParsimoniousCNF.lean)

A concrete machine returns yes on every input in one step. Give it room for the empty certificate alone. The verified full-assignment hit rate is $2^{-896}$ at declared runtime one and $2^{-2112}$ at declared runtime two. Both formulas have exactly one model. The same decision still takes one tape step. These counts isolate a cost of initializing and observing independent uniform assignments. A lower bound on decision would additionally have to constrain algorithms that exploit the given clauses or the machine structure. [`one_step_control`](../PhysicalPnp/ParsimoniousCNF.lean)
