# Writing a verifier's local history as clauses

`verifierCNF V x w t` generates a Boolean CNF from a machine, its public binary input, a maximum certificate length, and a runtime. If the machine halts by $t$ on every permitted certificate, the formula is satisfiable exactly when at least one of those certificates makes it accept. The generator needs the finite transition table and the resource bounds. It can write the formula before any certificate has been chosen. [HistoryCNF.lean](../PhysicalPnp/HistoryCNF.lean)

## Where the unknown witness goes

Each of the $w$ certificate positions has a presence bit and a data bit. The clause $\neg P_{i+1}\lor P_i$ makes the present entries a prefix. An empty prefix represents the empty certificate, and a full prefix represents a certificate of length $w$. The initial row pins public input bits, the delimiter and known blanks. At a certificate position it makes the loaded state depend on the presence and data bits. In particular, absence produces a blank tape square. A present zero produces a square containing the bit zero. A verifier can distinguish these two symbols.

The history grid has a Boolean variable for each time, column and possible local state. If a triple of neighboring states is marked in one row, a four-literal clause forces the next row to mark the state prescribed by the machine's local rule. At the observer, a negative unit clause forbids each rejecting state. Induction forces every actual state in the observer's past light cone to be marked. Conversely, an accepting run supplies a satisfying assignment by marking exactly its actual states. These two arguments give `forces_output`, `encode_sat_iff` and `verifierCNF_sat_iff`. [LocalCNF.lean](../PhysicalPnp/LocalCNF.lean)

## Size and the remaining time bound

Write $d=2t+1$ for the observation deadline and $k$ for the verifier's fixed site alphabet size. The rectangular grid reserves $(d+1)(2d+1)k$ variable names. Including the two certificate tracks gives $v=2w+(d+1)(2d+1)k$. The sum of clause headers and literal occurrences is bounded by

$$
R=3w+11(2d+1)+5d(2d+1)k^3+2k.
$$

The factor $k^3$ comes from visiting the possible triples at each transition. The generator uses only local implications, so it can leave some Boolean grid variables unconstrained. The Lean theorem `np_has_cnf` bounds both clauses and literal occurrences by polynomials in the actual input length $|x|$ for every language in the repository's NP.

`serialize` writes variable indices in binary and marks list boundaries explicitly. `parse_serialize` proves that the parser recovers the numbered clauses. The output length is at most $1+(2\,\mathrm{bits}(v)+3)R$, where $\mathrm{bits}(v)$ is the length of the binary representation of $v$. The theorem `np_has_binary_cnf` proves a polynomial bit-length bound and exact agreement with one fixed binary SAT language. Its exhaustive Boolean decider can serve as a reference for small examples.

The proofs count output records and encoded bits. A polynomial running-time theorem for a transducer implementing this generator on the repository's one-tape model remains open here. Such a theorem must account for evaluating the two polynomials, accessing the input, enumerating the table entries and writing the output. Cook's original computation tableau and later machine-checked Cook–Levin theorems give context for that distinction. [Cook, *The Complexity of Theorem-Proving Procedures*](https://theory.stanford.edu/~trevisan/cs172-04/cook.pdf) · [Gäher and Kunze, *Mechanising Complexity Theory*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.20)

## A small instance to reproduce

Take a two-state device that loads a bit as itself, loads all other marks as false, and copies its right neighbor at each tick. With empty public input and deadline one, a certificate must supply true in the square just right of the delimiter to make the observer accept. The following counts exhaust all Boolean assignments. With one possible certificate bit there is exactly one accepting certificate, [true], and 64 satisfying CNF assignments. A use of this encoding for entropy or sampling would therefore need a separate multiplicity argument.

| Certificate bound | Variables | Clauses | Literal occurrences | Serialized bits | Satisfying assignments |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 12 | 12 | 36 | 285 | 0 |
| 1 | 14 | 14 | 43 | 390 | 64 |

```lean
import PhysicalPnp.HistoryCNF
open PhysicalPnp PhysicalPnp.HistoryCNF

def rightBit : LocalDevice where
  State := Bool
  load _ m := match m with | .bit b => b | _ => false
  tick _ _ r := r
  read := id
  quiescent := rfl

def counts (w : ℕ) :=
  let f := encode rightBit finTwoEquiv.symm [] w 1
  let v := variableCount 2 w 1
  let models := ((List.range (2^v)).filter fun raw =>
    f.eval (fun i => raw.testBit i.val)).length
  (v, f.length, (f.map List.length).sum, (serialize f).length, models)

#eval counts 0
#eval counts 1
```
