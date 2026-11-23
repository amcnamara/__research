# A cubic phase for the whole verifier

A CNF with $n$ declared Boolean variables, $L$ literal occurrences, and $c$ clauses compiles to a list of monomials over Boolean variables. Each term is a product of at most three bits. XOR the terms and assign sign $+1$ to zero and $-1$ to one. If $R=L+c$, Lean proves

$$
\sum_z (-1)^{P(z)} = 2^{R+1}\,\#\{x:f(x)=1\}.
$$

The sum runs over all $n+2R+1$ bits of the compiled phase. It has at most $9R+3$ listed monomials. Repeated occurrences are allowed and cancel in pairs under XOR. The count includes declared input bits that the formula never reads. [Compiler and size proofs](../PhysicalPnp/CubicEncoding.lean)

## Where cancellation happens

Build each clause from OR gates starting at false, then conjoin the clauses starting at true. Every literal occurrence and every clause header creates one gate. For a fixed input, the gate outputs are determined in order. Write $u$ for a proposed gate output and $v$ for its prescribed value. Introduce a fresh multiplier bit $y$ and add $y(u+v)$ to the phase, using arithmetic modulo two. If $u=v$, summing the signs for $y=0,1$ gives two. If $u\ne v$, the signs are opposite and sum to zero. A final multiplier enforces output one. The only surviving gate assignments extend satisfying inputs, and each receives the same factor $2^{R+1}$. The backend proves this with an arbitrary integer weight on each input. [Gate elimination](../PhysicalPnp/CubicEncodingCircuit.lean)

The OR identity $a\lor b=a+b+ab$ and the AND identity $a\land b=ab$ give equations of degree at most two. A negative literal is $1+x$. Expanding the local equation and multiplying by $y$ produces ordinary variable-only monomials of degree at most three. The empty formula returns true on every input. An empty clause returns false and rules out every input. [Sparse phase semantics](../PhysicalPnp/CubicEncodingPhase.lean) · [CNF constructor](../PhysicalPnp/CubicEncoding.lean)

## What the observable tells us

For the bounded machine verifier, start with the raw input, a witness bound, and a clock. The repository’s parsimonious CNF gives each accepting bounded word exactly one model. Composing the two constructions identifies the signed gap divided by its known power of two with the accepting-witness count and the warm partition numerator’s residue. For polynomial bounds and clocks the emitted variables and monomials have explicit polynomial size. The formal equivalence `p_equals_np_iff_cubic_prediction` says that deciding positivity on the raw input in deterministic polynomial time for every fixed total verifier is equivalent to P = NP. [Verifier, warm residue and positivity theorems](../PhysicalPnp/CubicEncoding.lean) · [Parsimonious CNF](../PhysicalPnp/ParsimoniousCNF.lean)

The mean sign from a uniform assignment to the compiled phase is exactly $\#\mathrm{models}/2^{n+R}$. For a unique model, that mean is $2^{-(n+R)}$. Writing down the polynomial-size phase is inexpensive in records. Extracting its small signed imbalance is the computation still required. The compiler's Lean proofs bound representation size. A tape-machine clock for this compiler would require a separate implementation-cost proof. [Normalization theorem](../PhysicalPnp/CubicEncoding.lean)

The relation between sums over Boolean paths, cubic polynomials, and quantum circuit amplitudes is established in the literature. Here the checked result applies the construction to the repository’s particular verifier encoding and fixes the multiplicities, boundary conventions, and normalization. [Dawson et al. on polynomial path sums](https://arxiv.org/abs/quant-ph/0408129) · [Montanaro on cubic phases and quantum circuits](https://arxiv.org/abs/1607.08473)
