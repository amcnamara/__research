# Can parity masks certify that a witness set is empty?

Suppose a device hides the set $W$ of valid $s$-bit witnesses. A reader may name **any** mask $M$ of possible witnesses and obtain the exact bit $|W\cap M|\bmod 2$ for one query. It may use each reply to choose its next mask or stop. With $s=16$, the optimal deterministic number of queries on the empty input depends sharply on the promise about $W$. [Lean theorems](../PhysicalPnp/ParityQueries.lean)

| Permitted witness relations | Optimal empty-input queries |
| --- | ---: |
| At most one witness | 1 |
| At most two witnesses | 17 |
| Arbitrary witness set | 65,536 |

One full mask detects a unique witness. Under the two-witness promise, query the full mask and the sixteen masks that select witnesses with a one in a particular coordinate. Two distinct witnesses differ somewhere, so at least one coordinate mask detects them. To prove optimality, record the reply vector each singleton would give to the empty input’s chosen masks. Every singleton needs a nonzero vector. Two equal vectors would cancel on their two-point union. Thus $t$ queries need $2^t\ge 2^s+1$, giving $t\ge s+1$. More generally, correctness for support up to $2d$ requires distinct reply vectors for every support of size at most $d$. See `two_witness_lower`, `two_witness_upper` and `sparse_ball_bound`. [Lean proofs](../PhysicalPnp/ParityQueries.lean)

## The adversary can have a short description

Follow a proposed reader on the empty relation. It asks $t$ masks and hears zero each time. If $t<2^s$, take any $t+1$ candidate points. Their $2^{t+1}$ subfamilies have at most $2^t$ reply vectors, so two distinct subfamilies share one. Their symmetric difference is nonempty, contains at most $t+1$ points and returns zero to every one of those masks. The adaptive reader therefore issues identical queries, hears identical answers, stops at the same time and returns the same verdict. Querying all singleton masks attains the $2^s$ bound. [Adversary, full transcripts and matching upper bound](../PhysicalPnp/ParityQueries.lean)

The hidden alternative can be written as a disjunction with one conjunction of $s$ literals for each of its points, at most $s(t+1)$ literal occurrences in total. The support estimate is sharp. On $t+1$ points, ask $t$ masks pairing each point after the first with the first point. Zero responses force all their membership bits to agree. The only nonempty possibility is the entire set of $t+1$ points. See `small_DNF_collision`, `pointDNF_size` and `compareFirst_kernel`. [Lean proofs](../PhysicalPnp/ParityQueries.lean)

## Random masks and access to the input

For each **fixed** nonempty $W$, exactly half of all masks return one. Pick a witness $w\in W$ and toggle it in each mask. This pairs every miss with a hit. With $d$ independent uniform masks the probability of missing all witnesses is exactly $2^{-d}$, while the empty relation always gives zero. A mask drawn uniformly from every subset has $2^s$ independent membership bits. The query count charges a whole exact parity evaluation as one operation. The repository’s affine-hash isolation construction separately studies short random descriptions of masks that can be applied to an explicit verifier. [Exact random-mask counts](../PhysicalPnp/ParityQueries.lean) · [Affine isolation](witness-isolation.md)

The lower bound quantifies over one deterministic strategy whose only information about the relation comes from its replies. The indistinguishable relation may depend on that strategy. With an explicit verifier input $x$, an algorithm can read its clauses, choose masks as a function of $x$ or decide from its syntax. In particular, the explicit point-list DNF is satisfiable exactly when its list has at least one row. The theorem locates an oracle limitation. An inference about P versus NP would require an additional argument covering algorithms with direct access to $x$. Parity decision trees are an established model in Boolean complexity. [Zhang and Shi](https://arxiv.org/abs/1004.0436) · [Chistopolskaya and Podolskii](https://arxiv.org/abs/1810.08668)
