# Constructing the filter table from the verifier

There is an executable selector for the short affine-filter table. Given the verifier, input length, clock and certificate bound, `rawTable` computes settings that work on every public input of that length. It uses eight times the input length plus eight seeds per level. `compiledTable_correct` connects the construction to the first residue bit of the filtered verifier CNF. On the original binary word, `calibrated_decides` folds those tests into one formula whose parity gives the verdict. The construction runs finite sums whose domains can be exponential. One of its exact calibration decisions already encodes CNF satisfiability. [Raw and compiled tables](../PhysicalPnp/ConditionalIsolation.lean) · [Single formula on raw input](../PhysicalPnp/FilterComposition.lean) · [Affine isolation and its randomized origins](https://ics.uci.edu/~vazirani/ValVaz.pdf)

## The integers a calibration step needs

Fix the verifier and a hash level. For each still-uncovered public input $x$, let $u_x$ count all seeds at that level which fail to leave exactly one accepting witness. While choosing the current seed, let $v_x(P)$ count the failing completions of its fixed bit prefix $P$. With $t$ more whole seeds to fill, the numerator of the conditional expected number of uncovered inputs is

$$M(P)=\sum_{x\ \mathrm{uncovered}}v_x(P)\,u_x^t.$$

The two children of $P$ have equal numbers of completions, so choose the smaller numerator and continue. The preceding formula counts missed inputs with multiplicity when one completion misses several. At the end it equals the number of uncovered inputs. Given success density at least $1/B$ on each input and fewer than $2^r$ inputs, the initial expected count for $Br$ rows is below one. Thus the final integer is zero. This is the method of conditional probabilities applied to the filter table. [Integer identities and executable selection](../PhysicalPnp/ConditionalIsolationCore.lean) · [Raghavan’s derandomization method](https://doi.org/10.1016/0022-0000(88)90037-0)

With $n$ public bits, $u$ unfixed bits in the current seed and $h$ bits per whole seed, `prefix_bits` bounds the numerator by $M(P)<2^{n+u+ht+1}$. Its binary representation fits in $n+u+ht+1$ bits. Computing it from a raw bounded verifier can require enumerating public inputs, certificates and seed completions. The construction also groups each positive input by its witness count. Even for an always-positive family, `level_two_iff_unsat` proves that membership in the actual level-two group decides whether a supplied CNF is unsatisfiable. [Prefix size](../PhysicalPnp/ConditionalIsolationCore.lean) · [Level calibration](../PhysicalPnp/ConditionalIsolation.lean)

## The better first bit decides SAT

Given a CNF $F$ on $q$ variables, use four public inputs, each with a satisfiable CNF. A seed selects tag zero or tag one on the witnesses. These are two explicit one-bit affine filters. For two of the inputs, the surviving counts under the two tags are $1+\#F$ and $1$. A third input supplies counts $1$ and $0$. The fourth supplies $1$ and $1$. Each input has success probability at least one half. If $F$ has $c$ clauses and $\ell$ literal occurrences, each of the two gadget copies has exactly $c+q+1$ clauses and $\ell+c+2q+2$ literal occurrences. [CNF construction and affine filter](../PhysicalPnp/ConditionalIsolationSAT.lean)

| Source CNF | First child mass for zero | First child mass for one | Required first bit |
| --- | ---: | ---: | ---: |
| Unsatisfiable | 0 | 1 | 0 |
| Satisfiable | 2 | 1 | 1 |

The comparison holds for every positive table length. The smallest permitted child is forced even if the selector promises only to keep the conditional expectation from increasing. A polynomial-time implementation of that branch rule on succinct inputs would therefore decide SAT in polynomial time. On a one-variable unit clause the six-row selector evaluates to `100000`. On the same clause together with its negation it evaluates to `000000`. For both cases the fixed two-row table `01` already covers all four inputs. This distinguishes the cost of preserving this estimator from the cost of finding some covering table. The first-bit reduction uses the indicated two-filter distribution. [Strict comparison and the fixed-table bypass](../PhysicalPnp/ConditionalIsolationSAT.lean) · [Cook’s completeness result](https://doi.org/10.1145/800157.805047)

A broader count-free case holds when each input’s successful seeds satisfy one nonempty affine parity equation **in the seed bits**. The all-zero seed supplies output zero. If output one is achievable, a unit vector on an active coordinate supplies it. The same $h+1$ seeds work for every such family. Actual isolation asks whether an affine map **on witnesses** leaves exactly one survivor. That success condition depends on the whole witness family. Constructing a polynomial-time uniform table for general verifiers by another invariant, and computing the resulting exact readout, remain open here. [Structured construction](../PhysicalPnp/ConditionalIsolationCore.lean)
