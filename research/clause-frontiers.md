# How much information must survive a partial SAT search?

After reading part of a formula, a device might need to answer any subsequent choice of the unread bits. Its *continuation function* gives that answer for every such choice. The same function can have radically different memory costs depending on how the machine represents it.

## A reader that recovers a witness

The executable reader keeps a list of CNFs. A suffix is accepted when at least one member accepts it. To forget a variable, the reader substitutes both Boolean values. If every clause in one branch follows from a single, stronger clause in the other, it keeps the branch that admits more continuations. Otherwise it can combine the two branches exactly. For common rows $D$ and remaining row lists $A,B$, the combination is

$$
(D\land A)\lor(D\land B)
= D\land\bigwedge_{c\in A,\ d\in B}(c\lor d).
$$

Before building that product the reader checks its number of pairs against a budget. Afterwards it removes tautologies, repeated literals and subsumed rows, then checks the retained size. If the merge exceeds either allowance, it keeps both branches. The reverse pass uses the intermediate formulas to reconstruct a full satisfying setting. Every budget gives the correct verdict on the original binary SAT language, and every returned mask passes the native verifier. Completeness includes malformed words, an empty formula, empty clauses, repeated literals and numeric names with different spellings. [Merge identity and caps](../PhysicalPnp/ClauseFrontierMerge.lean) · [Executable raw reader](../PhysicalPnp/ClauseFrontierSearch.lean)

Across all 9,724 ordered formulas with two variables, up to three rows and up to two literals per row, all six decisions per formula agreed with an independently evaluated truth table. Five used different frontier policies and one used affine substitution. A separate raw check exercised the original verifier and the single-head writer. [Executable reproduction](../scripts/CheckClauseFrontiers.lean)

## Where every fixed order loses information

Give each pair of data bits an output constrained to their XOR by four ternary clauses. At the point when exactly half of the $2m$ data bits have been read, match each read bit to an unread one. Give both endpoints of a matched pair the same chosen bit. Its XOR output is then zero wherever the input order placed it. Each of the $2^m$ choices gives a legal full setting. Splicing a prefix from one choice to the suffix of another violates the equation of a mismatched pair. Even an arbitrary realizable prefix can accept at most one of the reserved suffixes.

The resulting lower bound holds for maximal sets of satisfied rows, maximal true continuation sets, and the actual reader with disjunctive merges disabled. Optimizing the variable order cannot remove this cost on the family. These formulas have explicit witnesses. [Pair constraints and cut proof](../PhysicalPnp/ClauseFrontierOrderCuts.lean) · [Lower bound for the executed frontier](../PhysicalPnp/ClauseFrontierOrderSearch.lean)

## Where combining arbitrary branches still costs space

A second family consists of two short chains of ternary parity constraints. Their private bits can be filled in exactly when the public separator has odd parity. On the raw file, a suffix of tautologies fixes the dense parser's default reading order. After the private names have been processed, the actual frontier represents precisely that parity function. The files have at most $310(n+2)^2$ bits for $n$ public coordinates. Every positive $n$ has a public satisfying witness. [Default parser and exact cut](../PhysicalPnp/ClauseFrontierDefaultOrder.lean) · [Witness and raw growth theorem](../PhysicalPnp/ClauseFrontierDefaultOrderGrowth.lean)

For any fixed polynomial in file length there are arbitrarily large members on which **every choice of merge cap** exceeds that polynomial in alternative and clause headers alone. The proof applies to *any* exact union of CNFs using only the unread bits, even a cover chosen individually for the file. It does not depend on how the reader found it.

1. On a subcube where every unsatisfied row has at most $k$ free names, a CNF accepting just one parity misses at least one of the $2^k$ patterns in a suitable block of $k$ sites. A failed row at one rejected setting supplies the forbidden pattern. Choosing a fresh block after each restriction gives at most $(2^k-1)^t$ accepted settings per alternative on $kt$ free sites. Parity accepts exactly half of that subcube. [Capacity proof](../PhysicalPnp/ClauseFrontierCapacity.lean)
2. To handle unrestricted widths, arrange the names in a rectangle and leave one free coordinate per row of the rectangle. Truncate the scope of each clause to at most $w$ names. A union bound picks a transversal meeting each truncated scope in fewer than $k$ names. A second count finds one exterior assignment that satisfies every long clause simultaneously. Both counts allow overlapping scopes and arbitrary literal signs. [Transversal count](../PhysicalPnp/ClauseFrontierTransversal.lean) · [Exterior assignment](../PhysicalPnp/ClauseFrontierPins.lean) · [Combined restriction](../PhysicalPnp/ClauseFrontierRestriction.lean)
3. Fix a proposed polynomial budget. Choose constant $k$ larger than its exponent in the scale parameter. On growing rectangles the capacity in step 1 falls exponentially short of half the remaining cube. The dimensions and raw bit length grow polynomially in the scale parameter, which yields the claimed raw bound. [Growth argument](../PhysicalPnp/ClauseFrontierGrowth.lean) · [Transfer to serialized files](../PhysicalPnp/ClauseFrontierChainScale.lean)

Keeping $h$ auxiliary bits gives a further escape route. Fixing all their values expands a table of $S$ headers to at most $2^h S$ ordinary headers. On this family, polynomial $S$ therefore requires more than any fixed polynomial number of auxiliary configurations along the corresponding hard instances. A sequential scan of the separator uses one Boolean accumulator and one update per input bit. The scan computes the very same projected predicate. Its input storage and access are separate resources. [Hidden-configuration tradeoff](../PhysicalPnp/ClauseFrontierAuxiliary.lean) · [One-bit scan](../PhysicalPnp/ClauseFrontierChainScale.lean)

## What the public algebra buys

The affine reader groups clauses by their signed patterns, extracts equations and computes which independent Gaussian directions the remaining nonlinear clauses can observe. Directions invisible to those clauses can be filled back into a complete witness. Both SAT and UNSAT are decided exactly with this method. The number of exposed directions can grow with the file. [Projected search and raw decision](../PhysicalPnp/ClauseFrontierAffineProjection.lean)

On one growing family the nonlinear clauses touch the parity core on four sites. Both verdicts require at most five Gaussian fits and sixteen candidate assignment checks. At a specified cut of the same positive file, the reader with merges disabled retains at least $2^n$ alternatives. The work proof counts elimination, back substitution and original-clause checks separately. Its starting point is the extracted constraint data. Additional proofs account for the parser's renumbering. [Interacting family](../PhysicalPnp/ClauseFrontierAffineMixed.lean) · [Indexed work](../PhysicalPnp/ClauseFrontierAffineWork.lean) · [Raw transfer](../PhysicalPnp/ClauseFrontierAffineRaw.lean)

The underlying complexity of representing parity at depth three is established research. Paturi, Pudlák and Zane give a sharper general circuit lower bound. Emdin and colleagues quantify the number of auxiliary variables needed in parity encodings. The contribution here is the verified transfer to a physical continuation interface and an actual raw SAT reader, together with a constructive way to avoid the bottleneck on mixed formulas. Related structured SAT algorithms also use the number of distinct residuals or precisely satisfied clause sets. [Satisfiability coding lemma](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/PaturiPudlakZane_1999_cjtcs.pdf) · [CNF encodings of parity](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.47) · [Bova and Slivovsky](https://arxiv.org/abs/1411.5494) · [Sæther, Telle and Vatshelle](https://arxiv.org/abs/1402.6485)

The unresolved algorithmic question is how to find a representation with both polynomial storage and polynomial update work on *every* input. Computing the ideal semantic merger is itself SAT-hard on a family with known satisfying completions. [Native merger equivalence](clause-frontier-semantic.md)
