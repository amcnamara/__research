# Positive parallel SAT decisions for a named witness with few inversions

Let \(X\) be the \(L=8\binom n3\) permission bits for proper signed clauses on \(n\) names. Zero requires a clause. Give the circuit nonadaptive decision gates for the **same** positive proper-SAT problem, on polynomially larger named sets. Each position sent to an oracle is a constant or a copy of one original \(X_c\). For every fixed \(0<\gamma<1\), there is a nonuniform polynomial-size outer circuit with \(\log_2 n+O_\gamma(1)\) NOT gates and \(O_\gamma(\log n)\) independent fair input bits. On each satisfiable \(X\) it returns a success flag and a genuine \(n\)-bit assignment with probability at least \(\gamma\). A false flag gives the zero output. Infeasible inputs always have a false flag. This inversion count is optimal up to the additive constant even with arbitrary increasing oracle gates. The cost of solving the SAT queries remains external.

Valiant and Vazirani's Theorem 1.1 reduces SAT to detecting a unique solution by random linear restrictions. Their Corollary 3.6 also uses successive nonempty cells for counting. Ben-David, Chor, Goldreich and Luby give the classical parallel randomized search-to-decision reduction. The tests below count every wire used to generate the queries and every inversion in the readout, including processing of raw fair inputs. The earlier paid-tape construction charges these gates but explicitly sorts all \(2^n\) witness predicates to find its scale. [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf) · [Ben-David, Chor, Goldreich and Luby](https://www.wisdom.weizmann.ac.il/~oded/PSX/aver.pdf) · [Earlier positive catalogue and lower bound](named-sat-witnesses-on-clause-permissions-and-binary-lists.md)

## A common scale from positive decisions

For the analysis let \(S\subseteq\{0,1\}^n\) be the available assignments and \(K=|S|>0\). For a uniform invertible affine permutation \(H\) of the binary cube, let \(Z_j\) count the elements of \(S\) whose images have their first \(j\) bits zero. All levels of one permutation are nested. The images of two distinct points are uniform ordered distinct words, so the inclusion indicators are negatively correlated. With \(\lambda=K2^{-j}\) this gives

\[
 \mathbb E Z_j=\lambda,\qquad \mathbb E[Z_j(Z_j-1)]\le\lambda^2,\qquad
 \lambda/(1+\lambda)\le\Pr[Z_j>0]\le\min(1,\lambda).
\]

The lower inequality uses Cauchy–Schwarz. Write \(a=\lfloor\log_2 K\rfloor\). At \(\min(n,a+1)\) the nonempty probability is at least \(1/3\). At \(a+3\), when that level exists, it is less than \(1/4\). Draw \(B=C(L+1)\) independent pilot permutations. For either of these two levels the empirical fraction deviates across \(7/24\) with probability at most \(\exp[-2B(1/24)^2]\). A union bound over at most \(2^L\) inputs fixes **one pilot list** that gets both inequalities right for every feasible formula. Take \(C\) large enough to make the sum less than one.

The circuit obtains only bucket nonemptiness at each level of each pilot. Define \(J\) as the largest level with at least \(\lceil7B/24\rceil\) nonempty replies and take level zero as always available. Ordinary positive sorting networks emit the tests \(J\ge j\). Put \(d=\min(n,J+1)\). On every nonempty input,
\(\min(n,a+1)\le J\le\min(n,a+2)\). At \(d<n\) the mean count in an independent trial cell belongs to \([1/8,1/2]\). The elementary bound \(\Pr[Z_d=1]\ge\mathbb E Z_d-\mathbb E[Z_d(Z_d-1)]\) is therefore at least \(1/16\). At \(d=n\) an injective map has exactly one preimage in the cell and \(K/2^n\ge1/8\), since \(n\le a+3\).

A reader tape consists of \(R=O_\gamma(1)\) independent new permutations. Choose \(R\) such that \(1-(15/16)^R>(1+\gamma)/2\). Independently of the fixed pilot list, draw a power-of-two library of \(T=O_\gamma(L+1)\) tapes. For each input Hoeffding's inequality bounds the probability of fewer than a \(\gamma\) fraction of successful tapes by \(\exp[-T(1-\gamma)^2/2]\). The union bound again covers the entire permission cube. Store one such library. Its index consists of \(h=\log_2 T\) ordinary fair bits. The advice for both libraries has \(O_\gamma((L+1)n^2)\) bits. These existence and sizing arguments do not provide a polynomial-time uniform construction of the advice.

## Every oracle argument in the original permission alphabet

Submit every level of every pilot in parallel. For each reader tape, trial and candidate level \(0\le j\le n\), submit at depth \(\min(n,j+1)\) the queries

1. whether the bucket contains any satisfying word,
2. whether it contains two distinct satisfying words, and
3. for each \(i\), whether it contains a satisfying word with \(x_i=1\).

The submission depends on the fixed libraries and \(n\) alone except for its positive copies of the original permissions. In particular the actual level and tape are selected only after all answers are available.

A single-word query copies the original clauses to one block of \(n\) names. Seven fixed proper clauses pin three fresh names to zero. A fixed affine equation becomes a chain of XOR gates, each printed by its four forbidden-corner clauses, and a unit on the final wire padded with two false names. Constant equations are simplified, with a false one requiring the all-positive pad clause. A named-bit query adds a padded positive unit on that old variable. For the two-word query copy every source permission to two disjoint old blocks and impose the same prefix on both. XOR corresponding old bits and require the disjunction of all \(n\) differences, splitting long ORs into proper ternaries. Thus distinctness is tested on the original assignments. All gate, unit and splitter clauses are fixed at zero permission, and every unused signed clause is set to one. No hash coefficient, guessed value, permission negation or oracle response is an input wire to any other query. [Forward writers](../experiments/positive_parallel_sat_queries_for_a_paid_witness.py)

There are \(O_\gamma(n B+T n(n+2))=O_\gamma(n^5)\) decision calls before sharing repeated queries. Each needs \(O(n^2)\) names, so even writing its complete \(8\binom{O(n^2)}3\) permission vector costs only \(O(n^6)\) fixed or copy wires. All forward positions together cost \(O_\gamma(n^{11})\). The succinct signed-row templates are smaller. These bounds include both original copies and all private gate names.

## Selecting one common witness

For tape \(y\in\{0,1\}^h\) and the true level \(J\), let \(z_i\) be the live count in its \(i\)th reader bucket at depth \(\min(n,J+1)\). The shared integer rank is

\[
  r=(2R+1)(J+|y|)+\sum_{i=1}^R\min(2,z_i).
\]

To test a proposed tape \(t\) use only the AND of its 1-positions in \(y\), which admits \(t\subseteq y\). To test a proposed level \(j\) use its pilot threshold. Every admitted \((j,t)\) has \(j+|t|\le J+|y|\), and only \((J,y)\) attains equality. A smaller phase costs more than all \(2R\) possible local flags combined. For each hypothesis use the two increasing replies \([z_i\ge1]\), \([z_i\ge2]\). Their sum gives \(\sum_i\min(2,z_i)\). OR all admitted tests reaching each integer cutoff. The largest cutoff reached is the displayed rank, whose exact level is decoded by binary search using at most
\(\lceil\log_2((2R+1)(n+h+1))\rceil\) shared NOTs. All other gates are AND, OR or constants, including every tape comparison. [Shared readout, also used by the earlier finite catalogue](../experiments/named_clique_witnesses_on_ordinary_edge_permissions.py)

At the true phase and an exact total of \(s\) local flags, a particular flag is zero precisely when at least \(s\) of the *other* flags are one. Fresh positive thresholds on those other flags therefore identify the first singleton without extra inversions. Earlier admitted hypotheses can contribute only at smaller ranks. If trial \(i\) is selected, emit its success bit and its \(n\) named-bit replies. Since there is exactly one original word in that same trial and bucket, every bit query reports a coordinate of the same word. Combining independently attainable coordinates from a nonsingleton bucket can fail even when both words satisfy the original formula. All hypothesis tests, positive thresholds, masked outputs and sorting networks have polynomial total size. [Singleton and skip identities](../lean/SingletonFromPositiveBucketCounts.lean) · [Rank domination](../lean/WitnessIsolationRank.lean)

The opposite-pair pin chain in the original permission lower bound applies with these oracle gates included. On a fixed fair tape and a fixed internal NOT-signature interval every remaining gate is increasing. A changing legal opposite-pair projection has constant weight. Each next uniformly random pin destroys a currently valid report with probability one half, and the same signature cannot pay again along that chain. With \(\Theta(n)\) pins, worst success \(\gamma\) requires \(q\ge\log_2 n-O_\gamma(1)\). The triple deletion bound similarly forces \(q+h\ge3\log_2 n-O(1)\) for mere positive success on every feasible input. Gate sharing and an increasing SAT decision oracle preserve these inequalities. [Original signature and pin bounds](named-sat-witnesses-on-clause-permissions-and-binary-lists.md)

## Full finite controls

On three names every subset of the eight words occurs on a different raw permission input. Eight translated pilot permutations and sixteen six-trial tapes give 763 distinct actual SAT queries. Independent solving checked all **195,328** answers. One entire raw vector per query supplied 874,304 physical input positions and 19,600 required clauses to a second unguarded parse and solve. The outer circuit has 100,837 gates, seven NOTs and four fair input bits. All 4,096 joint outputs were checked. Each of the 255 nonempty formulas passed on at least 11 of 16 tapes. There were 394 successful reports of the word zero and 142 abstentions across all inputs. Direct pinning checked 240 additional old-word pairs on four, five and seven names. The compiler's asymptotic probability proof chooses larger libraries when needed. The finite tape library was chosen by testing the small complete cube. [Executable controls](../experiments/check_positive_parallel_sat_queries_for_a_paid_witness.py)

The result supplies a polynomial number of forward SAT decisions and polynomial outer gate count at the optimal randomized inversion scale. Implementing those decisions by small ordinary circuits with the same shared-inversion budget is a further requirement for an unconditional witness circuit. The fixed numeral rank test in the earlier deterministic decoder is already expensive for positive gates even on a family with a common satisfying word. [Fixed-rank obstruction](the-first-degree-three-rank-test-on-proper-sat-permissions.md)
