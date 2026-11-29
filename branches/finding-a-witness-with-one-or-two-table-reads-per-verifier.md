# Finding a witness with one or two table reads per verifier

On a finite Boolean table \(x\), suppose that a public family of deterministic verifiers accepts at least one witness name and at most \(s\) distinct names on every table. The cost of a solver is the maximum number of distinct **true table bits** it reads to return any valid name. Let \(D\) be the minimum cost over all such solvers. The verifier width is the largest number of distinct addresses on a realizable accepting path. Rejected paths can be longer. Ordinary computation, including preprocessing of the public relation, is free in this query model. [Reference procedure and its finite read theorem](first-read-colors-for-adaptive-verifier-witnesses.md)

At width one, \(D\le1\), independently of \(s\). At width two,
\[
       D\le 1+\lceil\log_2(8s)\rceil .
\]
For every positive integer \(s\) there is a total relation with exactly that maximum multiplicity and \(D=\lceil\log_2(2s)\rceil\). At \(s\ge2\) the example has intrinsic verifier width exactly two. Thus the worst optimal depth at width two is \(\log_2 s+O(1)\). At width three the established odd-charge cubic expander already forces \(D=\Omega(s)\) on some input with a single valid name. [Cubic defect lower bound](locating-a-unique-failed-row-on-a-signed-cubic-expander.md)

## Counting successful transcripts

Contract repeated reads of an address and discard inconsistent paths. A realizable accepting leaf fixing \(j\) bits has uniform table mass \(2^{-j}\). The leaves of each single deterministic name are disjoint, including when many leaves return acceptance. Therefore the sum of the masses of all accepting leaves of all names equals the expected number of valid names and is at most \(s\). At most \(2^j s\) leaves have width at most \(j\). This statement counts leaves before identifying duplicated patterns carried by different names.

An empty accepting path supplies a constant answer. With only unary leaves, either some address occurs with both signs or there is a table avoiding every leaf. Totality forces the former. One read then selects a name. Two complementary single-literal names attain one read. Duplicating names can increase the multiplicity on either side.

At width two replace each accepting path by the clause forbidding its read values, retaining its name. The resulting 2-CNF is unsatisfiable and has \(m\le4s\) clauses. For a binary accepting pattern \(a,b\) on signed literals, insert the implication edges \(a\to\neg b\) and \(b\to\neg a\). A unary pattern \(a\) gives \(a\to\neg a\). A strongly connected component contains complementary literals \(z,\neg z\). Otherwise a reverse topological choice of the paired components gives a satisfying assignment. Choose a simple directed path in each direction between these literals. Each has at most \(2m\) edges. Read \(z\) to select a path with true first literal and false last literal. Bisection preserves these endpoint values whatever the intermediate literal values are. In at most \(\lceil\log_2(2m)\rceil\) more reads it finds adjacent true and false literals. Their labeled edge returns a verified name. This uses the width-two search argument of Lovász, Naor, Newman and Wigderson, with input size replaced here by simultaneous accepted-name multiplicity through the leaf-mass identity. Their Theorem 4.1 characterizes the clause-search depth up to an additive constant using a smallest unsatisfiable subformula. [Primary paper, section 4](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/LNNW91/search.pdf)

For the lower example take \(L=2s\), a public constant \(x_0=1\), a public constant \(x_L=0\), and independent addresses \(x_1,\ldots,x_{L-1}\). A valid name is any edge \(i\) with \(x_i=1,x_{i+1}=0\). Descents are nonadjacent and an alternating assignment realizes \(s\) descents. The \(L\) words with a single transition from ones to zeros each have a different unique answer. Every correct binary tree has at least \(L\) leaves. Bisection between the two public endpoints attains \(\lceil\log_2 L\rceil\) even when the input oscillates.

## When both short and long verifiers can succeed

For a general finite width cap \(v\), let \(s_j\) be the maximum number of valid names which actually read at least \(j\) distinct addresses at the same table, setting \(s_j=0\) for \(j>v\). One deterministic solver has cost at most
\[
       1+\lceil\log_2(8s)\rceil
          +3s_3+\sum_{j=3}^v j\,s_j .
\]
The contribution from the many names with short accepting paths is logarithmic. At a current transcript take all originally width-at-most-two leaves and restrict them by the observed bits. If they cover the current cylinder, apply the implication search inside it. Discarding inconsistent leaves and simplifying fixed literals gives the same mass bound in the restricted uniform measure. A constant path here costs zero.

Otherwise find a reference extension avoiding every short leaf by solving the associated satisfiable 2-CNF. By totality some name accepts there, and every accepted name there has an originally long path. Query all fresh addresses on one such path. Return its name if its bits match. After a disagreement repeat. Each failed comparison has a fresh read. All the long-path rounds together obey the profile count from the first-read color argument, including the final matching round if present. At levels one and two the number of names of the selected kind per color is at most \(s_3\), since each selected path replays with its full original width on its color table. At higher levels the cap is \(s_j\). This gives the displayed charge; the short-path search runs at most once. If there are no short leaves, the procedure simply ends on its first matched long reference. Enumerating leaves and finding an accepted name at a reference are public computation in this result. With explicit path lists the width-two stage itself takes polynomial ordinary time.

## Finite checks

The implementation accepts real path lists, including repeated agreeing reads. It chooses both directed paths before seeing the unknown bits, memoizes true queries and returns a supplied name on a failed implication. An independent minimax tree allows every name common to all completions, including a name valid on several separate leaves. The replay checked 352 optimal depths, 6,695 full words, 162 rejected incomplete covers and 4,094 chain words with their exact cap. [Implication search](../experiments/searching_two_read_witnesses.py) · [Independent checker](../experiments/check_searching_two_read_witnesses.py)

    python3 -B experiments/check_searching_two_read_witnesses.py
