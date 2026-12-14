# Four selected representatives suffice for the large balanced type sets

**B4-CENSUS.** On the normalized balanced three-readout problem, every graph with at least five distinct nonzero column types has an accepting witness on at most **four** sites, without any unmarked helpers. With exactly four types, a direct four-site table and at most two successive three-way Pauli reductions finish the decision using the three-type solver. The four-site table replaces the larger profile contraction bound in the preceding completion proof. [Balanced normalization and three-type solver](balanced-three-readouts.md) · [General completion proof](balanced-three-completion.md)

For one representative per type in an ordered four-set $`T=(t_0,t_1,t_2,t_3)`$, encode $G$ by the bits of its six pairs in lexicographic order, first pair least significant. In the normalized order an oriented solution satisfies
```math
   (Bu)_1=1,\qquad (Bv)_2=1,\qquad (B(u+v))_3=1,
   \qquad u\mathbin{\&}(Gv)=v\mathbin{\&}(Gu).
```
Here the mask names 1, 2 and 3 on aggregate vectors indicate the first, second and third bit positions. Enumerate the 16 choices each of $u,v$ and the 64 graphs. A permutation of the three readout coordinates preserves feasibility by the aggregate-color criterion in BT-NORMAL. The ten orbits of four-sets have the following representatives.

| Four types | Orbit size | All rejecting graph masks on these representatives |
|---|---:|---|
| 1234 | 3 | 52 |
| 1235 | 6 | 52, 54 |
| 1237 | 3 | 52, 54, 60 |
| 1247 | 1 | none |
| 1256 | 3 | 45 |
| 1257 | 6 | none |
| 1356 | 3 | none |
| 1357 | 3 | 61, 62, 63 |
| 1367 | 6 | none |
| 3567 | 1 | none |

Of the 21 five-sets only $12345,12346,12456$ have every four-subset in an orbit allowing rejection, as a direct subset scan shows. They are coordinate permutations. On $12345$, rejection on $1234$ forces edge $12$ absent (the star centered at 4); rejection on $1245$ forces it present (the star centered at 2). Consequently among any five distinct representatives some four already succeed. Their spins extend to the input by zero. The checker also verifies this conflict on all $`21\cdot 2^{10}`$ five-type representative graphs.

**Four-type procedure.** For exactly four types, first test all ways to choose one representative of each. If there is a successful tuple, return its word. Otherwise every tuple has one of the rejecting templates for its labels. Whenever an edge bit is fixed across those templates, the entire rectangle between its types is constant. An unmarked component touching both of these types gives a witness. Indeed choose one representative of each such type with a neighbor in the component. Keep a shortest path between them through the component, ignoring their possible direct edge, and one representative per other type. Smooth the internal unmarked vertices by local complementation and deletion in path order. Shortestness excludes interior chords, so the endpoint edge toggles. Other edges incident with the two additional representatives may change, but the toggled bit alone rules out every rejecting template. Orient the resulting witness and lift it through the inverse unmarked shears.

1. For a single rejecting template every cross-type bit is fixed. Unless the helper test returned a witness, every unmarked component attaches to at most one marked type. Thus each whole type and its private helpers is an exact marked-sum module. Contract to four representatives and return the true answer there.
2. For a four-type set containing 7 that admits rejection, the 7 row is fixed complete to all other types. The helper test and contraction give a single universal marked site $v$ of type 7 and no unmarked neighbors. Delete $v$ in the zero-spin case or locally complement and delete it in the equal-spin-and-field case. These leave at most three types. In the zero-field case edge-pivot on $vw$ and delete $v$, where $w$ is any remaining marked site of type $a$. The mate $w$ now has type 7; other marked columns $x$ become $x+a$ with an optional addition of 7, and old unmarked sites become zero or 7. Thus the occupied nonzero classes modulo $`\langle7\rangle`$ are translated by the class of $a$, losing that class and retaining precisely one class per other original class. At most two nonzero quotient classes remain. Five or more types accept by the preceding theorem; every *possibly rejecting* four-set with 7 in the table uses all three nonzero quotient classes. Therefore any four-type result of this last branch accepts directly. Only at most three types require the previous solver.
3. The only remaining orbit is $1235$. Both templates require edges $15,25,35$. Thus the whole type 5 contracts to one universal marked site without unmarked neighbors, after the same helper test. Deletion and local complementation followed by deletion again leave at most three types. For the edge pivot choose type 1 as mate. Its new label is 5. The other old marked types $1,2,3$ yield respectively $`\{0,5\},\{3,6\},\{2,7\}`$, and an old unmarked vertex yields zero or 5. If there are at least five remaining types use the four-site witness theorem. With four types and no 7 the only possible set is $2356$, which has no rejecting template. With 7 use step 2. Smaller sets use the previous solver.

A fixed cross-type bit is tested using paths only when every representative tuple initially rejects. A solution found after smoothing works in the original graph because each complement preserves the readouts at an unmarked site and zero-extension at deletion is legal. In the Pauli branches the three raw local cases cover every dependent spin-field pair, and inverting the selected chart restores a witness. [Exact branch formulas](balanced-three-readouts.md)

[Independent checker](../experiments/balanced_pivot_descent.py) verifies the four-site table and the five-set consequence. It also constructs the pivoted graph and masks from direct changes of the local spin-field coordinates and compares the entire oriented aggregate-pair images, before testing the particular readouts. All 12,528 attained aggregate occurrences agreed across 189 universal 7 charts and 48 exceptional 5 charts, including extra copies and unmarked sites. All 192 nonempty subsets of non-7 labels with a chosen mate type satisfy the claimed quotient-class decrease.
