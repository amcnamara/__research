# A signed path projection into one protected matching proof

Let $X$ be the $`n\times n`$ matrix of denied cross permissions in the numbered HALF-CLIQUE host, $`n\ge2`$. A perfect matching in $X$ makes the physical CNF unsatisfiable. On the other side Hall's theorem gives an independent set of $n+1$ vertices in the missing graph, hence a named satisfying word of the CNF. There is a uniform signed literal projection from **every** such matrix into a new numbered host. For each source side, one fixed polynomial-length forward DRAT file verifies all its projected negatives using the stock checker's alternate pivot search. Every projected positive has a satisfying word that can be pulled back to the original host. [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) · [Known-degree proof and executable file](a-protected-alternate-pivot-file-for-known-matching-row-degrees.md)

## Path layout

The new shore size is $m=n^2+1$. Its left vertices are $`L_{ij}`$ and one dummy $`L_*`$. Its right vertices are the $n$ old columns $`R_j`$, the $n(n-1)$ links $`H_{ik}`$ for $`1\le k\lt n`$, and a single dummy $D$. All assertions about edges below refer to denied permissions.

* $`L_{ij}R_j`$ copies $`X_{ij}`$, and $`L_{ij}D`$ copies its complement.
* $`H_{ik}`$ is always joined to $`L_{ik}`$ and $`L_{i,k+1}`$. The dummy edge $`L_*D`$ is always present. Every other coordinate is zero.

The executable also handles a single source cell $x$. Its two-by-two target has rows $(x,1-x)$ and $(0,1)$, both of known degree one. Its matching rank is one for $x=0$ and two for $x=1$. The bounds below on distinct path endpoints and on necessary coordinate copies are stated for $`n\ge2`$.

There are exactly $2n^2$ varying coordinates and $2n(n-1)+1$ fixed edges. Each matrix in the image has $3n^2-2n+1$ edges. Its $2n$ path-end rows have degree two, its $n(n-2)$ interior rows have degree three, and its dummy row has degree one. These are public exact row counts. The known-degree proof therefore applies verbatim. It retains every received switch and every private pad. Its matrix-exposure stage has

```math
  2n\binom m3+n(n-2)\binom m4+\binom m2
```

positive clauses of width at most four. The remaining circuit and routing terms have $O(m^4)$ operations. The projected physical input with $2m+2$ vertices has $`3696+25880\binom{2m+2}{2}`$ ternary clauses. The transformation reads the received signed cells directly and copies either spelling or a constant to a specified target cell. [Projection and witness maps](../experiments/signed_path_projection_into_known_matching_degrees.py)

## Matching and clique witnesses

Every target perfect matching uses $`L_*D`$. Within group $i$, the private links occupy $n-1$ copies, and the remaining copy $`L_{ij}`$ must use $`R_j`$. The $n$ external edges constitute an original perfect matching. Conversely, given its choice $j$, send copies left of $j$ to their right adjacent link, and copies right of $j$ to their left adjacent link. This is the unique internal perfect extension, by removing successive endpoints. Thus perfect matchings correspond bijectively.

More generally, writing $`\nu`$ for maximum matching size, one has $`\nu(X')=n(n-1)+1+\nu(X)`$. The preceding extension works also on a partial source matching by leaving one copy unmatched in each unused group and covering all private links. For the reverse inequality, first arrange for $`L_*D`$ in a maximum target matching, exchanging the edge at $D$ if necessary. Each group uses at most $n-1$ edges unless it uses an external column, and always uses at most $n$. Selecting one external edge from each group that uses one gives a source matching. This bounds the number of such groups by $`\nu(X)`$.

The clique pullback applies to **any** independent set of size at least $m+1$ in the target missing graph. Let $A$ contain those rows $i$ for which all $n$ copies occur on the left, and let $B$ be the selected original right columns. An incomplete group contributes at most $n-1$ selected copies and links together. Pick one absent copy and map each selected copy to its adjacent link toward the gap. This maps injectively to unselected links. A complete group contributes $n$, and the dummy pair contributes at most one. Consequently

```math
   m+1\le n(n-1)+|A|+|B|+1,
   \qquad |A|+|B|\ge n+1.
```

Every edge between $A$ and $B$ is absent from $X$. Any $n+1$ of their vertices yield a full source word using the original lifts and private zeros. Conversely, from a source independent set select all copies in its left groups, all links in the other groups, its original right columns and $`L_*`$. This gives exactly $m+1$ selected vertices when the starting set has size $n+1$. Both witness maps are uniform and polynomial.

## Cost of fixed row degrees

Consider any signed literal projection into a square target of side $s$ where each row has an input-independent exact degree at most $K$ on all source matrices having perfect matchings. Each of the $n^2$ source bits must be represented somewhere if the projection preserves the decision. A permutation through that bit changes decision when it is deleted. The all-ones matrix and the matrix missing just that bit both still have perfect matchings for $`n\ge2`$. Comparing their degrees in each row shows the positive and negative occurrences of that bit have the same multiplicity **in each row**. Thus each source bit occupies at least two target coordinates and consumes at least one present edge at the all-ones input. Hence $`sK\ge n^2`$. In particular a literal projection using only positive copies and constants cannot meet the prescribed degrees on all matching negatives while preserving the decision. The path construction attains the minimum possible number of nonconstant coordinates and the optimal order of shore size for fixed $K$. The degree hypothesis concerns the target representation. The unchanged original matrix can have arbitrary row counts. A single protected proof for all those unpaired originals remains open.

## Executable checks

The checker enumerates the local path independent sets through length sixteen, lifts every permutation through side seven, and compares independently computed maximum matching sizes on every source matrix of sides two through four. Its stock mode constructs $n=2,m=5$, writes both full physical formulas, rereads all signed switches and private rows, uses the same fixed target proof on both decisions, and reconstructs the source witness from the target. On positives it rescores both full named bit vectors. It also runs the unprojected degree-one file on the source and the written-pivot checker on the projected input. [Verifier and physical entry](../experiments/check_a_single_stock_file_on_signed_path_projections.py)

The independent arithmetic suite checked 131,068 path selections, 5,912 named lifts and 66,064 exact maximum-rank identities. The physical file has 357,044 operations and SHA-256 `73bee504aa4d9a4e07b07fa017ecf602e8a4540dc0d05cb97f893e8df3a6bff5`. It deletes 100 public-body clauses and zero learned, switch or pad clauses. On the all-zero source, the stock checker rejected the proposed refutation, and the target clique pulled back to vertices 1, 2, 3. The two complete words satisfied all 2,103,672 clauses on the target and source combined.

For growing inputs the executable positive reader evaluates the published polynomial Hall-clique circuit on the positive target permissions. It completes those vertex bits in the target, reads the selected physical names, and pulls back an original word as above. On all sixteen path images its side-five circuit used five shared NOTs, returned six selected target vertices on each of the nine positives, and returned zero on each of the seven matching inputs. The five count the reader on the projected positive permissions. The signed re-encoding itself uses both polarities of each source bit. The tiny subset enumeration supplies an independent witness control. [Positive-permission Hall circuit](naming-a-hall-clique-on-positive-cross-permissions.md)

For column $j$ numbered from zero, a denied cell in a row of degree $k$ is the written first pivot of exactly $`\binom{m-j-1}{k}`$ positive row conflicts. The number of necessary departures is the sum of these values over the received missing edges. On the side-two projection it is $`2+6(X_{00}+X_{10})+3(X_{01}+X_{11})`$. The constant term comes from the fixed private links. At every larger side the private link in column $n$ at the first path endpoint is followed by at least two columns. Hence even the all-zero source forces a departure on its projected conflict prefix.

On the two original permutations (source masks 9 and 6), stock accepted the same 357,044-operation file on the projected 1,711,776 clauses and the written checker rejected both. Both actual traces recorded eleven departures. Re-evaluating the submitted matching circuit on the forced target signs and restricting the named matching returned source permutations $(0,1)$ and $(1,0)$. Their target input hashes were `bd73f512dc59e9d7f8e76d465b8f58769961718a245ccc9da9a5bceac56ec9e1` and `2204da4a9f7e9bcc75a19b8a634cc0789b843190fc95e0df8dfd07827349e98f`. [Linear-size alternative, including the positive-input encoding cost](packing-complementary-matching-permissions-into-one-protected-file.md)

The clean archive of `b2defc29` verified all sixteen source signs with the frozen path file. Stock accepted all seven matching negatives and rejected all nine positives. The written checker accepted zero, and the older degree-one proof on the unprojected source accepted two. The sixteen stock traces recorded 176 departures in total, in agreement with the displayed formula on every input. The nine full target and original SAT-word pairs satisfied all 18,933,048 literal clauses. SHA-256 of the concatenated binary SHA-256 input digests, in source-mask order 0 through 15, was `186523b7ce389cddb86fa33f325c6b337ab42d0d7674ab74f73b50ae7ae7dfe0`. On source masks 1, 2, 4 and 8 the target Hall circuit and the independent subset enumeration chose different valid cliques.
