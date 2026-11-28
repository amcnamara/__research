# A cubic bound for the two-occurrence split walk

Let \(q\) count work vertices and twice-used variables in the connected token graph of the mandatory-split walk, and \(d\) be its diameter. From every full input word the expected number of printed flips to reach **minimum native loss** is \(O(q^2(1+d))\), hence \(O(q^3)\). If the combinatorial Laplacian has a constant spectral gap the bound improves to \(O(q^2)\). This covers arbitrary signs and original widths one to three. The optimum is zero except on a fully paired tree of opposite-sign variables, where it is one. [Token construction and classification](uniform-repair-after-mandatory-occurrence-splitting.md)

Assume \(q\ge2\) and let \(L\) be the combinatorial Laplacian of the token graph. Its symmetric inverse \(G=L^+\) on constants' orthogonal complement satisfies \(LG=GL=I-{\bf1}{\bf1}^{T}/q\) and has zero column means. For a fixed vertex \(y\), \(G(y,y)-G(x,y)\) equals \(1/(3q)\) times the mean hitting time of \(y\) in the walk with transition \(1/3\) on each incident edge and holding otherwise. Both satisfy the same first-step equation and vanish at \(y\). The level-set hitting bound in the original proof puts this difference between zero and \(\operatorname{dist}(x,y)\). Thus \(|G(x,y)|\le d\). The operator norm also gives \(|G(x,y)|\le 1/\lambda_2(L)\). Use \(B=\min(d,1/\lambda_2(L))\).

For \(r\) surviving tokens at distinct vertices \(X_i\), take the nonnegative potential
\[
                    P=\sum_{i<j}\bigl[B-G(X_i,X_j)\bigr].
\]
Its value is at most \(B r(r-1)\). In one unrestricted proposal a uniformly chosen label attempts each incident edge with probability \(1/3\) and holds otherwise. For a specified pair at distinct \(x,y\) the mean increment of \(G(x,y)\) is
\[
        -[(LG)_{xy}+(GL)_{xy}]/(3r)=2/(3rq).
\]
The true next token set is obtained from this proposal by deleting the absorbed label or both colliding labels whenever the actual update reduces the native count. At an unpaired port the unrestricted walker holds and the real token is deleted. Each removed pair term is nonnegative, including at a proposed collision. Therefore, even on count-changing steps, the conditional drift of \(P\) is at most \(-(r-1)/(3q)\). The project supervisor supplied the two-tag Green function identity. Summing over the surviving pairs keeps its drift through the deletions.

Start an epoch at \(R\ge4\) tokens and stop it on first falling to at most \(R/2\). Before stopping the expected decrease is at least \(R/(12q)\). Truncation and summation give expected epoch time at most \(12BqR\). The successive starting counts are bounded by a geometric series with sum at most \(2q\), including random counts after overshoots. At counts two or three the same argument with drift \(1/(3q)\) reaches at most one in expected \(O(Bq)\) steps. The total before the last token is \(O(Bq^2)\).

A lone token needs \(O(q^2)\) additional attempted crossings on the remaining satisfiable cases. The unrestricted work walk crosses each paired port with probability \(1/6\). From one endpoint of an edge the expected time to the other is at most \(6q\) by the adjacent-vertex case of the level-set bound. Starting at the tail of a desired oriented edge, failing to choose it moves to at most one edge away. Repeated trials and returns therefore take \(O(q)\) expected attempts until that specific edge is crossed. Follow an Euler tour of the doubled work graph, starting at the current vertex. Each requested edge starts at the endpoint of the preceding completed one. In \(O(q^2)\) expected attempts every edge is crossed, which a surviving token cannot do if there is a cycle. For a specified unpaired port or same-sign edge the initial trip to its tail costs at most \(6q^2\), after which the same return bound applies. Each attempt uses at most \(5/2\) expected printed flips. On the exceptional tree the one-token state already attains the minimum. Single-vertex cases take bounded time directly.

The checker constructs the Green matrix over the rationals, verifies its Laplacian equations and sums the actual next pair costs on each projected configuration. This includes every counted printed transition that removes a tag. [Exact pair-potential calculation](../experiments/green_potential_for_split_repair.py)

    python3 -B experiments/green_potential_for_split_repair.py
