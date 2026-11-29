# The radius needed to sample a passing word on signed junction covers

There are pairs of connected, bounded-degree ordinary source formulas of logarithmic incidence girth and logarithmic diameter. One is perfect and the other loses at least \(3s/32\) of its \(s\) clauses. On the perfect member, a sampler using independent private randomness inside small signed neighborhoods has exponentially small probability of reporting a passing word, even after a positive linear number of informed source edits. A circuit of local channels with a product input satisfies the same bound. At a sufficiently large constant times \(\log s\) radius a classical sampler with temporary random identifiers can produce a perfect word in polynomial time.

The locality graph here is the **source incidence graph** carrying the exact contracted three-bit clause weights. The statistic and importance moment concern the entire printed law, with any conditional completion of the reported source bits. The original microscopic printer also has a common retained anchor. Allowing unrestricted communication through that anchor changes the locality graph. [Native law and readout](sat-loss-at-five-row-private-junctions.md) · [Ordinary covers with identical deterministic messages](ordinary-signed-covers-with-identical-junction-messages.md)

The word and physical-moment obstruction also holds on the microscopic graph for $p\le c\log s$ coherent native cost layers and local mixers, with globally fitted common angles, at a sufficiently small $c>0$. Fixing the hub's control history recovers a bounded-propagation circuit on the punctured print, and the full estimate pays for both coherent histories and angle selection on concealed names. [Physical common-anchor proof](coherent-anchor-pulses-on-matched-native-verifier-covers.md)

## A dense high-girth source with a short spanning tree

Let \(D=3072\), let \(n\) be sufficiently large and odd, and put \(L=\lfloor(\log_{6145} n)/2\rfloor\). Start with scopes \((v,2v,2v+1)\) for \(1\le v\le(n-1)/2\). The incidence graph of these scopes is a tree. It contains every variable, has source degrees at most two, and all its sites lie within \(2\lceil\log_2(n+1)\rceil+1\) incidence edges of the root. Retain these scopes throughout.

In the primal graph two variables are neighbors when they share a scope. Among sites of degree below \(D\), choose a site \(a\), then a site \(b\) outside its radius-\((L-1)\) ball, then a site \(c\) outside both such balls. Add \((a,b,c)\) and continue. Stop if one choice fails or all sites are saturated. The primal degree is at most \(2D\), so each ball contains at most \((2D+1)^L\le\sqrt n\) sites. At termination all but at most \(2\sqrt n\) variables have degree \(D\). The number of scopes is
\[
     896n\ \le\ (D/3)(n-2\sqrt n)\ \le\ m\ \le\ 1024n
\]
for sufficiently large \(n\). Every cycle newly created uses the new clause and two of its variables. Its old part has incidence length at least \(2L\). Thus the final incidence girth exceeds \(2L\), all scopes are ordinary and no variable pair repeats. The permanent tree keeps the diameter logarithmic as new clauses are added. Lexicographic choices and breadth-first searches implement this construction in polynomial time.

Independently choose each clause's forbidden corner uniformly from its eight possibilities. For every fixed word, its loss is \(\operatorname{Bin}(m,1/8)\). The lower-tail Chernoff bound for a relative drop of \(1/8\) gives
\[
 \Pr\bigl[\exists x:\ V_0(x)<7m/64\bigr]\le2^n e^{-m/1024}<e^{-n/8}.
\]
In the last step \(m\ge896n\) and \(\log 2<3/4\). Fix any signing outside this event. The proof applies to every such signing. The polynomial-time random constructor succeeds with the stated probability.

There is also a deterministic choice if exponential construction time is allowed. Put \(z=49/57\). Starting with equal assignment weights, choose on each scope the corner currently carrying the largest total weight. Multiply the weights of words in that corner by \(z\). The total is multiplied by at most \((7+z)/8\) at every step. The exact rational inequality
\[
       2\left[\left((7+z)/8\right)^{64}/z^7\right]^{14}<1
\]
therefore puts the final sum below \(z^{7m/64}\) whenever \(m\ge896n\). A single word losing at most \(7m/64\) would already contribute at least this much. The implementation uses integer weights throughout.

## Two connected double covers and two long walks

Take a breadth-first spanning tree of the signed incidence graph. Choose two edges outside the tree at distinct clause nodes. They exist because the graph has \(2m-n+1\) edges outside the tree and each clause meets at most two of them. At each chosen clause put its selected incidence in the third port, reordering the same way on both inputs. Each non-tree edge together with its tree path specifies a fundamental closed walk \(W_0,W_1\). Its length is at least the girth, and at most twice the spanning tree height plus one.

For each port its offset is in \(\mathbb F_2\); it joins a clause sheet \(j\) to variable sheet \(j+\text{offset}\). On YES the first port has offset zero, and the second has offset \(1+a+b\), where \(a,b\) are the first two literal negation indicators. A source word giving a variable its sheet bit satisfies every clause because its first two literal truth values are opposite. The third offsets may be set freely. Use zero except at the two designated non-tree ports. Set them to make the returns of \(W_0,W_1\) respectively the transposition and identity. Each walk uses its own designated non-tree edge once and uses only tree edges otherwise, so the choices are independent.

On NO use zero offsets except for the second distinguished third port. Make its offset one. The same pair of returns is now identity and transposition. Each cover is connected because one return interchanges the sheets. The NO differs from two straight copies at just two clauses. Consequently for \(s=2m\) every NO word has
\[
              V_{\rm NO}\ge 7s/64-2.
\]
Both covers have maximum source degree \(D\), incidence girth \(>2L\), and diameter \(O(\log n)\). For the last assertion, the tree lifts permit travel between any vertex and a root sheet in at most the tree height \(h\); the transposing rooted walk has length at most \(2h+1\). The cover diameter is at most \(4h+1\). The extra clauses preserve the logarithmic height bound for the base BFS tree, since each lies one edge from an old variable. All return cycle lengths survive independent renumbering in every fiber.

## Independent marks and product-input quantum circuits

For a fixed choice of parameters, at each variable let the reported bit use its signed radius-\(r\) incidence neighborhood, with private independent random marks at the sites. Base labels, signs, named ports, and separate rules for every base site and layer are allowed. Equivalently the local rule must agree under an isomorphism preserving this data and carrying along the random marks. Common independent randomness can be conditioned on. Global parameter choices may even use the YES instance if the same fixed rule remains defined on the paired NO. A deterministic label specific to one sheet is additional advice.

The quantum version uses product input blocks and fresh product ancillas, operations on the signed incidence graph with bounded propagation, and final site measurements. Require that the whole backwards computation of each reported bit lies within its radius-\(r\) ball and is specified there in the same way on both lifts. Local measurements and classical feed-forward along these edges count toward \(r\). For ordinary local circuits, disjoint geometric backwards cones use disjoint input registers, gates and independent ancillas, hence give joint independence. Shared classical parameter choices are allowed as above. This last independence uses the circuit construction and product resources. [Local circuit concentration for NAE clauses](depth-of-native-nae-clause-circuits.md) · [Farhi, Gamarnik and Gutmann, local quantum optimization circuits](https://arxiv.org/abs/2005.08747)

For \(0\le r\le L-2\) the three output bits of a clause use only its radius-\((r+1)\) ball. That ball in the base is a tree since \(2(r+1)+1<2L\). Its inverse image about either clause copy maps isomorphically to it, including all signed port labels and independent input laws. The joint three-bit output and hence the expected failure are identical on corresponding clauses of YES and NO. This compares actual neighborhoods with privately correlated outputs. Summing transfers the lower bound \(\mathbb E_{\rm YES} V\ge7s/64-2\), uniformly in the chosen parameters.

Join two clause centers when their incidence distance is at most \(2(r+1)\). Greedy coloring requires at most
\[
   K=1+3(D-1)\sum_{j=0}^{r}\big[2(D-1)\big]^j
      \le 2\cdot6142^{r+1}
\]
colors: from a clause choose one of three first variables, then a different clause at that variable, and on later steps one of two onward variables. The failures within each color are jointly independent. For centered indicators \(X_c\), generalized Hölder across the \(K\) colors, followed by the independent bounded-variable moment bound in each color, gives
\(\mathbb E e^{-\lambda\sum X_c}\le e^{\lambda^2Ks/8}\).
Indeed each factor with exponent \(K\lambda\) costs at most \(e^{(K\lambda)^2/8}\) per indicator before its \(K\)-th root. Optimizing gives lower-tail probability at most \(e^{-2u^2/(Ks)}\) at distance \(u\) below the mean.

Allow \(T\) generated words whose marginal laws obey the local rule. They may be dependent. One may also choose the next rule after earlier outcomes when its fresh conditional law meets the hypotheses. Give the final selector the full formula, permit up to \(e\le s/(256D)\) informed source-bit edits to the selected word, and allow any completion on all remaining microscopic sites. An edit removes at most \(D\) failures. For \(s\ge512\) the difference between the conditional mean floor and \(3s/32+De\) is at least \(s/128\). Taking a union bound therefore gives
\[
  Q(V<3s/32)\le T e^{-s/(8192K)}.
\]
Here \(Q\) is the actual reported law. Under the full true law \(P\) in either printer the normalized YES partition is at least one. Its mass of \(V\ge3s/32\) is below \(2^{2n+3s-24s}\le2^{-18s}\), by the positive local weight bounds at \(t=2^{-256}\). Cauchy–Schwarz on the passing event gives
\[
        \sum_z P(z)^2/Q(z)\ \ge\
                  (1-2^{-18s})^2\, e^{s/(8192K)}/T.
\]
At fixed radius the exponent is linear in \(n\). Throughout \(r\le L-2\), \(K\le2\sqrt n\), giving an exponent of order at least \(\sqrt n\). The two full native log partitions themselves are separated by more than \(25s-2n-512>18s\) bits for large \(n\). These conclusions price the original microscopic counts and the actual source verifier.

At the diameter radius every site can instead collect the entire signed cover. Independent continuous identifiers give a common ordering with probability one. Each site can run the same linear-time parity propagation that enforces opposite truth on the first two literal ports, choosing the least identifier in each component for its orientation. Reporting its own bit then gives a joint perfect word on YES. Polynomial-size random identifiers with a collision check and retry give the same operation in expected polynomial time and expected \(O(\log n)\) LOCAL rounds. Gathering the graph and its named first walk also distinguishes the two promises with the cover projection supplied. This sets the radius for a verified witness on this family at order \(\log n\). The unrestricted quantum estimator on every source remains open.

The finite geometric controls reached actual incidence girths \(6,8,10,12\), checked 81,216 projected ball nodes and 16 named walk returns, and compared 320 exact independent-mark probabilities. For a signed three-qubit clause phase followed by rational one-site rotations, 32 exact local probabilities agree between lifts. Four full state-vector marginals independently check the contraction. These finite high-girth controls exercise graph and channel behavior. Separate controls use the certified-gap 130-site ordinary source and check 1,441,792 original bare and decorated rows; the sparse fixtures add 87,472 literal rows. The uniform loss margin at growing girth follows from the all-word signing proof above. [Constructor and reproducible deterministic signing](../experiments/local_seeds_on_ordinary_source_covers.py) · [Literal, circuit and geometry checker](../experiments/check_local_seeds_on_ordinary_source_covers.py)
