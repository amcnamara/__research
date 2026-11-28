# A bounded-occurrence SAT gap with full affine hull of the perfect words

For a proper signed ternary not-all-equal (NAE) formula, let \(v(F)\) be the minimum **number** of rejected rows. There is a deterministic linear-size reduction \(F\mapsto H\) with \(v(H)=v(F)\). It maps bounded occurrence to bounded occurrence. Whenever \(v(F)=0\), the perfect words of \(H\) affinely span the entire Boolean cube over \(\mathbb F_2\), including every auxiliary coordinate. In particular every nonconstant parity takes both values among perfect words, even if all perfect words of \(F\) agree on that parity in its original coordinates. A constant YES/NO gap in the fraction of rejected rows persists up to a fixed factor. The input can be the project's complete bounded-occurrence gap image. [Native source and expander construction](two-plane-projection-choice.md)

### Guard two copies by a nonlinear Boolean function

Use only the variables occurring in \(m\ge1\) rows. Make two data copies \(X,Y\). Take a connected explicitly constructible expander of maximum degree \(\Delta\) on \(q=\lceil\sqrt m\rceil^2\le4m\) vertices, with edge expansion at least \(a>0\) for sets of at most \(q/2\) vertices. The square-size family used in the project suffices. Count parallel edges and discard loops. For \(q=1\) use an edgeless singleton. Put a triple of fresh bits at each vertex and write \(h_i\) for the indicator that its three bits are nonconstant. The extra vertices carry only synchronization. Choose an integer \(J\) with \(Ja\ge1\). [Graph, moves and expansion reference](high-girth-near-parity-gap.md)

At vertex \(i\le m\), print the two relations \(h_i=0\Rightarrow F_i(X)\) and \(h_i=1\Rightarrow F_i(Y)\), where \(F_i\) is the original signed row. On each edge print \(J\) copies of \(h_i=h_j\). Each relation on six distinct raw sites is invariant under simultaneous bit complementation. Encode it with one signed NAE6 for each forbidden complementary pair of tuples, choosing the signs so that precisely those two tuples become constant. This uses two NAE6 clauses for the first guard, six for the second, and twelve for one edge comparison. A violated relation rejects exactly one NAE6.

Use the three tag sites followed by the three data sites in each guard, and one tag triple followed by the other in an edge comparison. **Order matters for the second guard.** For each of its forbidden pairs the tag is mixed. Choose the first two tag sites from positions with different bits in its forbidden tuple. This choice is the same for the tuple and its complement.

For each signed NAE6 with evaluated literals \(a_1,\ldots,a_6\), introduce three private sign variables and print
\[
 (a_1,a_2,z_1),\quad(-z_1,a_3,z_2),\quad
 (-z_2,a_4,z_3),\quad(-z_3,a_5,a_6)
\]
as signed NAE3 rows. For a fixed input the minimum loss of the chain is one on a constant tuple and zero otherwise. Splitting an NAE row into \((u,v,z)\) and \((-z,\text{remaining literals})\) forces conflicting choices of \(z\) exactly when both groups are constant with the same value. Then a choice of \(z\) loses only one row. Repeated splitting proves the claim. All printed rows are proper, with distinct scopes because every chain has fresh private variables. The number of rows is \(32m+48J|E|\le(32+96J\Delta)m\). Each site has bounded occurrence when the input does, and the incidence graph is connected.

### Majority decoding preserves the optimum

Fix all public bits and minimize independently over the private chains. The loss is \(W+J|\partial U|\), where \(W\) counts failed active work rows and \(U\) is a minority set of vertices under the marker values \(h_i\). Ties can be resolved either way. The data copy corresponding to the **majority** mode violates at most \(W+|U|\) original rows. Outside \(U\) that copy was checked, and a minority vertex carries at most one work row. Expansion gives \(J|\partial U|\ge|U|\). Reading out this copy thus returns an original assignment with at most as many failures as the raw output word. Conversely set the markers uniformly and put an optimal original word in the active copy. Private completions then attain \(v(F)\). In particular an original NO loss fraction \(g\) gives output loss fraction at least \(g/(32+96J\Delta)\).

### No private chain leaks a parity

Fix a source witness. For **each** printed six-literal chain we can choose public bits that pass the entire public instance and make its first two signed literals opposite and its last two opposite.

* For an edge comparison, set the marker at every vertex to one, with a witness in \(Y\). Any specified two raw bits of a mixed triple can be set arbitrarily while choosing its third bit to keep it mixed. The two endpoints are distinct vertices.
* For a guard on \(X\), take marker one everywhere, put a witness in \(Y\) and choose \(X\) freely. The mixed local tag can realize the first pair and the free data copy realizes the last pair.
* For a guard on \(Y\), take marker zero everywhere and put a witness in \(X\). The local tag is constant, hence its first two evaluated literals are opposite by the ordering of the forbidden pattern. The copy \(Y\) is free.

On those public bits the first and last ternary rows pass for all helpers. Each of the three helpers can flip alone between two perfect completions. For \(z_1\), set \(z_2=-a_3,\ z_3=z_2\). For \(z_2\), set \(z_1=a_3,\ z_3=-a_4\). For \(z_3\), set \(z_2=a_4,\ z_1=z_2\). In each case both interior rows pass for either value of the targeted helper. Other chains have disjoint private coordinates and can keep one fixed passing completion. An affine equation valid on all perfect words must therefore have zero coefficient on each helper.

In the remaining equation every coefficient of \(X\) vanishes because constant mode one frees all of \(X\) at a fixed \(Y\)-witness and fixed tags. Mode zero gives the same for \(Y\). With witnesses on both copies, use mode one and choose the mixed tag triple independently at each vertex. For each single tag coordinate the other two can be opposite, so flipping that coordinate preserves the mode. Thus all remaining coefficients vanish. This proves the full affine hull. Global complement symmetry also shows every prescribed pair of site values extends to a perfect word. Any absent pair pattern would exclude its complement and force the other relative parity.

### Consequences and comparison

Robust satisfiability work already gives hardness with two-site extendability for hypergraph two-colorability. Here the proof simultaneously preserves the raw optimum, bounds occurrences and makes **all** nonzero parities flexible on the printed ternary instance. This is a strengthening of the project's earlier obstruction for small clause subinstances. It makes no claim that a single law on perfect words has uniform higher-order marginals. [Abramsky, Gottlob and Kolaitis](https://ijcai.org/proceedings/2013/73) · [Previous local obstruction and hitting bound](parity-directions-for-weighted-native-loss.md)

On these YES images, even taking every globally necessary affine equation gives the original raw cube. In that cube a \(k\)-dimensional space of parity directions hits at most \(Dk\) ternary failure planes at maximum occurrence \(D\). A logarithmic-dimensional space therefore cannot simplify a constant fraction of the equal-weight rows by this operation. The theorem concerns preprocessing guaranteed to retain **all** perfect words. A slice may retain one witness and exclude others, and a nonlinear method may exploit the marker. Fixing every marker uniformly, however, gives back the original SAT instance on the active copy. The unresolved operation is to choose compatible signs there. [Weighted decoder and dimension bound](parity-directions-for-weighted-native-loss.md) · [Executable finite controls](../experiments/full_affine_hull_on_a_native_gap_image.py)
