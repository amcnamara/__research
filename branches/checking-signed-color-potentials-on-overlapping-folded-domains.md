# Signed color potentials on overlapping folded SAT domains

The decoded single-color tokens of a complete right scope impose precisely one odd-parity condition on each contributing seven-product domain. Every solution determines each named canonical mask bit up to one common complement. A color alone passes exactly when its label belongs to every domain. These are the steps that the clause inverse uses to select a common raw assignment. The signed multiplicity inverse also uses the union of the domains visible at one mask. [Original clause inverse](reading-the-original-sat-clauses-at-full-folded-repetition.md) · [Occurrence-count inverse](reading-signed-clause-multiplicities-from-the-complete-folded-sat-printer.md)

### The checked graph

The Lean file uses a duplicate-free list of global color names. Each contributing domain \(D\) specifies a distinguished top entry and the mask of its other entries. Canonical masks have support contained in those other entries. For each canonical \(a\) and \(z\in D\), the ordinary move toggles \(z\). Toggling the top instead complements all lower entries of \(D\). Subsets shared by several domains are literally the same vertex. The received literal sign on a move is one for an ordinary toggle and zero for a top fold, changed by the two arbitrary vertex gauges. The coefficient \(c_z\) belongs to the shared color name. A vertex potential \(p\) must satisfy \(p(a)+p(b)=1+h+c_z\) on each received token of sign \(h\), in binary arithmetic.

After removing the gauge, ordinary moves from the empty mask to \(a\) give the root potential plus \(\sum_{z\in a}c_z\). The proof explicitly constructs that path by induction on the distinct selected entries. The top fold at the empty mask therefore forces the sum over the whole domain to be one. Conversely the global binary dot product on masks, with the received gauge restored, satisfies every ordinary move and every fold whenever all the domain sums are one. Shared masks have the same computed value in every domain. This proves both implications and the one-complement uniqueness. Examining either endpoint of a token gives the incident-color inclusion in one direction. The actual move at \(a\) supplies a token for each color in each domain where \(a\) is canonical.

The declarations \(\mathtt{compatible\_iff\_odd}\), \(\mathtt{word\_on\_canonical}\), \(\mathtt{unique\_up\_to\_complement}\), \(\mathtt{singleton\_compatible}\) and \(\mathtt{incident\_iff}\) are in the namespace \(\mathtt{FoldedMaskCycle}\). All compile with Lean 4.19.0 at trust level zero. The reported axioms are \(\mathtt{propext}\) and \(\mathtt{Quot.sound}\) for the first four, and \(\mathtt{propext}\) for the last. The premise supplied by the original reconstruction is that its selected signed tokens are exactly these moves on the correctly identified masks and colors. The Lean argument applies to arbitrary finite overlapping domains with a distinguished top. The seven-product domains of the printer are an instance. [Lean declarations](../lean/FoldedMaskCyclePotentials.lean)

Run the pinned check from the repository's \(\mathtt{lean/}\) directory.

```sh
lean --trust=0 -DwarningAsError=true FoldedMaskCyclePotentials.lean
```
