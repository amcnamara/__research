# Degree required to refute additive three-color coordinates

Writing one color in a single ternary coordinate per vertex preserves the known linear polynomial-calculus degree lower bound for a family of bounded-degree graphs. The transfer works in characteristic three. For each graph separately, Lean translates any degree-`d` coordinate refutation into an indicator refutation of degree at most `max 3 d`. [Checked degree transfer](../PhysicalPnp/TernaryGridPCTransfer.lean)

## Published hard graphs

Lauria and Nordström’s Theorem 3.6 gives efficiently constructible non-`k`-colorable graphs with `O(k⁴ n)` vertices and maximum degree `O(k²)`. Their indicator equations require degree `Ω(n)` over every field. Taking `k=3` therefore supplies the lower-bound premise over `𝔽₃`. Their Proposition 2.2 treats a different encoding using primitive roots of unity and requires that the characteristic does not divide `k`. The paper also gives short cutting-planes proofs for its graphs. [Lauria and Nordström, CCC 2017, equations (2a)–(2c), Theorem 3.6 and Proposition 4.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.2/LIPIcs.CCC.2017.2.pdf)

## Checked derivation

For each vertex `v` the additive system uses `xᵥ³−xᵥ=0`. Each edge `uv` supplies `(xᵤ−xᵥ)²−1=0`, which holds exactly when its two endpoints have different colors in `𝔽₃`. Map `xᵥ` to `yᵥ₁−yᵥ₂`. The indicator variables obey their Boolean equations, one color per vertex and unequal colors at adjacent vertices. [Definitions and local derivations](../PhysicalPnp/TernaryGridPCAxioms.lean)

In characteristic three, cubing distributes over subtraction. Each `y³−y` follows by multiplying `y²−y` by `y` and adding the original equation. For the edge, let `a,b` denote the two nonzero-color indicators at one endpoint and `c,d` the corresponding indicators at the other. The zero-color edge equation and the two vertex sums derive `K=(1−a−b)(1−c−d)=0` in degree two. With `E=((a−b)−(c−d))²−1`, direct expansion in `𝔽₃` gives

```text
E + K = (a²−a) + (b²−b) + (c²−c) + (d²−d)
        − 2(ab+cd) − (ac+bd).
```

Every term on the right is a Boolean, same-vertex or same-color edge axiom. The substitution has degree one. A multiplication by a coordinate expands to a subtraction of two ordinary variable-multiplication lines. Multiplication of a nonzero formal polynomial by a variable raises its total degree by exactly one, which bounds those intermediate lines by the original cap. The formalization counts total degree in the ordinary polynomial ring and uses the displayed field equations as proof inputs. [Polynomial calculus and substitution degree](../PhysicalPnp/TernaryGridPC.lean) · [Refutation theorem](../PhysicalPnp/TernaryGridPCTransfer.lean)

## Identifying the actual files

For any numbered graph on `v` vertices with `e` listed edges, the executable `Files.word` emits four clauses per vertex and three per edge. There are `13v+9e` clause and literal records. The parser returns the specified numeric names, and satisfiability agrees with both grid solvability and nonvanishing of the repository’s graph factor product at some grid point. This constructs a file directly for each graph supplied by the published theorem. [Raw graph files and size bound](../PhysicalPnp/TernaryGridPCFiles.lean)

For a polynomial-calculus reader acting on those raw clauses, the false indicator for the three-positive-literal clause is `(1−a)(1−b)(1−c)`. Its degree-three derivation uses the vertex sum, the three exclusions, and one variable multiplication for `abc`. The remaining clause polynomials are exactly pair exclusions. Therefore a refutation on the parsed names also yields an indicator refutation of degree at most `max 3 d`. The published hard-family theorem supplies the asymptotic premise externally. The Lean proofs establish the uniform transfer on each input graph. Whether the same hard graphs occur as outputs of an independently chosen SAT-to-graph compiler requires a separate argument about that compiler. [Raw clause derivations](../PhysicalPnp/TernaryGridPCClauses.lean)

Feeding these direct graph files to the ordinary single-head ring compiler preserves the degree lower bound on its physical stations and on its final serialized CNF. [Physical ring transfer](single-rail-pc.md)
