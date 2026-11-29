# The full five-row partition and its quartic parity bound

For either original printer, summing the weight of every named completion at fixed source word and fixed anchor gives exactly the product of the clause partition tables. Lean 4.19.0 checks this identity on the positive-integer printed rows, including repeated literals, sharing between clauses, and the empty source. It also checks the absolute cold parity odds. An exact polynomial calculation gives a sharp bound at every intermediate temperature. [Formal partition](../lean/FiveRowPartition.lean) · [Earlier minimum-loss theorem](lean-pointwise-loss-for-both-five-row-printers.md)

## Counting the named assignments

Give a failed printed row natural-number weight \(a\) and a satisfied row weight \(b\). The product on a print of length \(m\) and loss \(V\) is \(a^V b^{m-V}\). Taking \(b>0\) and dividing by \(b^m\) specializes this to any nonnegative rational fugacity \(t=a/b\).

In one block, sum over the three path bits, the closing pad, and every right, helper and optional triangle bit at the three occurrences. There are 1,024 choices for the bare block and 8,192 for the decorated block. Given the two path endpoints of an occurrence, the local sum depends on their difference and the truth value of the source literal. The definition of `edgeTable` records the four integer polynomials. The closing pad supplies a factor of two. With \(b=1\) in polynomial notation the reduced clause table is
\[
 H_j(t)=\sum_{u\in\{0,1\}^3}t^{[|u|\ {m even}]}\prod_{i=1}^3 T_{\ell_i}(u_i),
 \qquad \sum_i \ell_i=j .
\]
The bare factors are \(T_0=(3+t,\,t(2+t+t^2))\), \(T_1=(4,\,2(1+t))\). Decoration multiplies entries at differences zero and one by \(1+t\) and \(2\), respectively. The change to differences is bijective at either anchor. Permuting the three literal slots preserves the sum. [One-block proof](../lean/FiveRowThermal.lean)

For any source word \(x\), write \(j_i(x)\) for its number of true literals on row \(i\). The finite sum over all completions with that source word and either specified anchor equals \(\prod_i 2H_{j_i(x)}(t)\). Summing both anchors and the named source bits gives \(2^{s+1}\sum_x\prod_i H_{j_i(x)}(t)\) for \(s\) source clauses. The formal statement `FiveRow.Thermal.numberedPartition` uses the homogeneous integer weights and the production printer's integer address map. The separate statement `completionMultiplicity` proves that each assignment to all the private bits occurs exactly once. At the registered \(t=2^{-256}\), the kernel also proves \(2^{-253}<H_0H_2^3/(H_1^3H_3)<2^{-252}\) for both printers. [Numbered proof and multiplicities](../lean/FiveRowPartition.lean) · [Finite product identity](../lean/IndependentBlockSum.lean)

## Sharp bounds over the full temperature interval

Set \(O=H_1^3H_3\), \(E=H_0H_2^3\) and \(r=E/O\). These are the two weights and the odds ratio for a four-sign parity orbit. For \(0<t<1\) both printers obey
\[
 \frac{(1-t)^4}{16}<1-r(t)<(1-t)^4.
\]
Both constants are optimal. More precisely, \((1-r)/(1-t)^4\) strictly decreases from 1 to \(1/16\), and at every interior temperature its value is strictly greater in the decorated printer. Consequently adding the triangle rows strictly lowers the unfavored-to-favored odds at every such temperature. [Exact coefficient certificate](../experiments/check_quartic_parity_at_both_native_printers.py)

The fourth power also has a direct algebraic explanation. Use \(c=(1-t)/(1+t)\), \(p=(T_0(0)-T_0(1))/(T_0(0)+T_0(1))\), and define \(q\) from \(T_1\) in the same way. In the two-state transfer, \(H_j\) is a common constant times \((T_0(0)+T_0(1))^{3-j}(T_1(0)+T_1(1))^j(1-cp^{3-j}q^j)\). In \(O-E\) the common factors cancel out of the comparison, leaving the identity
\[
 (1-cp^2q)^3(1-cq^3)-(1-cp^3)(1-cpq^2)^3
 = c(p-q)^3(1-c^2p^3q^3).
\]
One power comes from the closing parity and three from the difference of the two occurrence tables. At \(t=1\) each vanishes to first order. [Native polarizations and temperature expansion](temperature-prices-on-the-native-matching-compiler.md)

For the sharp global bounds put \(Q=(O-E)/(1-t)^4\). Form the four \(H_j\) by counting each loss among the original private assignments at anchor zero and removing the free pad. All the following polynomial divisions are exact over the integers. In increasing powers of \(t\), every coefficient of \(Q\) and of \(QO'-Q'O\) is positive.

| Printer | Degree of \(Q\) | Smallest coefficient of \(Q\) | Degree of \(QO'-Q'O\) | Smallest coefficient of \(QO'-Q'O\) |
| --- | ---: | ---: | ---: | ---: |
| Bare | 20 | 4,096 | 43 | 198,180,864 |
| Decorated | 24 | 1,048,576 | 51 | 4,398,046,511,104 |

The derivative of \(Q/O\) is therefore strictly negative. The complete endpoint identities are \(Q(0)=O(0)>0\) and \(16Q(1)=O(1)>0\). Finally, \((Q_{\rm dec}O_{\rm bare}-Q_{\rm bare}O_{\rm dec})/[t(1-t)^2]\) has 46 strictly positive coefficients, the smallest 8,388,608,000. This proves the comparison between printers. The identities and signs are checked by integer arithmetic starting from the literal rows. The monotonicity statement uses this algebraic certificate and elementary differentiation. The Lean theorems cover the literal partition, enumeration and cold odds.

## Replay

Use the repository's pinned Lean 4.19.0 with the following shell commands from its root. The temporary directory receives the compiled modules.

```sh
pnp_check=$(mktemp -d)
cp lean/*.lean lean/lean-toolchain "$pnp_check/"
(
  cd "$pnp_check" || exit 1
  export LEAN_PATH=.
  for module in FiveRowLoss IndependentBlockSum FiveRowThermal FiveRowPartition
  do
    lean -t 0 -o "$module.olean" "$module.lean" || exit 1
  done
)
python3 -B experiments/check_quartic_parity_at_both_native_printers.py
```

The finite-temperature partition theorem uses `propext` and `Quot.sound`. The multiplicity check also uses classical choice to compare functions, and the fixed cold odds theorem has an empty axiom list. The polynomial replay uses SymPy's integer polynomial arithmetic. Efficient generation of the source word on unrestricted SAT instances remains open.
