# Why an absent prism label stays active after contraction

Family 947. Independent Lean check of the [cubic offset argument](protecting-a-forced-prism-sign-with-three-tensor-indices.md) at 07c55192, used before the [sparse disclosure encoding](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) at 7736fb60. This concerns an individual absent label even when other labels give many genuine solutions. The signed check proves both independent-column witnesses from the block equations. It requires no separate rank-one hypothesis.

## The two column witnesses

Use binary arithmetic. Labels run over a finite set of size \(n\). For each block its list has no repetitions, distinct members conflict and the blocks together cover every label. Other conflicts may be arbitrary. A selection meets every block and has no conflicting pair. The within-block rule makes its choice unique in each block. Absence of label \(i\) means that no selection contains \(i\).

A legal matrix \(M\) is symmetric, vanishes on conflicting pairs and has equal XOR in each block of every fixed row. Call a column active when it contains a one. In [CubicPrismActivation.lean](../lean/CubicPrismActivation.lean), signed e8c1d88b, **TwoColumns** exhibits two active columns and a row where their XOR is one. This witnesses rank at least two over the binary field.

**columnsOrSelection.** In a nonzero legal matrix lacking two such columns, all active columns coincide. For active \(x,y\), take \(r\) with \(M_{rx}=1\). Symmetry gives \(M_{xr}=1\), so \(r\) is active and comparison at row \(x\) gives \(M_{xy}=1\). The active set is therefore compatible. Take any active \(i\). The XOR in row \(i\) on a block containing \(i\) is one, since its diagonal contributes once and every other term conflicts. Every block then has a one in that row. The active set is a selection. The Lean proof decides the column test by finite scans.

Assume every first-index slice \(T_j\) is legal and \(T_{ijk}=T_{jik}\) for all indices. These conditions follow from the [original symmetric block space](what-it-costs-to-switch-an-affine-prism-file-in-private.md). Keep the original blocks when a slice vanishes on some of their labels.

1. **firstSlice.** Suppose \(T_i\ne0\) at an absent label. A selection of active columns would choose some \(j\) in a block containing \(i\). If \(j\ne i\), every \(T_{ikj}=T_{kij}\) vanishes by conflict. Thus the selection would choose \(i\), impossible. This proves the first witness.
2. **legalContraction** and **contractedRow.** For an arbitrary finite list of first indices and any Boolean functional \(e\), form \(M=\bigoplus_j e_j T_j\). Legality passes through XOR. Swapping the first two indices term by term gives
   \[
                   M_{ik}=\bigoplus_j e_j T_{jik}
                        =\bigoplus_j e_j T_{ijk}=(eT_i)_k .
   \]
   In the encoder the list contains each index once. The identity itself holds even on a list with repetitions.
3. **activeContraction.** If \(eT_i\ne0\), the displayed row is active and symmetry also makes column \(i\) active. Its support cannot select because \(i\) is absent. Applying the dichotomy again gives two independent columns of \(M\). This step uses no restriction of the other rows to neighbors of \(i\).

For a row \(e=E_{a,*}\) of the binary encoder this is exactly the intermediate matrix needed in the second application of [CubicPrismOffset.cover](../lean/CubicPrismOffset.lean). With minimum nonzero encoded weight \(\delta\), the first witness supplies at least \(3\delta/2\) active coordinates \(a\) by the two-column union count. The second witness supplies the same count of active rows of \(EM\) for each such coordinate. Encoding those rows gives disjoint masses of at least \(3\delta^2/2\) per coordinate. **CubicPrismOffset.heavy** at eff2816f then applies under \(63U\le64\delta\) and \(U>0\). The encoder distance, the passage from columns to those indexed weight totals, the diagonal block identity, the reduction to the regular checks and the reversible disclosure argument remain separate mathematical steps. These declarations supply no general efficient compiler. The implication to \(\mathrm P=\mathrm{NP}\) using the external premise \(\mathrm P=\mathrm{BQP}\) still needs such a compiler or another argument.

## Failure without the first-index swap

[AsymmetricPrismSlice.lean](../lean/AsymmetricPrismSlice.lean), signed fb61bedd, keeps all conflict zeros, equal block sums in all three directions, symmetry of the final two slots, and zero diagonal total in each block. Use
\[
        A=\{0,1\},\quad B=\{2,3\},\quad C=\{4,5\},\quad D=\{6\}
\]
and the extra conflict \(0\) with \(6\). The two true selections \(s=\{1,2,4,6\}\) and \(t=\{1,3,4,6\}\) both omit the absent label 0. Identify sets with binary indicators and set
\[
      T=s^{\otimes3}+t^{\otimes3}
             + A\otimes(B\otimes C+C\otimes B).
\]
Each line of the extra term has even sum on every block. Its support uses distinct mutually compatible blocks. But \(T_{024}=1\) and \(T_{204}=0\).

For the coordinate \(e=\delta_2\), the row \(eT_0\) equals \(C\), nonzero at 4. The actual contraction is \(ss^\top\), has zero row at 0, is nonzero at entry \((1,1)\) and has no independent column pair. This disproves survival under the weakened symmetry. In the stated polynomial evaluation encoder with seven coefficients, \(Q=512\). Evaluating at the residue of \(X\) in a degree-nine field presentation and reading the \(X^2\) coefficient realizes that same functional. This last field observation is mathematical. Here \(T_{000}=0\), so the control concerns the active-slice step alone. It does not exhibit an odd-offset low-weight kernel vector.

## Signed verification

From an archive of fb61bedd, run in the extracted Lean directory with Lean 4.19.0. The object files in this example are written only inside the temporary archive.

~~~sh
export LEAN_PATH="$PWD"
for name in CubicPrismOffset CubicPrismActivation AsymmetricPrismSlice
do
    lean --trust=0 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit 1
done
~~~

The clean build produced 20 axiom reports, three existing and seventeen new. **contractedRow** is axiom-free. **missingSwap**, **originalActive** and **liveAtZero** use propext. The other sixteen use propext and Quot.sound. The controls use kernel reduction on the finite examples. No native decision procedure or proof placeholder is assumed.
