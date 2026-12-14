# Freezing controls then flags on an interleaved paired decoder

Use the [fair ordered law](fair-control-mass-on-a-cubic-ordered-image.md). Each flag is its affine permission on later flags multiplied by a fresh fair bit. There are $`n=2b`$ independent binary decoder columns and exactly two copies of each, in **any** order. A decoder constant is allowed. The guards can mix both copies of all later columns. Success requires the cubic graph label and the supplied final tests. Write $p$ for its probability before conditioning and $a$ for the largest single successful atom, on the same denominator.

For any fixed $`\gamma\gt0`$ the following implication holds uniformly over the guards, order and final tests.

```math
 a\le 2^{-\gamma b}p
 \quad\Longrightarrow\quad
 p\le 2^{-\Omega_\gamma(b/\log^3 b)}.
```

The estimate charges the full price of conditioning on a rare test. A dispersed conditional output is compatible with very small joint success. Concentration is essential. The all-zero decoder output can occur on every tape by choosing zero permissions and constant zero offset.

## The two freezes

Call each column's first occurrence in the written order early and its other occurrence late. Each set has size $n$. Flags are **generated** starting with the last position. As in the earlier bound, use

```math
 B(n,t)=\sum_{j=0}^{t-1}\binom nj,\qquad
 L(n,r)=B(n,r)+2\sum_{j=1}^{2r}\binom nj.
```

For any positive integers $`r,t,s`$ we have

```math
 p\le n2^{-r}+L(n,r)2^{-t}
       +B(n,t)\bigl(n2^{-s}+L(n,s)a\bigr). \qquad (1)
```

**Freeze the late controls.** After this substitution each late flag is an affine function of subsequent early flags. Thus the early physical flags have an effective affine decoder. That decoder is injective. The label determines every twin XOR because the distinct columns are independent. In descending order determine a late flag from the fixed control and later flags, and determine an early flag from its pair XOR and the already determined late flag. This works for any assignment to the physical early flags. It uses no hypothesis about the rank of the opposite slice.

By [the short prefix list](fair-control-mass-on-a-cubic-ordered-image.md#a-list-outside-a-small-loss), on each frozen tape at most $`n2^{-r}`$ success probability lies outside a list of $`L(n,r)`$ labels. The list may depend on the frozen tape. Each listed label fixes its early flags. If at least $t$ early permissions are true, that flag vector costs probability at most $`2^{-t}`$ on the remaining independent controls. Charge these two losses and average over the frozen tapes. Every remaining success has an early **physical** vector of weight below $t$.

**Fix an early physical vector.** Range over its at most $`B(n,t)`$ possible values. Substitute one such vector into the late guards. On an unconditioned uniform late tape the new process is again an ordered affine system. Its effective decoder on the late flags is injective, with the original distinct columns and a constant shift. It has a list of at most $`L(n,s)`$ labels outside a loss of $`n2^{-s}`$.

Whenever an original run has the specified early vector, the late process replays its late flags by descending substitution on the same late tape. So every remaining successful run outside this new list uses one of the exceptional late tapes, costing at most $`n2^{-s}`$ of the original measure for this vector. We charge **all** early tapes over each exceptional late tape. There is no independence assumption after pinning a physical bit. For instance, if the first flag requires its free twin, setting the first flag to one forces the late control to one.

On the list, each label costs at most $a$ of original probability. Sum over the possible vectors. This proves (1), without multiplying any earlier losses by the number of frozen late tapes.

## Scale and scope

Take $`U=1+\lceil\log_2(n+1)\rceil`$ and

```math
 r=\left\lfloor\frac{\gamma b}{100U^3}\right\rfloor,\qquad
 t=4rU,\qquad s=8rU^2.
```

For sufficiently large $b$ these are positive. Counting padded lists of indices gives $`B(n,t)\le 2^{tU}`$ and $`L(n,r)\le2^{3rU}`$. The four terms of (1) are bounded respectively by

```math
 n2^{-r},\qquad 2^{-rU},\qquad n2^{-4rU^2},\qquad
 2^{4rU^2+24rU^3-\gamma b}p.
```

The last coefficient is below one half. Moving it to the left gives the claim. The lists in this argument are counting devices. No polynomial-time enumeration of all exceptional labels is assumed.

The same two steps work whenever some first group gives an injective effective map after freezing the other controls, and the raw columns of the residual group are independent. One sufficient choice of first group scans from the beginning, retaining each column outside the span of its predecessors. After freezing the skipped controls, the effective column of a retained position differs from its original column by a combination of earlier skipped columns. Those lie in the span of earlier retained columns. This proves triangular independence of the first stage. A general matrix can leave dependent columns after this scan.

## Why the opposite slice may fail

Take adjacent twins, with the first requiring the second and the second free. Each output coordinate in the column basis is one with probability one quarter, independently. Given fixed late controls the first map is injective. Given fixed early controls the second has a zero column wherever the early control was one. Its ranks run from zero to $n$ with binomial multiplicities. In any split separating all twins, at least one side contains at least half the late copies. Freezing the opposite controls can kill all those columns. Complementing controls only permutes which tapes do this. Thus a simultaneous uniform rank guarantee on the two slices is unavailable here.

[The literal tape check](../experiments/paired_decoder_columns_with_interleaved_permissions.py) at `9fde0c0f9` used the standard basis and zero offset. A word of weight $w$ has exactly $`3^{n-w}`$ tapes among $`4^n`$, valid or spurious. At $`b=2,3,4`$ the success counts are 102, 912 and 9,324, with largest counts 81, 729 and 6,561. At the smallest width all 16 separating splits were checked. The proof also covers nonstandard bases.

Using mixed bases and varying final tests, the same archive checked all 105 pairings of eight positions and 16 larger instances. The first list excluded 116 successful tapes, 4,421 more used too many enabled early flags, the second list excluded 164 and 5,951 remained. For every counted tape the test recomputed the output and checked the relevant conditional bound or replay. Both earlier fair-control suites also passed.

[Lean](../lean/FrozenControlsAndPairedOutputs.lean) at `39a2360c4` proves `backwards`, `fixedSecondControls` and `replay` for ordered Boolean permissions. The first-copy reconstruction takes equality of the twin XORs as input. Linearity after substitution, column independence and all probability arguments are separate. The clean build used Lean 4.19.0 with `lean --trust=0 -DwarningAsError=true FrozenControlsAndPairedOutputs.lean`. All three `#print axioms` reports were empty.
