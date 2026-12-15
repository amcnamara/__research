# Pricing a return to the blank after a hidden permutation hit

The [plain permutation problem](searching-one-permutation-with-no-spare-labels-or-marked-image.md) has $d$ candidate labels, an independent hidden mark $j$ and one fixed hidden permutation. No receiving image, inverse call or extra permutation labels are given. A return after $k$ probes can lower the comparison overlap by order $`\sqrt{k}/d`$ in **one** forward slot, even when the projected marked input mass there is at most $1/d$. The effect persists when the earlier deficit tends to zero. This rules out the independent charge below. Total deficit on the example is only $`O(k/d)`$, leaving the [square-root to three-quarter-power interval](searching-one-permutation-with-no-spare-labels-or-marked-image.md#controls) unchanged.

## Which charge fails

Grant the [comparison with two swaps](counting-forward-calls-with-cyclic-column-phases.md#a-comparison-using-two-swaps-from-a-common-permutation) with a known image. In that problem both computations have a mark at output zero. The resulting common-output term averages to a squared norm. [Holman, Ramachandran and Yirka, Theorem 2](https://arxiv.org/pdf/2504.03620v1#page=3) also have a designated output in permutation inversion. [Elbassioni, Gajjala and Ray, Lemma 5.7](https://arxiv.org/pdf/2609.03628v3#page=18) control overlapping outputs with recording projections for their sparse construction. Here every position is a candidate and the same permutation can be called again on a saved address.

Use the blank computation with no mark as the reference. For a uniform center permutation $`\rho`$ and two independent uniform inputs $a,b$, compare

```math
 \pi=\rho\circ(j\,a),\qquad \pi'=\rho\circ(j\,b).
```

A swap with itself is the identity. Use $`\pi`$ in the marked run $v$, and $`\pi'`$ in the blank run $e$. The mark is independent of each permutation. For either computation define the average at fixed center and mark by

```math
 (T_j v)(\rho)=d^{-1}\sum_a v(\rho\circ(j\,a)).
```

Average over $j$ and the center for the real overlap and the marked input charge

```math
 C=\Re\,\mathbb E\langle T_j e,T_j v\rangle,\qquad
 M=\mathbb E\|P_j T_j v\|^2 ,
```

where $`P_j`$ selects an active call on input $j$ just before this slot. This is the mass **after** averaging the marked vector. It controls the entering term by $`\sqrt{M/d}`$ because the blank address mass there averages to at most $1/d$ by independence and convexity. The term on output from that address needs a separate check. There is no absolute constant $c$ for which every slot satisfies

```math
 C_{\rm before}-C_{\rm after}\le c/d+c\sqrt{M/d}.
```

## A legal return

Use the [signed operations](searching-one-permutation-with-no-spare-labels-or-marked-image.md#signed-operations). One call on a copied uniform address with the report phase and actual verifier leaves the address, its image and a coherent flag for the mark. Remove the known word conditional on the flag. Use $k$ such calls. Put $p=1/d$, $q=1-p$ and write the following unnormalized states of one slot.

```math
 F=\sqrt{p}\sum_{i\ne j}|i,\pi(i)\rangle,\qquad
 J=|j,\pi(j)\rangle,\qquad
 H=\sqrt{p}\sum_i|i,\pi'(i)\rangle .
```

Flag multiple hits as failure, retaining the entire branch orthogonally. On a unique hit move its slot to the front, keeping the others in order. Erase the old position in its uniform basis. This is exact because for each position the sorted tensor is identical. Take powers of two for $k$ to use Hadamards. With one bit marking a unique hit, the surviving marked and blank states are

```math
 |0\rangle F^{\otimes k}+\sqrt{kp}\,|1\rangle J F^{\otimes(k-1)},
 \qquad |0\rangle H^{\otimes k}.
```

The marked failure mass is $`1-q^k-kp q^{k-1}`$. Nothing is renormalized. Apply a Hadamard to the bit. On outcome register zero make a controlled call on the **first address** in the pair, retaining its image. Use the known negative eigenvector of $`B^\dagger A`$ and strip the common output word. The result is a minus sign on the mark and a plain permutation on all addresses. Bypass on register one. The outcome register remains coherent and failed branches bypass separately.

On the marked active branch the first address $j$ can come only from $J$. As $a$ varies, its saved image $`\rho(a)`$ is orthogonal for distinct choices. Thus

```math
 M=\frac{kp q^{k-1}}{2d}.
```

The **unaveraged** active marked mass is $dM$. In particular the small charge cannot be attributed to rare postselection.

## Exact losses for the same permutation at every call

Keep each pair of swaps fixed. Let $`g=\langle H,F\rangle`$ and let $h$ be the indicator of $a=b$. Each earlier slot contributes a factor $g$, including all flag registers. The only overlap comes from agreeing nonmarked addresses. The possibilities are

| Swaps | Ordered pairs | $g$ |
| --- | ---: | ---: |
| Equal | $d$ | $`1-p`$ |
| Exactly one identity | $`2(d-1)`$ | $`1-2p`$ |
| Both nonidentity and distinct | $`(d-1)(d-2)`$ | $`1-3p`$ |

Thus the summed earlier loss is $`\mathbb E(1-g^k)\le 3kp`$. Taking fresh permutations at each call would incorrectly replace the mean of a power by a power of the mean.

The final active blank slot maps to the uniform diagonal $`\sqrt p\sum_y|y,y\rangle`$. The first marked slot on the no-hit term maps to the same diagonal missing one label. On the hit term it maps to the **negative** repeated image. Its overlap with the blank is $`-\sqrt p`$ regardless of the swaps. On the bypass the blank sees the hit only when $a=b$, with the minus sign now from the Hadamard. Therefore the two post-call overlaps at fixed swaps are

```math
 \frac{g^{k-1}}{2}(q-\sqrt{k}\,p),\qquad
 \frac{g^{k-1}}{2}(g-h\sqrt{k}\,p).
```

Before the call the hit contributions cancel between the two branches. Subtracting the new sum from $`g^k`$ gives the loss

```math
 \Delta=\frac{g^{k-1}}{2}
       \big(\sqrt{k}\,p(1+h)-(q-g)\big).
```

For $`16\le k\le d/4`$, Bernoulli's inequality gives $`g^{k-1}\ge1/4`$ and $`0\le q-g\le2p`$. Consequently

```math
 \frac{\sqrt{k}}{16d}\le \Delta\le\frac{\sqrt{k}}d,
 \qquad
 1-C_{\rm after}\le\frac{3k+\sqrt{k}}{d}.
```

Taking $`k=\sqrt d`$ on powers of four contradicts the proposed per-slot bound while the **total** deficit tends to zero. At $k=d/4$ the last slot alone has loss of order $`1/\sqrt d`$. Neither test shows that this loss can be repeated at no extra price. The construction spends the first input address to obtain the repeated image. It does not coherently clear an image while retaining its address, as the [one-erasure upper bound](searching-one-permutation-with-no-spare-labels-or-marked-image.md#clearing-an-unknown-image) requires.

## Verification

One possible submission measures the bypass register, counting the active branch and the earlier failures as rejections. On the surviving bypass use the first address with the signed report phase on a fresh uniform word. The two aliases at a wrong address cancel and the true address verifies with certainty. Both signs give actual success $`kp q^{k-1}/2`$ for $k+1$ training calls and one terminal call. Reading an explicit equality test for $j$ instead gives certainty without training. The signed clauses have a direct classical reader as well.

[The simulation](../experiments/pricing_a_return_to_the_blank_after_a_hidden_permutation_hit.py) checks 10,240 ordered pairs through the signed word operations. It keeps the failed mass and compares full tensors for every center, mark and swap pair at four labels through three earlier slots, and one center at eight labels with two earlier slots. [Lean](../lean/SwapsWithAStoredImage.lean) proves the scalar identities, history estimate and visible loss. The 38 evaluations of the three pair classes include $d=65536$ and $k=256$, with earlier deficit $0.0116504$ and scaled loss $`d\,\mathbb E\Delta=6.9189`$ against scaled charge $dM=0.001946$. These large cases use the formulas only.
