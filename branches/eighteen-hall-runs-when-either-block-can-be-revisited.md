# Eighteen Hall runs when either block can be revisited

**The optimum is 18.** On two ordered four-by-four permission blocks, a fixed selector must use at least 18 constant runs on some descending chain of positive graphs. Prioritizing one block and then the other attains 18. This gives 17 changes of the selected nine vertices. Both 17 and 18 runs require five shared NOTs, so the improvement is in the chain statistic.

## Reduction to one common face

The two diagonal permission matrices are independent. The lower-left block is full and the upper-right block empty. Both shores are cliques of size eight. At each input admitting a nine-clique the selector may choose any such clique as a function of both matrices. Negative outputs are unrestricted. In the block containing at least five of the selected vertices keep five in public order, recording a tag A or B. Each tagged word has a canonical extension by four vertices in the other block. Extraction can only decrease the run count. The [independent raw proof](forcing-the-same-nine-name-hall-reply-on-an-overfull-rectangle.md) handles reports with more than five local vertices.

Suppose a selector uses at most 17 runs. By [the two compulsory reports](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md) it induces a selector with at most 15 runs on a residual product $`I_W\times I_V`$. Here $`I_W`$ means at least one permission of the rectangle $W$ is absent, and similarly for $V$. Each rectangle has dimensions summing to five, so it contains **three collinear cells**. Independently on each block, transpose and permute the rows and columns so these cells are the first three in column zero. Keep only graphs missing at least one of those three cells on each side. This single restriction lies in every one of the three products after the corresponding relabeling. No equivariance of the selector is used. The full descending continuation of every retained input still lies in its residual product.

Use the local game price $v$ from the compulsory-report proof, zero if the menu is empty and otherwise the minimum over legal five-sets of one plus the maximum successor price on deleting a required edge. The [rectangle reduction](rectangle-closure-in-the-three-residual-hall-products.md) suggests retaining only masks of price at least six whose missing cells form a rectangle. For the lower bound it is enough to restrict to them. No extension by closure is assumed.

The [finite checker](../experiments/check_eighteen_hall_runs_on_two_ordered_blocks.py) uses row-major bits $4i+j$ from the least significant end. It enumerates all 56 vertex labels and all local prices. In the common face the 49 masks on each axis consist of three single punctures of price seven, fifteen aligned doubles, thirteen collinear triples and eighteen missing squares, the latter three classes of price six. We omit the 324 pairs of squares and use 2,077 input pairs.

## Necessary continuation tests

Let $L(x,y)$ count the maximum runs starting at this pair, including the first report, along a descending chain of positive inputs in the entire residual product. By the inherited game and aligned-hole bounds,

```math
v(x)+v(y)+[\text{at least one aligned double or collinear triple}]
\ \le\ L(x,y)\ \le\ 15.
```

The bracket adds at most one. All retained levels are 13, 14 or 15. At a smaller comparable input the level cannot be larger, and if it is equal the reports must agree. One can give the nine maximal single-single pairs level 15 without affecting these conditions.

For each fixed missing square $s$ the three punctures $`P_e`$ in the opposite coordinate must obey

```math
\max_{e\in\{0,4,8\}} L(s,P_e)\ \ge\ 14,
\qquad
\max_{e\in\{0,4,8\}} L(P_e,s)\ \ge\ 14 .
```

This is the [connected cheap puncture exclusion](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#three-connected-cheap-punctures-cannot-coexist). To recall its key continuation step, suppose all three have level at most $7+K$ for a fixed companion of price $K$. Every aligned double below each puncture has the same level by the extra unit. This forces a common report across the three. A local five-set would have to avoid all four incident vertices, which is impossible. Delete a required edge of the common companion report so its price falls by at most one. All three levels fall, forcing the same hypothesis at price $K-1$. At price zero the companion report is unavailable. This argument goes below the price-six restriction and remains within the residual product. With $K=6$ the 18 choices of square and two orders give exactly 36 exclusions.

## Finite refutation and control

The checker introduces threshold variables for $`L\le13`$ and $`L\le14`$ when the floors leave them undecided. It uses eight membership bits and a tag for the selected block. Every four membership bits include a one, so the selected set has at least five vertices. A missing permission forbids both its endpoints when its block is selected. Allowing more than five names away from the normalized point is a relaxation.

For a retained pair $u$ and a smaller pair $z$ obtained by one or two deletions on one axis, impose $`[L(u)\le k]\Rightarrow [L(z)\le k]`$ for $k=13,14,15$. If $`L(u)\le k`$ and $`L(z)>k-1`$ the nine report bits must coincide. The generated clauses use only these restrictions, the local floors, the 36 exclusions and the following symmetry reduction.

At the pair missing cell zero on both axes, the two coordinates can be exchanged to put the selected five-set in A. Permute rows one and two and independently columns one through three on A. These maps preserve the point, the face and the constraints. They reduce 36 choices to 13 representatives. The residual rectangles outside the common restriction need not be preserved. An exact five-set at this one point is available from the extracted selector.

Run `python3 -Bu experiments/check_eighteen_hall_runs_on_two_ordered_blocks.py` with CaDiCaL 2.1.2 from Lean 4.19.0 or set `CADICAL` to the executable. The solver regenerates a text LRAT proof in a temporary directory. The [independent checker](../experiments/check_three_inversions_for_optional_joint_certificates.py) accepts only explicit positive hints. It negates each derived clause and verifies unit propagation ending in a contradiction, through the empty clause. The replay used 22,662 variables, 622,314 clauses, 169,218 checked additions and 5,353,540 antecedents. The SHA-256 of the DIMACS input is `5ff09f73c3797efac2e04a5b8cf4859c0e9cc32d088948c943f5ed12227e785c`. The checked proof digest on this run was `abaf9c015e083f281e03a45bc4f01ec1a41da6f8d70e0789439d71510bef1c93`.

Removing the 36 exclusions admits a table. The checker extracts five names, restores the missing square-square pairs at level 12 and directly checks all 32,568 strict comparisons on 2,401 inputs. That particular table violates seven exclusions. Thus comparing reports and respecting floors inside this small face alone would leave the question open.

The refutation rules out every 15-run continuation, including returns to the previously chosen block. This rules out 17 runs above. For the upper bound, use the [nine-run selector](checking-positive-only-side-four-hall-witnesses-on-the-whole-permission-lattice.md) on A as long as A has a witness and on B thereafter, canonically lifting every local word. A cannot regain feasibility on a descending chain. This supplies 18 runs on the original host. The proof is a finite certificate for named Hall witnesses. It gives no lower bound against unrestricted polynomial-time computation.
