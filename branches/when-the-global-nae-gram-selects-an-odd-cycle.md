# The global signed-triangle Gram can force an inconsistent pair selection

For each signed NAE triple let its three evaluated unit vectors be the variable vectors multiplied by the literal signs. Minimize the sum $S$ of their three pair correlations over all rows. This is equivalent to maximizing the summed signed triangle cut weight. On the optimal face minimize the squared Frobenius norm of the Gram matrix. In each row choose a pair of minimum signed correlation and require its literals to be opposite. Test the resulting binary parity equations, with an independently fair raw word on failure.

**There are connected, bounded-occurrence, satisfiable signed NAE sources for which every optimal Gram forces all three edges of an odd cycle, with a strict $3/8$ margin in each of its three rows.** A $k$-block chain contains $k$ edge-disjoint such contradictions. Every choice among the remaining ties fails. A fair fallback passes the original ordinary-clause test with probability below $`3^{-k}`$, giving full physical relative second moment at least $(1-0.55^N)^2 3^k/T$ after at most $T$ attempts. The same Gram rule succeeds on both earlier recoverable families. [Previous opposed-pair controls](greedy-opposed-pairs-on-a-connected-nae-source.md)

## A rational primal and dual certificate

Begin with three core variables $a,b,c$. For each core edge $e=ij$ of the triangle, introduce a new bit $`z_e`$ and print the primary row $`\mathop{\mathrm{NAE}}\nolimits(i,j,z_e)`$. For each of the six incidences $(i,e)$ print three rows

```math
 \mathop{\mathrm{NAE}}\nolimits(i,\neg z_e,w_{ie1}),\quad
 \mathop{\mathrm{NAE}}\nolimits(i,\neg z_e,w_{ie2}),\quad
 \mathop{\mathrm{NAE}}\nolimits(i,\neg z_e,w_{ie3}),
```

with a fresh private helper in each. This gives 21 rows on 24 variables. Given any three core bits, choose each $`z_e`$ to satisfy its primary row, then choose each private helper to satisfy its own row. This direct extension also works after arbitrary hidden literal switches. Joining $k$ blocks by identifying the last core of one with the first core of the next gives $23k+1$ sites and $21k$ triples. Each site occurs in at most sixteen native rows or thirty-two ordinary clauses. All three sites in a row are distinct.

Use a variable's name also for its vector. For every feasible Gram the following identity is an explicit positive semidefinite dual certificate, with a sum of the right sides over blocks on the chain:

```math
 S+27=\tfrac12\|a+b+c\|^2
       +\tfrac13\sum_{i,e,t}\|\,i-z_e+\tfrac32 w_{iet}\,\|^2.
 \qquad (1)
```

Indeed the first square contributes the three core correlations. The three helper squares for one incidence contribute $`-2\langle i,z_e\rangle`$ and the required helper correlations. In the objective that same coefficient is $1-3=-2$, from the primary row and the three helpers. All diagonal contributions sum to 27.

For equality, choose equilateral cores, so the three pairwise correlations are $-1/2$ and $a+b+c=0$. Let $q$ be orthogonal to their plane with squared norm $15/16$. On core edge $e=ij$ set

```math
 z_e=-\tfrac14(i+j)+q,\qquad w_{iet}=-\tfrac23(i-z_e).
```

Every displayed vector has unit norm and every square in (1) vanishes. These vectors require only three dimensions and their Gram is rational. A common equilateral palette can be permuted on each next block to match its shared core. The optimum on the chain is therefore $-27k$.

Conversely, every optimum makes each square zero. The core sum condition forces each of the three core edges to have correlation $-1/2$. Each helper equation gives $`\|i-z_e\|=3/2`$, so $`\langle i,z_e\rangle=-1/8`$. Thus the three correlations in each primary row are $(-1/2,-1/8,-1/8)$, and its unique selected pair is the core edge. Requiring all three such edges to be opposed is impossible. The helper correlations in literal order $`(i,-z_e,w)`$ are $(1/8,-3/4,-3/4)$, so every helper tie selects a private leaf edge. These conclusions hold on the entire optimal face and in particular at its minimum-Frobenius point. Conjugating the Gram by a diagonal sign matrix proves the same facts for any literal switch.

The selected-edge relaxation itself can be evaluated exactly. Give each chosen literal pair the error $`(1+\langle u,v\rangle)/2`$ and reoptimize over a fresh Gram. Every core triangle contributes at least $3/4$ by the norm-square identity for its core sum. Equilateral cores attain that value, and every chosen helper edge is exactly satisfiable by choosing its private vector after its other endpoint. Therefore the minimum mean selected-edge error is $1/28$ for every choice at the helper ties. In particular it exceeds $`g_F^2`$ when the native NO gap $`g_F<1/\sqrt{28}`$, as in the explicit bounded-occurrence gap conversion. [Selected-edge rounding criterion](rounding-a-pair-of-covering-words.md) · [Native gap conversion](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

## Stability under approximate optimization

Let $d$ be the sum of the nonnegative terms on the right of (1) for a single block. Put $s=a+b+c$, so $`\|s\|\le\sqrt{2d}`$. For any core edge $ij$ with opposite core $l$, $i+j=s-l$ gives

```math
 \left|\langle i,j\rangle+\tfrac12\right|
 \le d+\sqrt{2d}.
```

At each incidence some one of its three helper residuals has norm at most $`\sqrt d`$. By the reverse triangle inequality $`|\|i-z_e\|-3/2|\le\sqrt d`$. The upper bound $`\|i-z_e\|\le2`$ then gives $`|\langle i,z_e\rangle+1/8|\le(7/4)\sqrt d`$. A block with $`d\le1/1024`$ still has a core selection margin greater than $1/4$ in each primary row. If the total feasible objective exceeds the optimum by less than $k/1024$, there is such a block. At error at most $k/2048$ there are at least $k/2$. The contradiction on one good block also survives absolute correlation evaluation error up to $1/8$ per entry. This statement uses the summed correlation convention for $S$.

## The fair fallback and full physical cost

Encode each native triple by its ordinary signed disjunction and its complementary disjunction. A violated NAE triple gives one ordinary violation, so $m=42k$ ordinary clauses preserve the integer loss. Every proper NAE triple fails with probability $1/4$ on a fair word. Hence the native NO gap is at most $1/4$, its ordinary encoded gap $`\gamma`$ is at most $1/8$, and the original passing threshold $`\gamma m/2`$ is at most $21k/8$. This is the same gap conversion as in the source control above.

The one-block fair-loss generating polynomial can be computed before reading any large Gibbs partition. Put $b=(1+z)/2$. If the two core bits of an edge agree, its private bit matches them with probability $1/2$. In that case the primary fails and all helpers pass. Otherwise the primary passes and the six independent helper failures have probability $1/2$ each. The edge factor is $A=(z+b^6)/2$. If the cores differ, the primary always passes and three helpers can fail independently, giving $B=b^3$. The three core bits all agree with probability $1/4$, and otherwise exactly one core edge has equal endpoints. The one-block polynomial is consequently

```math
 P(z)=\frac{A^3+3AB^2}{4}.
```

Conditioning on either value of one entry core leaves this polynomial unchanged by global bit complement. Exposing blocks from left to right gives $P(z)^k$ for the connected chain. At $z=1/3$, $P(1/3)=200815147/12397455648$ and $`3^{29}P(1/3)^8<1`$. Therefore

```math
 \Pr_{\rm fair}(f<21k/8)
 \le \big[3^{21/8}P(1/3)\big]^k <3^{-k}.
```

Every exact Gram attempt uses the fallback because of the core contradiction. Selecting any one of at most $T$ attempted raw words gives passing probability at most $`T3^{-k}`$. The physical YES mass of the actual passing event is at least $1-0.55^N$ at the original strengths. Event Cauchy–Schwarz yields the stated full-moment bound, including an ideal physical conditional on all remaining sites. For a clause-dependent positive control, assign the shared cores once, extend through the primary and helper rows as above, and choose a pair actually opposed at that word in every clause. These chosen equations are consistent, and every solution to them passes. [Original physical passing event and transfer](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

## Earlier positive controls and compiler scope

On an articulation chain of three singleton-negation clauses per triple, the three signed objectives sum to minus the three pairwise correlations in the hidden witness coordinates. Their minimum forces all three vectors equal. Connectivity therefore forces the unique rank-one witness Gram. Every minimum-correlation pair in an individual signed clause is opposed at the witness.

The nine-site linear block from the same earlier control also forces its witness Gram. In its base coordinates set $`u=v_0`$, let $A$ be the sum of the four vectors at $1,2,5,7$ and $B$ the sum at $3,4,6,8$. Each aggregate pair coefficient from zero to an outer vertex is $-1$. Between the two groups the coefficient is $-1$ and within each group it is $+1$, directly from the twelve printed rows. Thus its signed score is

```math
 -4+\tfrac12\|A-B\|^2-\langle u,A+B\rangle.
```

The minimum $-12$ forces every outer vector equal to $u$. The same result holds after gluing and after switches. These two controls distinguish the global Gram selector from the earlier uniform feasible-pair selector. [Both original fixtures](greedy-opposed-pairs-on-a-connected-nae-source.md)

The obstruction above is on the signed ternary **source**. Applying the explicit source-to-cover construction to this admissible source and these selected pairs gives a cover of its genuine cubic four-site output with no exact rowwise patch, because that construction makes patch feasibility equivalent to joint consistency of the selected source edges. A different Gram objective posed directly on the four-site native variables, another cover, or direct verification after rounding would require its own analysis. The argument supplies no conclusion for either project-level complexity implication. [Precise source-to-cover equivalence](rowwise-projections-of-a-ternary-cover.md#moving-all-remaining-compatibility-to-the-source)

The checker verifies the rank-three Gram and all 300 symmetric dual coefficients exactly. It checks the two old sources under switches, the forced odd cycle, 512 sign-switched constructive witness extensions, and the full 24-bit fair-loss histogram by integrating the private bits from the literal truth tables. On one block the exact maximal-threshold fallback probability is $104923/2097152$. [Rational certificates and finite laws](../experiments/gram_selected_nae_pairs.py)

    python3 -B experiments/gram_selected_nae_pairs.py
