# What a hidden quadratic map tells us about a witness

December 14, 2026 · Opening comparison for the [mixed guard reader](several-global-quadratics-on-many-hidden-guard-components.md) and the [degree transfer](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md). This is a control for comparing methods. No priority claim or new external proof premise is attached to it.

## A literature comparison before a new algorithm

The available object is a list spanning Boolean equations, after an unknown change of input coordinates and mixing of the rows. The required answer is a common zero on every promised positive input, with a polynomial stopping bound on all inputs. Test any claimed reuse on that interface.

* **Multivariate quadratic cryptography.** Canteaut, Couvreur and Perrin, [v3, May 16, 2022, Propositions 13–14 and Algorithm 1](https://arxiv.org/pdf/2103.00078v3#page=9), relate the linear part of the Boolean Jacobian to the quadratic coefficients. Their extended-affine comparison uses two maps. It permits an affine correction in the output depending on the input. Grant that invariant and the correspondence equations. [The recovery procedure](https://arxiv.org/pdf/2103.00078v3#page=17) forms rank tables and tries matches for selected directions. Charge table size, guesses and surviving choices as functions of the length of the coefficient list. A comparison to a supplied reference or a correction that moves zeros leaves work for a witness algorithm.
* **Isomorphism of polynomials with two secrets.** Plût, Fouque and Macario-Rat, [v3, December 22, 2014, Theorem 2.10 and Section 4](https://arxiv.org/pdf/1406.3163v3), study pencils. The odd-characteristic result on pairs cannot simply be applied to a growing binary tuple. Check separately what the characteristic-two treatment retains. Hiding a source map, supplying two systems to compare, and recovering one acceptable input carry different information.
* **Low rank.** Compare the [simple polar span](separating-a-dense-quadratic-from-hidden-guards-and-affine-tests.md) with MinRank and support minors. Bardet and Gilard, [v2, July 21, 2025](https://arxiv.org/abs/2502.12721v2), analyze generic instances. A span containing prescribed products and alternating dependencies needs its own justification for any such estimate. One low-rank combination can leave both the rest of the span and the affine lift unknown. Include the [Oil and Vinegar comparison](https://doi.org/10.1007/BFb0055733) in the dedicated review of invariant subspaces. Identify the common subspace, the dimension and nondegeneracy assumptions, and whether a solution can be lifted when those assumptions hold.
* **Proof complexity.** In the polynomial ring and for degree-compatible orders, [Caminata and Gorla, v2, June 1, 2022, Theorem 3.1](https://arxiv.org/pdf/2112.05579v2) express solving degree as the maximum of last fall degree and the maximum degree in the reduced Gröbner basis. Distinguish the cost of computing that basis, deriving a contradiction, and finding one point. State Boolean field equations, allowable reductions, and whether a derived row can be multiplied again. Compare a hard restriction with [Mikša and Nordström, v1, May 6, 2015](https://arxiv.org/abs/1505.01358v1) on functional pigeonhole instances under expansion. A transfer to another encoding needs explicit substitutions and the right axioms.

* **Hidden local equations.** [Huang, v1, November 6, 2023, Theorem 3.2](https://arxiv.org/pdf/2311.02804v1#page=8) treats a direct product of local systems under invertible linear input and output changes, with radical local ideals. Check the local geometric point counts, local last fall degrees, characteristic and field equations. Part 1 treats a unique rational point. Part 2 has a field-size condition. The enumeration cost in part 3 depends on the total rational point count. Try the uncoupled problem first, then exhibit the first coupling that violates the decomposition or the first count that makes the cost too large. A representation exhibiting a coupling alone does not rule out a second decomposition.

These are published comparison targets or specific public preprint versions. Record the current publication and dependency status of a result before using it in a proof. Preserve the precise version if a later edition renumbers a claim.

## A fixed polar test with changing linear terms

The following calibration isolates the part of a common-zero problem invisible to the linearized Jacobian. It uses the familiar extension by monomial variables. It makes no promise about the component bounds of the guard reader.

Work over $`\mathbb F_2`$ with $`n\ge3`$ original bits. Use bits $a,b,r$, one $`y_{ij}`$ for every increasing pair, one $`z_{ijk}`$ for every increasing triple and one $`w_C`$ for every possible signed clause on three distinct names. All displayed rows are required to be zero.

```math
 ab+1,\quad ar,\quad
 y_{ij}+x_i x_j,\quad z_{ijk}+y_{ij}x_k,\quad
 r x_i,\quad r y_{ij},\quad r z_{ijk},\quad
 r w_C+\alpha_C L_C.
```

Here $`\alpha_C`$ records whether the clause occurs. Expand the Boolean indicator that all three literals are false. Replace each pair and triple monomial by its named variable and the constant one by $a$ to get a homogeneous linear form $`L_C`$. For the all-positive clause the form is

```math
 a+x_i+x_j+x_k+y_{ij}+y_{ik}+y_{jk}+z_{ijk}.
```

The first two rows force $`a=b=1`$ and $`r=0`$. The next rows force the monomials. Every original witness extends with arbitrary $`w_C`$, and every zero projects to an original witness. There are only cubically many variables and rows.

Each row has a distinct square-free quadratic monomial. Its polar has rank two, these polars are linearly independent, and their common radical is zero since every variable occurs in some edge. The entire ordered polar tuple and every constant stay fixed as the activations vary. Even the identity input and output transformations witness extended-affine equivalence, with a linear correction. For a single triple, activating all eight clauses forbids every assignment. Deactivating any one leaves precisely the assignment it forbade. This survives a common invertible linear mixing of input and output, with independence and common radical preserved. Individual row ranks can change under output mixing. Recovering all polar coefficients still leaves the linear correction to use. An algorithm that also reads those terms may succeed.

The [executable control](../experiments/check_fixed_polar_activation.py) checks all 256 activation patterns on three bits. It enumerates the auxiliary monomial bits, with the slack factored out after checking the anchor, and tests each signed row separately on four bits. It does not test a hidden chart algorithm.

## A paired proof test

Check the same instances in ordinary dynamic polynomial calculus over the binary field with explicit Boolean axioms. In the displayed coordinates substitute the forced constants, the indicated monomials and zeros for the slack bits. Every non-Boolean row becomes zero or an original clause polynomial. For a monomial $m$, the Boolean axiom $`m^2+m`$ telescopes one factor at a time using the corresponding variable axioms, at degree at most $`2\deg m`$. A multiplication by one extension variable becomes at most three successive multiplications. Hence a degree $d$ refutation pulls back at degree at most $3d$. This counts formal degrees before quotienting by field equations.

Conversely $`a(ab+1)+b(a^2+a)+(ab+1)=a+1`$. With $ar$ derive $r$, then each $`r w_C`$. Remove those terms and replace the linearized monomials in each active row. One multiplication of a pair definition by the third bit suffices for each triple. Thus the original clause rows are available at degree three. These comparisons apply to the displayed encoding. Charge any change of variables, higher-degree inference, or different input promise separately.

Give the constructive and lower-bound owners the same activated input. Require the former to identify where it uses information beyond the polar data and the latter to identify exactly which inference its bound excludes. The control rules out a decision from the shared invariant alone. It leaves public witness recovery and both class objectives open.

## A separate comparison for quantum information

[Jain, Shi, Wei and Zhang, v1, March 6, 2012, Theorems 1–2](https://arxiv.org/pdf/1203.1153v1#page=3) relate bipartite pure-state approximation to approximate rank and exact generation of classical correlations to positive semidefinite rank. Compare these costs with [the conditional entropy inequality](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md) at the same cut, with the same error metric and normalization. Give a separate argument for using many cuts, correlating the crossing records and charging success before filtering. Compare a coherent continuation with its measured version. A stronger information inequality is a mathematical result in its own right. Its consequence for SAT requires an input construction and a guarantee on the original verified output.
