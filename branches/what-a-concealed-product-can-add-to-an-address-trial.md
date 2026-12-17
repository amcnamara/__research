# What a concealed product can add to an address trial

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [mixed quadratic test](recovering-a-power-address-from-mixed-quadratic-equations.md#what-the-public-calculation-discovers) supplies a useful challenge on an actual measured source. At the demonstrated positive signing the extra linear checks already change the degree cost substantially. In general one can charge the entire deduction for that type of product to the **inner dimension**. This also limits the repeated use of the test on a family of unique old sources when including pair product names.

## Replace one column at a time

Use binary polynomial calculus on the Boolean cube. Cap $d$ includes addition of arbitrary available lines and multiplication of a line of degree at most $`d-1`$ by a name. A line means a polynomial proved zero. Suppose we have all equations

```math
 X Y^\top = C,\qquad
 X,Y\text{ of shape }p\times s,\qquad 1\le s\lt p
```

through cap $d$. Entries of the factors are affine in the names. The right side is constant. This includes arbitrary invertible input and equation changes as in the cited calculation. Passing back through those changes uses just linear combinations of equations and Boolean identities. No identification of a hidden coordinate system by the reader is assumed in the following simulation.

* If $`\mathrm{rank} C\gt s`$, derive a contradiction.
* At $`\mathrm{rank} C=s`$, derive all restrictions of the columns of $X$ to the column space of $C$ and of the columns of $Y$ to the column space of $`C^\top`$.

Both deductions cost at most $`\max(d,s+2)`$. These are exactly the rejection and saturation conclusions from the [independent product calculation](recovering-a-power-address-from-mixed-quadratic-equations.md#what-the-public-calculation-discovers). At smaller right-side rank that comparison has no such conclusion.

Indeed, fix any $`s+1`$ row indices. Any determinant of $`s+1`$ columns of $X$ on these rows is identically zero, with repetitions allowed. By induction one can now replace any subset of its columns by columns of $C$. Expand in a replaced column as a linear combination of the original columns with affine coefficients, plus the error from the corresponding entries of the displayed equations. Each earlier determinant costs at most $`s+1`$ in degree **after** forming it and can be multiplied by its affine coefficient at cost $`s+2`$. The error terms multiply a derived quadratic by at most $s$ affine entries. This is where reuse of earlier lines matters. [PricingMixedPolarMinors.replaceAll](../lean/PricingMixedPolarMinors.lean) at `0bb912486` checks the induction with coefficient degree one or higher. Here the determinant size is $`s+1`$ and the coefficient degree is one.

For rejection use $`s+1`$ columns of a nonsingular minor of $C$. For saturation use $s$ independent columns of $C$ and one arbitrary column of $X$. Taking the $s$ pivot rows and any one additional row gives precisely the affine condition on that additional row up to a nonzero constant. Repeat after transposition. The induction uses no independence of the variables. Independence will only be needed to count how much matrix size can be hidden in the allowed names.


## The same measured source

The [replay](../experiments/checking_the_degree_cost_of_the_hidden_product_rank_trial.py) at `0bb912486` uses the [existing program](../experiments/pricing_a_genuine_address_by_public_quadratic_derivatives.py). It starts with the transformed quadratic equations themselves. The published full signed control separately checks the expansion to physical clauses. Here the equality with that control is checked at the level of old names, pins and measured address. No physical degree is inferred simply by calling a hidden quadratic an axiom.

With $`(p,s)=(3,2)`$ there are twelve inputs. Before supplying the extra linear checks, both the saturation and rejection tests have nine independent rows at cap two, then 117 at cap three and no affine line in either closure. There are 299 squarefree coordinates through degree three. At four the saturation system gives 788 of 794 coordinates in its line space, including eight independent affine restrictions, and the rejection system gives 794. With the eight supplied linear checks already at cap two, all twelve inputs are fixed in the saturation system. The word is 1009 in the original low-bit ordering. Completing the 457 old names passes all 17 pins and gives address seven. Thus this positive comparison at the level of the generating equations does not separate the rank inference from quadratic closure once all its extra linear information is counted.

## A restriction on the whole signed trial

In the [printed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) write $`m=2^k`$ and $`n=\lfloor m/k^3\rfloor`$. Use the [expanding unsatisfiable proper ternaries](when-all-quadratic-consequences-miss-the-wrong-address.md#a-ternary-contradiction-with-no-quadratic-lines) on $N$ positions, where $N$ is the largest multiple of three at most $`n/32`$. They have at most $`7N`$ clauses and ordinary polynomial calculus refutation degree $`\Omega(N)`$. We need this last fact only over the binary field.

Use one block. Split every clause $`l_1\lor l_2\lor l_3`$ using its own site $z$ and a common activation $a$, by the two clauses

```math
           (a\lor l_1\lor z),\qquad
           (\neg z\lor l_2\lor l_3).
```

Add an arbitrary disjoint proper unique old payload on up to $`n/4`$ sites. Fill to $n$ by spare sites. When $a$ is one clamp the block variables, split sites and spares to zero. Pad each short clause by all sign choices on distinct other sites as usual. Activation zero is impossible. Hence the old source has exactly one word, and by the original construction there are two genuine final words. We may keep the guard explicitly fixed to zero or eliminate its circuit.

Write $r$ for the number of first raw binary readings on old names. With probability at least $`1-2^{-k^2}`$, the columns on $`r+k^2`$ designated spares have full row rank. Indeed test each of fewer than $`2^r`$ nonzero row combinations. This uses only the original independent raw coefficients. On that event use **any** proposed vector of readings, fixing the payload to its true word for the argument only. Put $`a=0`$, leave the expanding variables formal, take $`z=\neg l_1`$ and use a linear right inverse on the spares to meet the raw readings. All old sites and prefix wires are now affine functions of the expanding variables. There is no need for separate slots in this binary argument. The marker and private variables take value zero. The power gates, outer chains and one legal late completion are constants at the proposed address. The outer chains have zero coefficient at the formal old sites and first prefixes. As in the [signed substitution](what-a-sparse-clause-proof-can-learn-about-an-odd-power-address.md#the-price-on-the-actual-print), either endpoint is available. Signed permutations just permute or complement the substitutions.

Every physical axiom therefore becomes zero or an available block equation. Permit further names whose substitutions have degree at most $e$ and whose defining violations vanish identically under substitution, for example **all** products of pairs of original letters at $`e=2`$. Physical or helper premises derivable after substitution within the charged bound are equally harmless. A derivation at cap $d$ pulls back through cap $`ed`$, since multiplication has room for one further name. This holds even after cancellation and reuse, by evaluating the current multilinear parent at each step.


Consequently if $e$ is bounded and $`d=o(n)`$, even **arbitrarily many** interleaved uses of the two product inferences with $`s=o(n)`$ leave every proposal unrefuted. Take uniform bounds on the caps and inner dimensions over the derivation. Replace all special inferences in order by the determinant derivations, working throughout at the maximum of the caps and inner dimensions plus two. Even a temporary determinant line need never be used above that bound. Pull back the resulting proof, contradicting the degree lower bound.

In particular this covers each disguised calculation on $`o(n^2)`$ formally independent coordinates as in the positive example, since $`2ps\ge 2s^2`$. Arbitrarily many other names can be available in the derivation. If there are more, they cannot count as independent factor entries for this size estimate without paying for them. **A larger test can deliberately introduce separate aliases for repeated entries**, with their defining equalities present as additional equations. The number of actual degrees of freedom of the old word alone does not bound the inner dimension of such a description.

For a bounded score in $`[-1,1]`$ depending on a proposal only through these refutation outcomes on the same public file, the absolute real versus uniform difference is at most $`2^{1-k^2}`$. All proposals have the same outcome on the span event. This does not bound other uses of the recovered equations, guesses about the payload, or arbitrary calculations on a print. In particular the source construction proves no difficulty for a reader that directly recognizes the unique old assignment. The general signed gap is open.
