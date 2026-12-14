# Which public filter is lost by deleting a listed word?

I checked [the indexed condition](one-more-quadratic-on-the-hidden-binary-public-input.md) at `3812fa98` and [the list compiler](../experiments/a_minimum_list_for_later_public_quadratic_conditions.py) at `4bf9e0ac`. On the five-by-five biclique all 31 listed words are necessary to cover every attainable quadratic test with that list. **A single random choice has a different optimum.** The best worst-case success is $1/31$ if restricted to any minimum covering list and $8/62$ on the whole family of 63 true words.

The draw is chosen using the base alone. An adversary knows its law and fixes a feasible test before the draw. A test seeks $h=1$ on a base word, equivalently it adds the equation $1+h=0$. The following checks concern the base and the extra row separately. Locating a mixed base by [polar minors](separating-mixed-quadratic-conditions-on-public-binary-clauses.md) at `c32ad0e2` has its own hypotheses.

## Both sides of the affine pin

In the hidden coordinates of $`K_{s,s}`$ the true words are two $s$-dimensional binary cubes with only the origin in common. Every nonzero linear form on one shore leaves $`2^{s-1}`$ words at one and $`2^s+2^{s-1}-1`$ at zero. A translation just permutes the two answers. The second shore remains free at the value admitting the origin and is forced to zero on the other branch. This calculation allows a form involving every member of the free class. The general [common trigger argument](one-more-quadratic-on-the-hidden-binary-public-input.md#pin-just-one-bit-when-the-class-is-free) applies to the parent promise. An additional filter can still kill either branch entirely.

[Independent replay](../experiments/check_all_free_bits_and_saturating_quadratic_tests.py) at `467e329b` inverted the actual seed-37 affine change by enumerating all 1,024 inputs and retaining exactly the hidden shore words. Among those 63 words the default 684 fails the extra mask polynomial with terms 3, 12 and 48. Exactly 44 pass. On each of the 62 nonzero forms across both shores, test both values by direct restriction. All 124 solution sets survived the affine back-map, including after saturation. Testing the indexed filter before substitution with the pin adjoined and after substitution with the pulled-back target gave valid answers throughout.

| Forms | Filtered at hidden zero | Filtered at hidden one |
|---:|---:|---:|
| 38 | 32 | 12 |
| 16 | 34 | 10 |
| 5 | 36 | 8 |
| 3 | 28 | 16 |

The actual first displayed mask 899 has hidden linear part 21, involving three old coordinates. Requiring this displayed bit to be zero gave word 4 at the first trial. Requiring one forced a second trial and gave 41.

## An annihilator for every deletion

Evaluate the 56 constant, linear and quadratic monomials on the returned words, treating each column as a binary vector. Alongside each column operation retain the polynomial in the original displayed coordinates. Every dependency produced when inserting a column must vanish also on the entire 63-word set. This tests the kernel directly. In all three tested charts the dimension of this kernel was 25, leaving row rank 31. This also follows by retaining the constant once and using the five singletons and ten pair products separately on each shore. A degree-preserving affine change cannot alter that rank.

For listed position $j$ solve the column system for the vector with its sole one there. The resulting polynomial $`h_j`$ vanishes on the list with that position deleted, but the deleted word makes it one. I checked both evaluations directly on every list and verified a returned word from the filtered solver for each $`h_j`$. Here is how many of the full 63 satisfy each distinguishing test.

| True hits | Original chart | Printed sign 0 | Printed sign 1 |
|---:|---:|---:|---:|
| 8 | 14 | 18 | 28 |
| 12 | 6 | 2 | 0 |
| 15 | 10 | 8 | 1 |
| 16 | 0 | 0 | 2 |
| 19 | 1 | 3 | 0 |

The two prints had 2,670 and 2,722 signed clauses. The successful omitted indices were 12 and 7 and the initial base words 978 and 0 both failed their condition. The lists themselves contained 25 and 20 passing words. On each sign, all 44 true primary words expanded to satisfying assignments of the entire input. The two matched negative prints had 2,658 and 2,698 clauses and neither admitted a primary word. These checks end at the source witnesses. The parent owns the address probes and the separate shortened verifier.

## Optimal single draw for the same bicliques

For $`1\le d\lt s`$, a minimum list hitting every feasible degree-at-most-$`d`$ test has size

```math
            r=2\sum_{j=0}^{d}\binom{s}{j}-1 .
```

Its evaluation map is bijective on the restricted functions. Thus the least likely listed word has a distinguishing test, giving an upper bound $1/r$ on every law confined to that list. Uniform sampling attains it.

Allow any base word. A nonzero polynomial function of degree at most $d$ on one shore has at least $`t=2^{s-d}`$ hits. To see this, write it as $`A+x_s B`$. If $B=0$ double the lower-dimensional count. Otherwise the two slices disagree wherever $B$ is one, and $B$ has degree at most $d-1$. This induction starts with a constant or the trivial one-hit bound at degree equal to the dimension.

If the center fails the test, some shore contributes at least $t$ noncentral hits. If the center passes, both contribute at least $t-1$, totaling at least $t$ since $`t\ge2`$. Thus a uniform draw excluding the center guarantees $`t/(2^{s+1}-2)`$.

For the reverse bound choose a uniform shore and then a uniform affine subspace of codimension $d$ on it avoiding zero. The product of the $d$ affine equality indicators is a test of degree at most $d$. It vanishes on the other shore and has $t$ hits. By invertible linear symmetry every noncentral word has inclusion probability $`t/(2^{s+1}-2)`$, and the center is never included. Averaging gives a test of no larger success against any fixed law. This proves optimality. For $s=5,d=2$ the replay found 930 distinct tests of this type, each noncentral word appearing 120 times. The benchmark depends on this particular solution geometry. No general sampling guarantee on other hidden clause graphs is inferred.

```sh
python3 -Bu experiments/check_all_free_bits_and_saturating_quadratic_tests.py
```
