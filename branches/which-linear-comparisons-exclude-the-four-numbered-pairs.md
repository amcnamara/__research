# Which linear comparisons exclude the four numbered pairs

This linked audit of [the two simultaneous counts](two-missing-residues-after-every-single-count-passes.md) at `828eac11` grants the independent interval hypotheses and the projected spaces. It checks the specific two counts returned on the numbered input. After their coordinate tests the wrong marker has four candidate pairs. **Two more linear interval comparisons are necessary and sufficient**, even with arbitrary real directions. Requiring exact attainment of a projected integer changes this price.

## Fix the first total

Freeze the auxiliary counts at sixty. For excess counts $`0\le a\le7`$, $`0\le b,c\le8`$, put $x=a+b$, $y=a-b+c$. With fixed sign $`\kappa`$ and marker trial $`\beta`$ the two rows require $x$ and $`y+4(\beta+\kappa)`$ to vanish modulo fifteen. At fixed $x$ write $b=x-a$. Then

```math
 \max(0,x-8)\le a\le\min(7,x),\qquad y=2a-x+c .
```

The possible integer $y$ fill the interval

```math
 I_x=[\max(-x,x-16),\,\min(x+8,22-x)] .
```

Indeed successive choices of $a$ shift a length-eight interval by two. The identical bounds hold over the reals. Only $x=0,15$ can pass. Their sections are $`[0,8]`$ and $`[-1,7]`$. On a wrong trial the allowed second values $-4,11$ miss both sections. On a correct trial the two hits are $`(0,7\kappa)`$ and $`(15,7\kappa)`$. My first check expected only the endpoint word exhibited by the generator. Both placements lift to complete words at each sign.

## Exact directions for an interval comparison

Let $`D_+`$ consist of $(0,-4)$ and $(15,11)$, and $`D_-`$ of $(0,11)$ and $(15,-4)$. Both diagonals have midpoint $(15/2,7/2)$, the center of the placement image. A vertical direction keeps all four. Otherwise normalize the tested form to $x+s y$. Its width is

```math
 W(s)=7|1+s|+8|1-s|+8|s|.
```

The coefficients of $a,b,c$ give these three terms. Because the intervals are centered together, a diagonal survives exactly when $`15|1\pm s|\le W(s)`$ with its own sign. Substitution on the pieces cut by $-1,0,1$ gives the complete result.

| Slope | Candidates kept |
| --- | --- |
| $`0\lt s<2`$ | $`D_-`$ |
| $`-7/4\lt s<0`$ | $`D_+`$ |
| All other slopes, including the endpoints | Both |

Thus a family of directions rejects exactly when it meets both open ranges. Sum and difference work. The slopes concern the exact image. They do not give a precision guarantee for an approximate test arbitrarily close to a boundary. The original integer tests at slopes one and minus one retain their proved precision.

## Exact attainment after the same two coordinate tests

Instead ask whether a candidate's value of $p x+q y$ occurs on an integer placement. Here $p,q$ are integers. **One such comparison first suffices at $`\max(|p|,|q|)=13`$.** Simultaneous negation lets us assume $`p\ge0`$. An axis alone keeps all four. Suppose $`1\le p,|q|\le12`$.

* If $`q>0`$, the point $(q,11-p)$ has the value of $(0,11)$. In the displayed section $`I_q`$ its second coordinate is valid except at $(p,q)=(1,1)$. There use $(2,9)$.
* If $`q=-r<0`$, use $(r,p-4)$ for the value of $(0,-4)$. The exceptions from $`I_r`$ are $(p,r)=(1,1),(1,2),(2,1)$. In each case $(2r,2p-4)$ works.

For $13x+y$ the minimum is zero. The candidate value $-4$ is impossible. To realize eleven, $x=0$ gives at most eight and $`x\ge1`$ gives at least $12x$. Reflection about the midpoint excludes the other two values. The checker tests all 377 nonzero pairs with $`0\le p\le13`$ and $`|q|\le13`$. Only $(13,1)$ and $(1,13)$ reject. This uses equality to the value of one of four **already fixed** pairs. A single modular row alone still has a placement.

## Numbered check

The [replay](../experiments/check_two_numbered_totals_by_fixing_the_first.py) uses the [original linked packet sums](the-offset-and-the-placement-at-thirteen-demand-units.md) to evaluate all 648 excess triples. They give 256 distinct points. On both wrong sign trials, keeping the full field at three leaves 72 triples and keeping five leaves 26. With the full field fixed, append each line of the other field in order $(1,j)$ and then $(0,1)$ on the residuals $(x,y-11)$. The respective lists of counts are $6,12,14,16,14,10$ and $4,8,8,6$. The additional equations vanish at the frozen pool sizes. Any single modular scalar picks at most a line in each field, so each such scalar has a Boolean placement.

Separately the replay calls [family and survivors](../experiments/two_verified_totals_on_independent_token_intervals.py) on the complementary numbered sites at the actual indexed locations. Independent elementary changes of field bases, site and group permutations and all 32 reversals of the five groups gave 128 comparisons over signs and trials. The checker verifies both offsets and the two raw forms up to translation and common reversal. It tabulates each tested range directly from the words, including both endpoints. On wrong trials the two comparisons keep complementary diagonals. On correct trials each keeps three pairs with two common hits. Both placements at each sign passed all 3,856,578 original base clauses per word on 637 sites. The padding remains indexed. This test neither materializes the large Gram systems nor checks the separate general acquisition bound.
