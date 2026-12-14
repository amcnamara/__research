# Two generations of reads on signed clause stars

Take any connected simple cubic graph. Keep a bit at each vertex and another bit $`y_e`$ at the middle of each edge. Every incidence asks for equality or inequality between its two bits, with its own supplied sign. There are connected proper ternary formulas on this graph whose cold partitions admit deterministic relative counts at every fixed rational $`0\lt t\le1/16`$. At every unpinned vertex more than two neighbors are read on average in a single threshold update. The certificate comes from computing which sites those neighbors can read next.

For each incidence print the two binary clauses for its signed equality, with the same fresh positive literal $z$ added to both. Summing over $z$ gives factor 2 when the relation holds and $1+t$ otherwise. At each edge midpoint print 24 rows $`(-y_e\lor a\lor b)`$ on fresh private pairs. They contribute $`4^{24}`$ for $`y_e=0`$ and $`(3+t)^{24}`$ for $`y_e=1`$.

To specify both original promises, put four more eight-row groups at each midpoint. In a NO group print all eight sign triples on $`y_e,a,b`$ with a fresh pair. Every word fails exactly one row, so the summed factor is $4t$. In a YES group use four fresh pairs and for each print $`(y_e\lor a\lor b)`$ and $`(-y_e\lor a\lor b)`$. The summed factor is $(3+t)^4$ independently of $`y_e`$. There are 60 rows per edge, each using three distinct variables. The YES word can set the incidence helpers and positive private literals to one. On NO the minimum is exactly four rows per edge, above the $1/16$ gap. The midpoint degree in the printed formula is at most 60 and all other degrees are bounded. Arbitrary incidence signs preserve both statements.

Set $R=2/(1+t)$ and $`\theta=((3+t)/4)^{24}`$. At an unpinned vertex the three signed midpoint values give odds ranging from $`R^{-3}`$ to $R^3$. At each interior threshold in the resulting probability range, the output is a nonconstant threshold in the number of agreeing neighbors. Each of the three inputs is essential. The mean read count is exactly $`3(R^3-1)/(R^3+1)>2`$. At a midpoint, odds of one never exceed $`\theta R^2\le4\theta`$. A nonconstant map can occur only on a threshold interval of total length at most $`4\theta`$, and at most two neighbors are read there. In the expected-read matrix $A$, all entries connect unlike site types. Consequently

```math
\max_i (A^2\mathbf 1)_i\le 24\theta\le24(49/64)^{24}<1/20 .
```

The two-generation criterion now gives a deterministic relative approximation in polynomial bit time for the original partition, with all private scalar factors restored. The proof works under arbitrary pins to retained sites because a pinned threshold map can lose dependencies but cannot gain one. It allows every ordering of the retained sites and requires no width bound on the cubic graph. The constructed promises already have a direct decision by inspection. Their role here is to test a counting certificate in a regime where its single-generation hypothesis fails. [Counting theorem](deterministic-counting-from-subcritical-update-histories.md)

The executable prints the original rows, sums private completions, and exercises the counter on signed $`K_4`$ with both hub-first and interleaved schedules. The 360-row YES and NO instances have minimum losses 0 and 24. At $t=1/16$, the maximum first- and second-generation read sums were approximately 2.21770 and 0.02366. At $`t=2^{-256}`$ they were 2.33333 and 0.01748. The rational checks include 1,824 private fibers, 6,912 private extensions, 16 marginal enclosures and eight full partition intervals. Run the following from the repository root. [Native generator and controls](../experiments/subdivided_signed_clause_stars.py)

~~~sh
python3 -B experiments/subdivided_signed_clause_stars.py
~~~
