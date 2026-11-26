# Readout search and rainbow circuits

## R7. A distinguished element for the target parity

Let A be any binary n-by-n matrix in the unmarked guarded problem, P a binary k-by-n matrix, and b a nonzero target. A word y must satisfy Py=b and y_i(Ay)_i=0 at every site. Build a binary vector matroid with a pair of elements of colour i for each site, plus a distinguished element q of its own colour. For site i the two columns are (A_i,P_i) and (e_i,0), with subscripts on matrices denoting columns and e_i a unit vector. Put q=(0,b).

A satisfying assignment exists precisely when a circuit through q has at most one element of each colour. Indeed the first selected elements of the pairs encode y, and the second encode a word u. Their sum equals q precisely when u=Ay and Py=b. The colour restriction is equivalent to disjoint supports of y,u. Any selection summing to q contains an inclusion-minimal subselection spanning q, yielding a circuit through q, since q is nonzero. Conversely all columns of a binary circuit sum to zero. A circuit itself thus gives a witness. If b=0 the all-zero word suffices. Arbitrary per-vertex marks can also be placed on the diagonal of A, since on Boolean assignments y_i²=y_i.

Dependent or contradictory rows of the readout are removed or recognized by elimination. If the remaining k rows are independent, the matroid has rank n+k, by its n unit columns and the k independent readout rows. It has n+1 colours. Thus a fixed number of readouts gives a fixed gap between rank and the number of colours. The special structure of the paired matrices, and the condition that the circuit use q, remain part of the problem. Merely finding a rainbow circuit in the full matroid can select one omitting q.

## R8. Minimal support and universal diagonal nullity

On an unmarked symmetric instance take any satisfying word y whose support S is inclusion-minimal among words with target b. In the graph on S all degrees are even, so its binary adjacency matrix B=A[S,S] satisfies B1=0. Let P_S be the readout restricted to S. Dropping the vertices of a nonempty word z on S preserves the target exactly when P_S z=0. It preserves feasibility exactly when (Bz)_i=0 at every vertex retained. Vertices outside S always remain absent. Thus minimality is equivalent to

    ker(B+D) ∩ ker(P_S) = {0} for every binary diagonal matrix D.

Indeed supp(Bz)⊆supp(z) holds precisely when some D has Bz=Dz. In particular every binary diagonal perturbation of the induced adjacency has nullity at most rank(P_S)≤k. If there are t disjoint nonempty omissions each having odd neighbourhood contained in itself, an appropriate common diagonal kills all t words, so t≤k. These conditions depend only on the induced candidate graph and its labels.

For an equivalent colourful certificate of minimality, colour the two vectors (B_i,(P_S)_i) and (B_i+e_i,(P_S)_i) by vertex i. Every full choice of representatives must be independent, since its matrix is the vertical stack of B+D and P_S. Equivalently this paired matroid has no rainbow circuit anywhere. Its rank lies between |S| and |S|+k, and in fact equals |S|+rank(P_S) since the pair differences give all first-block unit vectors. This second representation characterizes minimality on a supplied candidate. The first representation locates an arbitrary witness in the original instance.

The rank-versus-colour gap is pertinent to a known binary matroid theorem. Bérczi and Schwarcz prove that every rainbow-circuit-free colouring of a loopless binary matroid using exactly its rank many colours can be ordered so that its successive colour classes are cuts in the successive restrictions. Their theorem supplies context at zero gap. Extending such structure to a positive gap with pairs and converting the structure of an unknown minimal witness into a polynomial-time search are open obligations here. [Published article](https://doi.org/10.1016/j.disc.2022.112830)

These equivalences are elementary and claim no priority over prior matroid encodings. They supply a common question for the readout and hidden-layout programs about binary representations near the maximum number of colours. [Earlier parity results](readout-frontier.md)
