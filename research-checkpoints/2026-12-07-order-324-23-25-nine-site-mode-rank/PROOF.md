# Incidence rank of degree-nine sites

Let the bipartite host have sides a≤b, edge count N, and a≤8. Write B for its zero-one small-to-large incidence matrix and (d_i) for degrees on the smaller side. Eliminate the larger-side block of the signless Laplacian minus (9I), which is negative diagonal since opposite vertex degrees are at most a. The number p of eigenvalues above nine is the positive index of (S=operatorname{diag}(d_i-9)+BWB^mathsf T), where the diagonal weight at a larger-side site of degree d is (1/(9-d)>0).

Let j count small-side degrees at least ten and q count degrees exactly nine. Let r be the rank of the q corresponding rows of B. On the coordinate subspace supported on these j+q sites the form of S is positive semidefinite; every kernel vector must have all j high-degree coordinates zero, because their diagonal weights are strictly positive. It then must lie in the kernel of the transpose of the q-row matrix, which has dimension q−r. Thus p≥j+r, and in particular q>0 implies p>j.

Select r independent rows among those q degree-nine rows. Every one entry of a nonselected row occurs in a column where at least one selected independent row is nonzero, since the nonselected row is a linear combination of the selected rows. Each of the q−r nonselected rows has exactly nine such entries. For any given column, its excess (full column size minus one) is at least the number of these nonselected entries, because if there are any, the column also contains a selected one. Summing yields (N-bge9(q-r)ge9max(0,j+q-p)).

The [weighted site cap](../2026-12-07-order-324-23-25-weighted-site-degree-cap) gives a maximum degree D for the smaller side. Each of the j large-degree sites contributes at most D, the q sites degree nine and all others at most eight. Hence the sum of degrees does not exceed the maximum of (jD+9q+8(a-j-q)) over pairs satisfying the preceding necessities.

If p=0, the bound improves to N≤7a. Every small-side site has a neighbor of mask size at least two, since a≥2 and the host is connected. A degree-eight site then has Schur diagonal (-1+sum 1/(9-d)>0), since each summand is at least (1/8) and one is greater. A site of degree at least nine also has positive diagonal. Either contradicts zero positive modes.

The checker applies these conditions to the existing [leaf-packing census](../2026-12-07-order-324-23-25-critical-leaf-packing), leaving sizes above eight unchanged. Results in the simultaneous exact four-side enumeration overlap this screen and must not be added without taking a union.
