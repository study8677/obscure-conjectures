# Conventions for the formal model

The plane is the product of two copies of the ordered Cauchy completion
of the rationals, not a floating-point plane. Directions and powers use
the operations on complex pairs over that completion. A positively
ordered phase for an $n$-gon can be obtained from the rotations
$(\cos(j\pi/(2n)),\sin(j\pi/(2n)))$ of the ordinary real plane. The
certified construction in the completion uses the addition law, unit
norm, the half-turn at index $2n$, and strict positivity of the
second coordinate before that half-turn. The actual vertex at index
$j$ is the phase at index $4j$: the two factors of two are the
definitions of `half` and `pt`, respectively. Translations, rotations
and rescaling take an arbitrary positive-radius regular polygon into
this normalized one without changing the arrangement incidence.

These conditions determine the step angle. In the ordinary real circle
the positive step angle must be one of $\pi/(2n),3\pi/(2n),\ldots$ below
$\pi$. If it were larger than $\pi/(2n)$, a first index strictly below
$2n$ would already reach or cross $\pi$ while staying below $2\pi$,
contradicting strict positivity. Thus index $4j$ advances the regular
polygon by angle $2\pi j/n$.

A carrier has zero power $|z|^2-(a+b)\cdot z+a\cdot b$. The label
range is precisely $0\le i<j<n$. A point is regular when exactly one
carrier passes through it. An edge is a connected component of the
regular-point set, and a chamber is a connected component of the
complement of the carriers. The predicate `LiteralFace` requires
exactly two distinct edges supported in the boundary of the chamber.
For comparison, the [OEIS row sums](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A358/A358782.seq)
count bounded regions: for a connected arrangement the displayed
Euler expression is edges minus vertices plus one. The published
[Lean translation](https://github.com/lefttosolve2/open-math-agents/blob/99f77fe/statements/oeis-a359009.lean)
also expressly counts only bounded chambers. The theorem here is
slightly stronger: it tests the exterior chamber too. At 235,
boundedness of every chamber counted in our theorem follows from
classification as an isometric image of the verified crescent.

The analytic symbols in the exposition and the algebraic definitions
in Lean refer to the same geometry: squared Euclidean norm, its induced
topology of open boxes, and the corresponding connected components.
The finite witnesses for the sign checks do not stand in for those
geometric implications. The census only excludes or isolates possible
carrier pairs; the classification and enumeration theorems relate
those pairs to actual chambers.
