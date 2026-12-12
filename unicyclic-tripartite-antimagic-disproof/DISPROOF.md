# A triangle with leaves refutes Lau's Conjecture 3.1

**Source.** Gee-Choon Lau, [arXiv:2612.16288v1](https://arxiv.org/html/2612.16288v1), §1 and §3, Conjecture 3.1. The conjecture asserts that the local antimagic total chromatic number is three for every connected unicyclic tripartite graph, and also for finite disjoint unions of such graphs. We use the source's **total** labeling: one bijection from the disjoint union of the vertices and edges to the integers from 1 through |V|+|E|. The weight at a vertex is its own label plus the labels on all its incident edges. A labeling is admissible when adjacent vertices have different weights.

For an integer t ≥ 18, form G(t) from a triangle with vertices 0, 1, and 2 by attaching t new leaves to each of its vertices. Then |V|=|E|=3(t+1). Every leaf has a path to its triangle vertex, so the graph is connected. A vertex on a simple cycle must have at least two distinct neighbors; every leaf has only one. Thus every cycle is contained in the triangle, and the triangle is the unique simple cycle. Color the three triangle vertices 0, 1, and 2; give a leaf attached to vertex i color i+1 modulo 3. This is a proper 3-coloring, and the triangle also shows that fewer than three colors are impossible.

## Lower bound for every admissible labeling

Put p=3(t+1). The maximum possible leaf weight is (2p)+(2p−1)=4p−1, since it is the sum of two distinct labels in [1,2p]. Every triangle vertex has t+2 incident edges, so its weight sums t+3 distinct positive integers. In their increasing order the j-th integer is at least j. Its weight is therefore at least (t+3)(t+4)/2.

Writing t=18+s with s≥0, twice the difference of these two bounds is
`(t+3)(t+4)−2(12(t+1)−1)=s²+19s+8>0`.
Consequently every leaf weight is smaller than every triangle weight, regardless of the labeling. In an admissible labeling the three triangle weights are pairwise distinct, and any leaf supplies a fourth weight. This proves that the local antimagic total chromatic number is at least four.

## An admissible labeling with exactly four weights

Put labels 1, 2, 3 on the corresponding triangle vertices in order, and put labels 4, 5, 6 on the triangle edges (0,1), (0,2), (1,2), respectively. In hub-major order assign the 3t pendant edges the consecutive labels from 3t+7 through 6t+6. A leaf attached by a pendant edge labeled e gets label 6t+13−e. Leaf labels form the interval [7,3t+6] in reverse order, so the labeling uses every integer in [1,6t+6] exactly once. Every leaf has weight 6t+13.

The sums of the pendant edge labels at successive triangle vertices differ by t², since each block of t labels is shifted by t. The contributions from the triangle vertices and their two incident triangle edges are 10, 12 and 14, respectively. Thus consecutive triangle weights differ by t²+2>0. They differ from their incident leaf weights by the established lower bound. The labeling is admissible and its weights form exactly four classes.

At t=18 the graph has 57 vertices and 57 edges, with weight multiset consisting of 54 copies of 121 and one each of 1261, 1587 and 1913. This gives a connected counterexample, which is also a finite disjoint union with one component. Neither Conjecture 3.2 nor 3.3 is addressed.

[SHARP.md](SHARP.md) strengthens the result to the exact threshold in this family and gives a 12-vertex counterexample.
