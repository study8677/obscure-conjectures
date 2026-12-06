# Two restrictions on bipartite bases in the 45/46 least-root-four spectrum

Use the [bipartite mode table](../2026-12-06-order-320-45-46-a4-bipartite-mode-table/PROOF.md) for the order-320 degree-45/46 row with roots 4, 40, 48. An edge is encoded by its sorted base degrees \((A,B)\) and mixed degree \(k=48-A-B\). The table has only \((A,B)=(6,6)\) when an endpoint has weight six, and only \((5,7),(5,11)\) when one has weight five.

An edge of endpoint sum twelve represents a high of induced high degree ten, with mixed degree 36. As in the [alias argument](../2026-12-06-order-320-45-46-a4-ordinary-reductions/PROOF.md), its class of equal \(P\)-vectors in its high component has at least seven highs, and a nonclique equality class has size at most six. A clique on at least four edges of a simple line graph consists of all edges incident to the same host, or a subset thereof. At a \((6,6)\) edge neither endpoint could supply seven edges, so no weight-six host occurs.

## A restriction at weight-five smaller hosts

At a \((5,7)\) edge the equality class has size at least seven, hence it is exactly the seven-edge star at the weight-seven endpoint. All its high \(P\)-vectors coincide. The four high neighbors at the weight-five endpoint are outside that equality class. The mixed degree 36 uses at least \(36\cdot3=108\) of the high's total projector-deficit budget 112, leaving four. Each of the four outside neighbors costs at least one, so all cross projector pairings are exactly 27 and every mixed projector pairing at this high is 25.

A degree-five host that meets a degree-seven host must in fact have at least two weight-eleven neighbors. To prove this, suppose four or more of its five edges go to weight-seven hosts. Its five high vectors then have \(P\)-Gram \(G=I+27J_{\rm all}\): each diagonal is 28, and in every pair at least one edge from the five meets a weight-seven host, which forces pairing 27. Since \(G\) has rank five, these vectors span the full projector space. A low adjacent to the first such high has its first pairing 25. Each of its other pairings is integral, at most 25 by Cauchy from norm squares 24 and 28, and at least 19 since the squared norm between the corresponding two high \(P\)-vectors is two. Its own norm condition would therefore be
\[
136\sum_i x_i^2-27\Bigl(\sum_i x_i\Bigr)^2=136\cdot24,\qquad
x_1=25,\quad 19\le x_2,x_3,x_4,x_5\le25 ,
\]
obtained by inverting \(I+27J_{\rm all}\). The exact finite check finds no such vector. But mixed degree 36 gives such a low, a contradiction. Thus the conclusion holds.

## No component with all smaller hosts of weight five

If the small part consists entirely of weight-five vertices, then the other part has only weights seven and eleven. Let their counts be \(a,b\). We have \(a+b\ge5\), and the high count \(m=7a+11b\) is a positive multiple of five and at most 60. The exact counts leave only \((a,b,m)=(0,5,55),(4,2,50),(5,0,35),(7,1,60)\). The cases with \(m=55,50\) would leave five or ten highs outside this component, which cannot form another component of minimum induced high degree ten. In the other two cases there is a degree-seven host but fewer than two degree-eleven hosts, contrary to the local restriction just proved. This excludes every component whose smaller hosts all have weight five. Components mixing lower weights, E7, and the full spectrum remain open.
