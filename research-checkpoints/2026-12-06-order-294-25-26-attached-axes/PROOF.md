# Components with attachments have at most twelve coordinate axes

Use the [minimum mixed-degree result](../2026-12-06-order-294-25-26-minimum-mixed/PROOF.md) and the [weight 17–18 exclusion](../2026-12-06-order-294-25-26-no-17-18/PROOF.md), with their original spectrum and Gram conventions.

At any attachment pair belonging to a host of weight J, each opposite root has k=28−J mixed edges and the two already share J−2 highs. Their codegree cap 16 leaves at most 18−J coactive lows, strictly less than k. Pick a low that selects one member but not the other. Its half-integral center coordinate then propagates along all the component's ordinary base edges and to all attachment coordinates: every pairing is an integer, and an ordinary edge has coefficients ±1 on the two endpoints. Every coordinate used by this component is therefore half-integral and noninteger in this low's root vector. Its squared norm is three, so the component uses at most twelve axes.

## A weight-16 host cannot have both ordinary edges and attachments

Let p count its attachment pairs, with 1≤p≤7. It has 16−2p distinct ordinary ports. At each port the opposite host has weight A=2, because k=12−A is even and at least ten. The known axes already number 1+p+(16−2p)=17−p, giving p≥5 by the preceding bound.

A weight-two port has exactly one additional ordinary edge, since it cannot carry attachments. This cannot go to any of the other weight-two ports: their ordinary edge would have k=24, above the upper bound 20. Nor can it repeat the original edge, or go to a coordinate already occupied by an attachment pair. Thus it must go to a new ordinary host, which must have weight at least six because 28−2−A≤20.

For p=5 there are no new axes. For p=6 there is just one new axis, which can receive only the four original ports and has no available further axis for attachments or ordinary edges. Its weight is then at most four. For p=7 there are two new axes and two original ports. An extra host can receive at most the two original ports; the other extra axis contributes at most two more to its weight (an attachment pair or a single ordinary edge). This gives at most four again. In both upper bounds a connection to the original weight-16 host is impossible, since it would already be among the counted original ports. Consequently a weight-16 host is either entirely ordinary or consists solely of eight attached pairs.
