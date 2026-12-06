# Refining the projection test for the two remaining q=0 histograms

After the [transport replay](../2026-12-06-order-294-25-26-cut-1960-transport/PROOF.md), only two q=0 histograms survive. Both have g=48 and low mixed degree distribution supported on {7,9,11,13}, with respective populations (8,12,90,62) and (8,13,88,63). Their four high-component layouts are listed in the [first screen](../2026-12-06-order-294-25-26-cut-1960-first/PROOF.md).

Apply the [projection template](../2026-12-06-order-294-25-26-cut-1960-projection/PROOF.md) without summing the high neighbor counts across components of the same type. Now take one uniform sum vector per individual component, and test all coefficient sign patterns in {-1,0,1} with support size at most three, modulo negation. The tuple variables meet the actual h-bin populations and the mixed-degree totals on each individual component. The frame bound is unchanged: the high contribution for a signed sum of component sums is ∑m_iλ_i²c_i², the norm squared is ∑m_iλ_i c_i², and the constant contribution squared is 28(∑m_i c_i)²/294. This produces exact integer inequalities for the first and second moments of the low neighbor profiles.

The program checks nonnegative inequality multipliers and column sums for a strictly negative combined right-hand side separately for each layout and each histogram. All eight integer certificates pass.
