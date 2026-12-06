# First exact screen at mixed cut 1976

Use the [1976 upper bound](../2026-12-06-order-294-25-26-cut-1976/PROOF.md), and the already proved [integer lattice and third spectral moment filters](../2026-12-06-order-294-25-26-cut-1984/PROOF.md). This checkpoint reimplements those exact filters using C++ integer arithmetic, keeping the same enumeration order. Floor division is explicit even for negative values in the parity and convex balancing steps, and there is no floating-point arithmetic. The replay reconstructs every residual histogram with the exact margin and weighted-edge bounds.

The 1976 run has 15,787,891 parity/moment histograms; the lattice test leaves 164,840, and the third moment leaves 152,818. A second replay at cut 1978 gives the same 41,809-line ledger as the earlier Python first-stage enumeration; both output fingerprints are recorded. These are intermediate necessary histograms only.
