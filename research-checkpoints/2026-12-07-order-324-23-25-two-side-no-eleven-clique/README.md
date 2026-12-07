# Order 324, degree 23/25: two-side local clique cut

The [prior exact packing](../2026-12-07-order-324-23-25-two-side-coexistence) leaves 308 profiles with a two-site smaller side. Of these, 240 pass the sharpened local degree caps for at least one shape, and 231 pass the ensuing certified orbit exclusions. The remaining profiles are not known to be realizable.

Run `python3 -BS scripts/check.py` here using Python 3.10+ and a C++17 compiler available as `g++`. The checker replays the input, exhausts degree shapes and checks 29 exact dual certificates. It needs no floating-point solver. See [PROOF.md](PROOF.md).
