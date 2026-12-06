# Order 240 excluded

The last order-240 candidate for the [three-positive-root existence question](https://arxiv.org/html/2611.21670v1#S8) has degrees 37/38, positive roots 6,30,40 and 104 highs. This checkpoint excludes it by a complete exact Gram census. It does not solve the unrestricted existence question.

Run `bash replay.sh` with GCC-compatible C++17, Python 3, xz, and standard shell tools. It regenerates the candidate bases and screens, then verifies every certificate using integer arithmetic. No numerical optimizer is needed. The complete order-240 coverage ledger identifies which prior checkpoint handles each of the other rows.
