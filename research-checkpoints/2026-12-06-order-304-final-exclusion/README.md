# Order 304 excluded

The final 35/36 candidate is impossible: every ordinary marked neighborhood forced by the mixed cut violates an exact mask-capacity system. Together with the separate exclusion of order 305, the consecutive minimum is now at least 306. This is not a general resolution of [arXiv:2611.21670v1, §8](https://arxiv.org/abs/2611.21670v1).

Run `bash replay.sh verify` with Python 3. It regenerates the 526 systems and exactly checks the supplied [integer witnesses](certificates/witnesses.jsonl). No linear-programming solver is needed for replay. See [the proof](PROOF.md).
