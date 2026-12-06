# Order 300, degree 37/38: no weight-12 host in H80

Conditional progress on [arXiv:2611.21670v1, §8](https://arxiv.org/abs/2611.21670v1). The H80 case, the spectrum and the full question are not yet resolved.

Run `bash replay.sh verify` with Python 3. The exact rational checker enumerates the allowed local gauge grade and hit-count patterns on two, three and four weight-12 hosts, checks the numeric bounds and pair tests used in [the proof](PROOF.md), and filters the provided previous roster to match the [certificate](certificates/certificate.json). It does not derive the codegree identities or prior roster from the source paper.
