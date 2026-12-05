# Order 210: exclude the degree-38/39 spectrum

The projector moments split the high vertices into groups;
only a matching on low vertices can connect the groups.
That cut forces a positive Laplacian eigenvalue below one,
contradicting the candidate spectrum.

Run `bash replay.sh` using Python 3. See [proof](PROOF.md)
and [certificate](certificates/VERIFIED.txt). This excludes
one order-210 spectrum, not the whole order.
