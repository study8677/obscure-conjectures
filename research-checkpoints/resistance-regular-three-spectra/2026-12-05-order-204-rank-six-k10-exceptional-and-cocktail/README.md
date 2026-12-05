# Order 204: no exceptional component can host a ten-low-neighbor vertex

For the remaining degree-21/22 spectrum, a high vertex with exactly
ten low neighbors must lie in a generalized-line component. This replay
closes the previously outstanding norm-two E8 case: all 641 eligible
high-neighborhood orbits are exhausted, with no valid local configuration.
It does not exclude all generalized-line components or settle order 204.

Run `bash replay.sh` with Python 3 and a C++17 compiler (the exhaustive
replay can take several minutes). See [proof](PROOF.md) and
[certificate](certificates/EXCEPTIONAL.txt).

The package also excludes the pure fourteen-vertex cocktail-party
component, using its twenty balanced sign words and a 25-versus-15
triangle-count contradiction. Ordinary edges in generalized-line
components are not all covered.
