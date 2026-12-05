# 1,481 exact rational certificates in two remaining partitions

This checkpoint contains exact lattice-group certificates for
731 bases in the cut-zero, first-pairing −1 partition and 750 bases
in the cut-one, first-pairing zero partition. The attached records
identify their exact zero-based generator row indices. Neither
partition is claimed fully closed here. The certificates are
over the earlier short-screen supports, so checking them does not
require trusting a later population or capacity mask.

Run `bash replay.sh` from a complete checkout. It regenerates
both partitions, selects exactly the specified short-screen
survivors by original index, and checks every rational certificate
without a numerical solver. Requires C++17, Python 3, zstd, tar,
sha256sum and ordinary shell utilities.
