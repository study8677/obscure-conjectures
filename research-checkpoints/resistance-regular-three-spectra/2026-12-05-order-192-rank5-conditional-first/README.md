# Rank five: conditional short-dual pass on the first partition

The [first checkpoint](../2026-12-05-order-192-rank5-short-first)
generated 703,901 bases for the single partition cut=1,
first pairing −5. Exact directional caps retain 695,410,
and the first short-dual pass excludes 633,590. The conditional
short-dual test here excludes another 47,145 of the subsequent
61,820, leaving 14,675 in this particular partition. The full
multiplicity-five spectrum remains open.

Run `bash replay.sh` from a complete repository checkout. It
regenerates the basis and cap output, replays the first pass,
selects exactly its KEEP rows in order, then checks every
decision of this second pass against the compressed ledger.
Requirements are C++17, Python 3, zstd, tar and sha256sum;
no numerical solver is used.

The [conditional 61/60 theorem](../2026-12-05-order-192-dual-cutoff-one)
is applied within each maximal integral covering group.
An integral dual direction with norm squared below 61/60
is used only when neither sign of two occurs on any low
profile of positive capacity in that group, or on a
mandatory low row. The integer group enumeration and
capacity logic otherwise match the first checkpoint.
