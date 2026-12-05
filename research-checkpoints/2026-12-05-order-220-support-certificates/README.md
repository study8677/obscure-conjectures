# Order 220: exact support certificates

See [the proof and its exact scope](PROOF.md). Run `bash replay.sh` with a C++17 compiler and Python 3 to reconstruct the previously screened bases and verify all supplied certificates. The verifier needs no LP solver. Files under `certificates/` are compressed ledgers split into byte parts, with a checked count for each split. A missing certificate does not establish existence: it leaves that basis unexcluded here.

## Replay results

| Basis split | Input | Excluded | Unresolved | DAG nodes |
|---:|---:|---:|---:|---:|
| 0 | 4,211 | 4,211 | 0 | 27,267 |
| 1 | 6,928 | 6,928 | 0 | 29,045 |
| 2 | 6,172 | 6,172 | 0 | 37,753 |
| 3 | 3,475 | 3,475 | 0 | 21,483 |
| 4 | 730 | 730 | 0 | 8,151 |
| Total | 21,516 | 21,516 | 0 | 123,699 |

All bases in the final spectrum are excluded at order 220. Together with the separate exclusions at orders 221–223 and the earlier finite scans, this raises the order bound to 224 for the stated three-eigenvalue problem. The unbounded existence question remains open.
