# Independent finite checks

Run bash scripts/verify_fixtures.sh. It checks SHA-256 digests and independently regenerates the reported integer/rational results.

- budget.txt: 64 integer site budgets and the unique all-pair rank-seven budget.
- upper.txt: 36 rational configurations/scales and 14,211 exact unordered-pair tests of the upper construction.
- final_labels.txt: 11 closing height/group/guard triples, each with h=q+7. It applies the proved exclusions as inputs; it does not establish those exclusions.
- saturated-guard-routes.json: dimension and label checks for 676 candidate supports across 24 arities and five distinct macro/guard counts. These are not checks of analytic compactness or retuning.

Lean supplies the all-parameter reasoning; these fixtures do not replace it.
