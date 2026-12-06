# Why the audit uses separate source roots

The theorem build must compile each original source without extra imports, with warnings treated as errors. The declaration audit must elaborate the actual source together with the audit command. If the audit process changes only the output path, but reads the original file relative to the candidate project, it never runs the appended audit command. Conversely, injecting an extra import into the only build step could make implicit missing imports go unnoticed.

The isolated driver writes verbatim files to an isolated build root and audits instrumented files in a separate root, with imports resolved to the exact built modules. The instrumented copy only adds Lean's audit machinery, not a dependency of the original build. When the audit command runs, it visits all local declarations (including generated ones) and traverses their axiom dependencies. Any local axiom or any dependency outside the standard allowlist is rejected.

A separate ordinary-declaration fixture also passed with the earlier driver: its audit argument was already the absolute path of the instrumented copy. This checkpoint therefore does not show that the earlier driver skipped its audit; the change makes both roots explicit and tests the distinction.

The three regression fixtures exercise the same driver and check distinct outcomes: an ordinary source both compiles and reports a declaration audit; a source missing its Lean import fails during the verbatim build; and a syntactically valid source with a deliberately invalid local axiom compiles but is rejected by the instrumented audit. These synthetic fixtures are not counted as project declarations or theorem evidence.

The [OEIS primary source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A401/A401089.seq) still shows revision 32 and describes the four formulas as a conjecture. This is a verification-tooling checkpoint for that work, not the theorem candidate or permission to release it. The clean full-project rerun and independent review remain separate gates.
