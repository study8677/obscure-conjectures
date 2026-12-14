import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow072
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof072 : fastRootRowOK 72 cuts072=true := by decide +kernel
theorem derivedNumericRowProof072 : rootRowOK 72 cuts072=true :=
  (fast_root_rows_eq 72 cuts072) ▸ fastNumericRowProof072
def fastNumericRow072 : CheckedRow := ⟨certified072,derivedNumericRowProof072⟩
end Recovery1155
