import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow048
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof048 : fastRootRowOK 48 cuts048=true := by decide +kernel
theorem derivedNumericRowProof048 : rootRowOK 48 cuts048=true :=
  (fast_root_rows_eq 48 cuts048) ▸ fastNumericRowProof048
def fastNumericRow048 : CheckedRow := ⟨certified048,derivedNumericRowProof048⟩
end Recovery1155
