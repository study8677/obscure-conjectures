import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow124
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof124 : fastRootRowOK 124 cuts124=true := by decide +kernel
theorem derivedNumericRowProof124 : rootRowOK 124 cuts124=true :=
  (fast_root_rows_eq 124 cuts124) ▸ fastNumericRowProof124
def fastNumericRow124 : CheckedRow := ⟨certified124,derivedNumericRowProof124⟩
end Recovery1155
