import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow324
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof324 : fastRootRowOK 324 cuts324=true := by decide +kernel
theorem derivedNumericRowProof324 : rootRowOK 324 cuts324=true :=
  (fast_root_rows_eq 324 cuts324) ▸ fastNumericRowProof324
def fastNumericRow324 : CheckedRow := ⟨certified324,derivedNumericRowProof324⟩
end Recovery1155
