import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow150
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof150 : fastRootRowOK 150 cuts150=true := by decide +kernel
theorem derivedNumericRowProof150 : rootRowOK 150 cuts150=true :=
  (fast_root_rows_eq 150 cuts150) ▸ fastNumericRowProof150
def fastNumericRow150 : CheckedRow := ⟨certified150,derivedNumericRowProof150⟩
end Recovery1155
