import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow076
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof076 : fastRootRowOK 76 cuts076=true := by decide +kernel
theorem derivedNumericRowProof076 : rootRowOK 76 cuts076=true :=
  (fast_root_rows_eq 76 cuts076) ▸ fastNumericRowProof076
def fastNumericRow076 : CheckedRow := ⟨certified076,derivedNumericRowProof076⟩
end Recovery1155
