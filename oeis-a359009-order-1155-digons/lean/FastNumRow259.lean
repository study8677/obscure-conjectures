import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow259
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof259 : fastRootRowOK 259 cuts259=true := by decide +kernel
theorem derivedNumericRowProof259 : rootRowOK 259 cuts259=true :=
  (fast_root_rows_eq 259 cuts259) ▸ fastNumericRowProof259
def fastNumericRow259 : CheckedRow := ⟨certified259,derivedNumericRowProof259⟩
end Recovery1155
