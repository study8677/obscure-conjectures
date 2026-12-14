import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow214
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof214 : fastRootRowOK 214 cuts214=true := by decide +kernel
theorem derivedNumericRowProof214 : rootRowOK 214 cuts214=true :=
  (fast_root_rows_eq 214 cuts214) ▸ fastNumericRowProof214
def fastNumericRow214 : CheckedRow := ⟨certified214,derivedNumericRowProof214⟩
end Recovery1155
