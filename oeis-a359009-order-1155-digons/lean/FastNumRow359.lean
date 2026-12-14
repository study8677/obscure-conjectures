import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow359
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof359 : fastRootRowOK 359 cuts359=true := by decide +kernel
theorem derivedNumericRowProof359 : rootRowOK 359 cuts359=true :=
  (fast_root_rows_eq 359 cuts359) ▸ fastNumericRowProof359
def fastNumericRow359 : CheckedRow := ⟨certified359,derivedNumericRowProof359⟩
end Recovery1155
