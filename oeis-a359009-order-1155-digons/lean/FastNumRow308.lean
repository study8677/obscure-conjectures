import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow308
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof308 : fastRootRowOK 308 cuts308=true := by decide +kernel
theorem derivedNumericRowProof308 : rootRowOK 308 cuts308=true :=
  (fast_root_rows_eq 308 cuts308) ▸ fastNumericRowProof308
def fastNumericRow308 : CheckedRow := ⟨certified308,derivedNumericRowProof308⟩
end Recovery1155
