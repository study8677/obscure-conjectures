import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow331
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof331 : fastRootRowOK 331 cuts331=true := by decide +kernel
theorem derivedNumericRowProof331 : rootRowOK 331 cuts331=true :=
  (fast_root_rows_eq 331 cuts331) ▸ fastNumericRowProof331
def fastNumericRow331 : CheckedRow := ⟨certified331,derivedNumericRowProof331⟩
end Recovery1155
