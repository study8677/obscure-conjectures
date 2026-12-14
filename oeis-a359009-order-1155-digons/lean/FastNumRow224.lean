import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow224
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof224 : fastRootRowOK 224 cuts224=true := by decide +kernel
theorem derivedNumericRowProof224 : rootRowOK 224 cuts224=true :=
  (fast_root_rows_eq 224 cuts224) ▸ fastNumericRowProof224
def fastNumericRow224 : CheckedRow := ⟨certified224,derivedNumericRowProof224⟩
end Recovery1155
