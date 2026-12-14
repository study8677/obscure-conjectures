import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow552
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof552 : fastRootRowOK 552 cuts552=true := by decide +kernel
theorem derivedNumericRowProof552 : rootRowOK 552 cuts552=true :=
  (fast_root_rows_eq 552 cuts552) ▸ fastNumericRowProof552
def fastNumericRow552 : CheckedRow := ⟨certified552,derivedNumericRowProof552⟩
end Recovery1155
