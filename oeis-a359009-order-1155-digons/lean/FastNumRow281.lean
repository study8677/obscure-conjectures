import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow281
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof281 : fastRootRowOK 281 cuts281=true := by decide +kernel
theorem derivedNumericRowProof281 : rootRowOK 281 cuts281=true :=
  (fast_root_rows_eq 281 cuts281) ▸ fastNumericRowProof281
def fastNumericRow281 : CheckedRow := ⟨certified281,derivedNumericRowProof281⟩
end Recovery1155
