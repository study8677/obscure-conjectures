import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow258
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof258 : fastRootRowOK 258 cuts258=true := by decide +kernel
theorem derivedNumericRowProof258 : rootRowOK 258 cuts258=true :=
  (fast_root_rows_eq 258 cuts258) ▸ fastNumericRowProof258
def fastNumericRow258 : CheckedRow := ⟨certified258,derivedNumericRowProof258⟩
end Recovery1155
