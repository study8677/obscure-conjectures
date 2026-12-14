import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow139
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof139 : fastRootRowOK 139 cuts139=true := by decide +kernel
theorem derivedNumericRowProof139 : rootRowOK 139 cuts139=true :=
  (fast_root_rows_eq 139 cuts139) ▸ fastNumericRowProof139
def fastNumericRow139 : CheckedRow := ⟨certified139,derivedNumericRowProof139⟩
end Recovery1155
