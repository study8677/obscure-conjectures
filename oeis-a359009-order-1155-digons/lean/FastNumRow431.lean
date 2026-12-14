import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow431
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof431 : fastRootRowOK 431 cuts431=true := by decide +kernel
theorem derivedNumericRowProof431 : rootRowOK 431 cuts431=true :=
  (fast_root_rows_eq 431 cuts431) ▸ fastNumericRowProof431
def fastNumericRow431 : CheckedRow := ⟨certified431,derivedNumericRowProof431⟩
end Recovery1155
