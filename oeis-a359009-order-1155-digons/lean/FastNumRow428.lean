import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow428
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof428 : fastRootRowOK 428 cuts428=true := by decide +kernel
theorem derivedNumericRowProof428 : rootRowOK 428 cuts428=true :=
  (fast_root_rows_eq 428 cuts428) ▸ fastNumericRowProof428
def fastNumericRow428 : CheckedRow := ⟨certified428,derivedNumericRowProof428⟩
end Recovery1155
