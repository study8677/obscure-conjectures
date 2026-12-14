import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow487
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof487 : fastRootRowOK 487 cuts487=true := by decide +kernel
theorem derivedNumericRowProof487 : rootRowOK 487 cuts487=true :=
  (fast_root_rows_eq 487 cuts487) ▸ fastNumericRowProof487
def fastNumericRow487 : CheckedRow := ⟨certified487,derivedNumericRowProof487⟩
end Recovery1155
