import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow380
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof380 : fastRootRowOK 380 cuts380=true := by decide +kernel
theorem derivedNumericRowProof380 : rootRowOK 380 cuts380=true :=
  (fast_root_rows_eq 380 cuts380) ▸ fastNumericRowProof380
def fastNumericRow380 : CheckedRow := ⟨certified380,derivedNumericRowProof380⟩
end Recovery1155
