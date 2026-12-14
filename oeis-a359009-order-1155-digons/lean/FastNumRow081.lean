import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow081
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof081 : fastRootRowOK 81 cuts081=true := by decide +kernel
theorem derivedNumericRowProof081 : rootRowOK 81 cuts081=true :=
  (fast_root_rows_eq 81 cuts081) ▸ fastNumericRowProof081
def fastNumericRow081 : CheckedRow := ⟨certified081,derivedNumericRowProof081⟩
end Recovery1155
