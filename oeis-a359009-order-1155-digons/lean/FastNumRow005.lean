import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow005
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof005 : fastRootRowOK 5 cuts005=true := by decide +kernel
theorem derivedNumericRowProof005 : rootRowOK 5 cuts005=true :=
  (fast_root_rows_eq 5 cuts005) ▸ fastNumericRowProof005
def fastNumericRow005 : CheckedRow := ⟨certified005,derivedNumericRowProof005⟩
end Recovery1155
