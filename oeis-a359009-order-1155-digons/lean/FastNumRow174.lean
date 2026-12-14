import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow174
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof174 : fastRootRowOK 174 cuts174=true := by decide +kernel
theorem derivedNumericRowProof174 : rootRowOK 174 cuts174=true :=
  (fast_root_rows_eq 174 cuts174) ▸ fastNumericRowProof174
def fastNumericRow174 : CheckedRow := ⟨certified174,derivedNumericRowProof174⟩
end Recovery1155
