import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow035
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof035 : fastRootRowOK 35 cuts035=true := by decide +kernel
theorem derivedNumericRowProof035 : rootRowOK 35 cuts035=true :=
  (fast_root_rows_eq 35 cuts035) ▸ fastNumericRowProof035
def fastNumericRow035 : CheckedRow := ⟨certified035,derivedNumericRowProof035⟩
end Recovery1155
