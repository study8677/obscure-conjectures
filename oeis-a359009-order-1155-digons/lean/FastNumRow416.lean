import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow416
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof416 : fastRootRowOK 416 cuts416=true := by decide +kernel
theorem derivedNumericRowProof416 : rootRowOK 416 cuts416=true :=
  (fast_root_rows_eq 416 cuts416) ▸ fastNumericRowProof416
def fastNumericRow416 : CheckedRow := ⟨certified416,derivedNumericRowProof416⟩
end Recovery1155
