import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow232
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof232 : fastRootRowOK 232 cuts232=true := by decide +kernel
theorem derivedNumericRowProof232 : rootRowOK 232 cuts232=true :=
  (fast_root_rows_eq 232 cuts232) ▸ fastNumericRowProof232
def fastNumericRow232 : CheckedRow := ⟨certified232,derivedNumericRowProof232⟩
end Recovery1155
