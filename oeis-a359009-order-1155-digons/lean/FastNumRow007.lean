import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow007
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof007 : fastRootRowOK 7 cuts007=true := by decide +kernel
theorem derivedNumericRowProof007 : rootRowOK 7 cuts007=true :=
  (fast_root_rows_eq 7 cuts007) ▸ fastNumericRowProof007
def fastNumericRow007 : CheckedRow := ⟨certified007,derivedNumericRowProof007⟩
end Recovery1155
