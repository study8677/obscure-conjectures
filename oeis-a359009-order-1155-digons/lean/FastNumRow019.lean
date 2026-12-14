import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow019
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof019 : fastRootRowOK 19 cuts019=true := by decide +kernel
theorem derivedNumericRowProof019 : rootRowOK 19 cuts019=true :=
  (fast_root_rows_eq 19 cuts019) ▸ fastNumericRowProof019
def fastNumericRow019 : CheckedRow := ⟨certified019,derivedNumericRowProof019⟩
end Recovery1155
