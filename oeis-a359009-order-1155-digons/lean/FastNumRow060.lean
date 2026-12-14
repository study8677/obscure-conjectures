import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow060
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof060 : fastRootRowOK 60 cuts060=true := by decide +kernel
theorem derivedNumericRowProof060 : rootRowOK 60 cuts060=true :=
  (fast_root_rows_eq 60 cuts060) ▸ fastNumericRowProof060
def fastNumericRow060 : CheckedRow := ⟨certified060,derivedNumericRowProof060⟩
end Recovery1155
