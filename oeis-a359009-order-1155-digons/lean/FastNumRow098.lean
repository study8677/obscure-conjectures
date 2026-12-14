import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow098
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof098 : fastRootRowOK 98 cuts098=true := by decide +kernel
theorem derivedNumericRowProof098 : rootRowOK 98 cuts098=true :=
  (fast_root_rows_eq 98 cuts098) ▸ fastNumericRowProof098
def fastNumericRow098 : CheckedRow := ⟨certified098,derivedNumericRowProof098⟩
end Recovery1155
