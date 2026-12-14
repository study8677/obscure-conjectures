import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow537
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof537 : fastRootRowOK 537 cuts537=true := by decide +kernel
theorem derivedNumericRowProof537 : rootRowOK 537 cuts537=true :=
  (fast_root_rows_eq 537 cuts537) ▸ fastNumericRowProof537
def fastNumericRow537 : CheckedRow := ⟨certified537,derivedNumericRowProof537⟩
end Recovery1155
