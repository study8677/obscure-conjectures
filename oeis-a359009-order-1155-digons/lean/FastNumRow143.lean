import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow143
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof143 : fastRootRowOK 143 cuts143=true := by decide +kernel
theorem derivedNumericRowProof143 : rootRowOK 143 cuts143=true :=
  (fast_root_rows_eq 143 cuts143) ▸ fastNumericRowProof143
def fastNumericRow143 : CheckedRow := ⟨certified143,derivedNumericRowProof143⟩
end Recovery1155
