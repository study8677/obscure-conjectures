import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow260
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof260 : fastRootRowOK 260 cuts260=true := by decide +kernel
theorem derivedNumericRowProof260 : rootRowOK 260 cuts260=true :=
  (fast_root_rows_eq 260 cuts260) ▸ fastNumericRowProof260
def fastNumericRow260 : CheckedRow := ⟨certified260,derivedNumericRowProof260⟩
end Recovery1155
