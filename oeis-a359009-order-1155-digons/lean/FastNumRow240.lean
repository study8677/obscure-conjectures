import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow240
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof240 : fastRootRowOK 240 cuts240=true := by decide +kernel
theorem derivedNumericRowProof240 : rootRowOK 240 cuts240=true :=
  (fast_root_rows_eq 240 cuts240) ▸ fastNumericRowProof240
def fastNumericRow240 : CheckedRow := ⟨certified240,derivedNumericRowProof240⟩
end Recovery1155
