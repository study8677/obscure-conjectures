import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow195
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof195 : fastRootRowOK 195 cuts195=true := by decide +kernel
theorem derivedNumericRowProof195 : rootRowOK 195 cuts195=true :=
  (fast_root_rows_eq 195 cuts195) ▸ fastNumericRowProof195
def fastNumericRow195 : CheckedRow := ⟨certified195,derivedNumericRowProof195⟩
end Recovery1155
