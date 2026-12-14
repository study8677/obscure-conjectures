import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow550
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof550 : fastRootRowOK 550 cuts550=true := by decide +kernel
theorem derivedNumericRowProof550 : rootRowOK 550 cuts550=true :=
  (fast_root_rows_eq 550 cuts550) ▸ fastNumericRowProof550
def fastNumericRow550 : CheckedRow := ⟨certified550,derivedNumericRowProof550⟩
end Recovery1155
