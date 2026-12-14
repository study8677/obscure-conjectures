import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow265
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof265 : fastRootRowOK 265 cuts265=true := by decide +kernel
theorem derivedNumericRowProof265 : rootRowOK 265 cuts265=true :=
  (fast_root_rows_eq 265 cuts265) ▸ fastNumericRowProof265
def fastNumericRow265 : CheckedRow := ⟨certified265,derivedNumericRowProof265⟩
end Recovery1155
