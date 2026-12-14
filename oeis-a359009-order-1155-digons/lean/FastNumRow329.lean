import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow329
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof329 : fastRootRowOK 329 cuts329=true := by decide +kernel
theorem derivedNumericRowProof329 : rootRowOK 329 cuts329=true :=
  (fast_root_rows_eq 329 cuts329) ▸ fastNumericRowProof329
def fastNumericRow329 : CheckedRow := ⟨certified329,derivedNumericRowProof329⟩
end Recovery1155
