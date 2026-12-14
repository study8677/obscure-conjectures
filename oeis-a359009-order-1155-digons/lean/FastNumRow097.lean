import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow097
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof097 : fastRootRowOK 97 cuts097=true := by decide +kernel
theorem derivedNumericRowProof097 : rootRowOK 97 cuts097=true :=
  (fast_root_rows_eq 97 cuts097) ▸ fastNumericRowProof097
def fastNumericRow097 : CheckedRow := ⟨certified097,derivedNumericRowProof097⟩
end Recovery1155
