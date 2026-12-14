import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow164
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof164 : fastRootRowOK 164 cuts164=true := by decide +kernel
theorem derivedNumericRowProof164 : rootRowOK 164 cuts164=true :=
  (fast_root_rows_eq 164 cuts164) ▸ fastNumericRowProof164
def fastNumericRow164 : CheckedRow := ⟨certified164,derivedNumericRowProof164⟩
end Recovery1155
