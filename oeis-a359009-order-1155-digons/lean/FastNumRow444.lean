import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow444
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof444 : fastRootRowOK 444 cuts444=true := by decide +kernel
theorem derivedNumericRowProof444 : rootRowOK 444 cuts444=true :=
  (fast_root_rows_eq 444 cuts444) ▸ fastNumericRowProof444
def fastNumericRow444 : CheckedRow := ⟨certified444,derivedNumericRowProof444⟩
end Recovery1155
