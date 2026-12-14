import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow307
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof307 : fastRootRowOK 307 cuts307=true := by decide +kernel
theorem derivedNumericRowProof307 : rootRowOK 307 cuts307=true :=
  (fast_root_rows_eq 307 cuts307) ▸ fastNumericRowProof307
def fastNumericRow307 : CheckedRow := ⟨certified307,derivedNumericRowProof307⟩
end Recovery1155
