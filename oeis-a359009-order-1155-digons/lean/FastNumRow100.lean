import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow100
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof100 : fastRootRowOK 100 cuts100=true := by decide +kernel
theorem derivedNumericRowProof100 : rootRowOK 100 cuts100=true :=
  (fast_root_rows_eq 100 cuts100) ▸ fastNumericRowProof100
def fastNumericRow100 : CheckedRow := ⟨certified100,derivedNumericRowProof100⟩
end Recovery1155
