import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow010
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof010 : fastRootRowOK 10 cuts010=true := by decide +kernel
theorem derivedNumericRowProof010 : rootRowOK 10 cuts010=true :=
  (fast_root_rows_eq 10 cuts010) ▸ fastNumericRowProof010
def fastNumericRow010 : CheckedRow := ⟨certified010,derivedNumericRowProof010⟩
end Recovery1155
