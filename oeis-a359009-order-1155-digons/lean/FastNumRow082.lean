import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow082
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof082 : fastRootRowOK 82 cuts082=true := by decide +kernel
theorem derivedNumericRowProof082 : rootRowOK 82 cuts082=true :=
  (fast_root_rows_eq 82 cuts082) ▸ fastNumericRowProof082
def fastNumericRow082 : CheckedRow := ⟨certified082,derivedNumericRowProof082⟩
end Recovery1155
