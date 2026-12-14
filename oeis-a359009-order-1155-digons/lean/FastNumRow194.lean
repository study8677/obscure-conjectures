import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow194
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof194 : fastRootRowOK 194 cuts194=true := by decide +kernel
theorem derivedNumericRowProof194 : rootRowOK 194 cuts194=true :=
  (fast_root_rows_eq 194 cuts194) ▸ fastNumericRowProof194
def fastNumericRow194 : CheckedRow := ⟨certified194,derivedNumericRowProof194⟩
end Recovery1155
