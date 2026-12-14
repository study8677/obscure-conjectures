import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow390
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof390 : fastRootRowOK 390 cuts390=true := by decide +kernel
theorem derivedNumericRowProof390 : rootRowOK 390 cuts390=true :=
  (fast_root_rows_eq 390 cuts390) ▸ fastNumericRowProof390
def fastNumericRow390 : CheckedRow := ⟨certified390,derivedNumericRowProof390⟩
end Recovery1155
