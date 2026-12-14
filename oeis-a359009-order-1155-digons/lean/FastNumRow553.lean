import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow553
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof553 : fastRootRowOK 553 cuts553=true := by decide +kernel
theorem derivedNumericRowProof553 : rootRowOK 553 cuts553=true :=
  (fast_root_rows_eq 553 cuts553) ▸ fastNumericRowProof553
def fastNumericRow553 : CheckedRow := ⟨certified553,derivedNumericRowProof553⟩
end Recovery1155
