import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow562
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof562 : fastRootRowOK 562 cuts562=true := by decide +kernel
theorem derivedNumericRowProof562 : rootRowOK 562 cuts562=true :=
  (fast_root_rows_eq 562 cuts562) ▸ fastNumericRowProof562
def fastNumericRow562 : CheckedRow := ⟨certified562,derivedNumericRowProof562⟩
end Recovery1155
