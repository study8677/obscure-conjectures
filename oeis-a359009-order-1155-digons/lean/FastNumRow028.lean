import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow028
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof028 : fastRootRowOK 28 cuts028=true := by decide +kernel
theorem derivedNumericRowProof028 : rootRowOK 28 cuts028=true :=
  (fast_root_rows_eq 28 cuts028) ▸ fastNumericRowProof028
def fastNumericRow028 : CheckedRow := ⟨certified028,derivedNumericRowProof028⟩
end Recovery1155
