import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow156
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof156 : fastRootRowOK 156 cuts156=true := by decide +kernel
theorem derivedNumericRowProof156 : rootRowOK 156 cuts156=true :=
  (fast_root_rows_eq 156 cuts156) ▸ fastNumericRowProof156
def fastNumericRow156 : CheckedRow := ⟨certified156,derivedNumericRowProof156⟩
end Recovery1155
