import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow144
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof144 : fastRootRowOK 144 cuts144=true := by decide +kernel
theorem derivedNumericRowProof144 : rootRowOK 144 cuts144=true :=
  (fast_root_rows_eq 144 cuts144) ▸ fastNumericRowProof144
def fastNumericRow144 : CheckedRow := ⟨certified144,derivedNumericRowProof144⟩
end Recovery1155
