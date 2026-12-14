import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow236
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof236 : fastRootRowOK 236 cuts236=true := by decide +kernel
theorem derivedNumericRowProof236 : rootRowOK 236 cuts236=true :=
  (fast_root_rows_eq 236 cuts236) ▸ fastNumericRowProof236
def fastNumericRow236 : CheckedRow := ⟨certified236,derivedNumericRowProof236⟩
end Recovery1155
