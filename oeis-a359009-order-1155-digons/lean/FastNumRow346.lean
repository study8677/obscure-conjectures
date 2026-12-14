import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow346
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof346 : fastRootRowOK 346 cuts346=true := by decide +kernel
theorem derivedNumericRowProof346 : rootRowOK 346 cuts346=true :=
  (fast_root_rows_eq 346 cuts346) ▸ fastNumericRowProof346
def fastNumericRow346 : CheckedRow := ⟨certified346,derivedNumericRowProof346⟩
end Recovery1155
