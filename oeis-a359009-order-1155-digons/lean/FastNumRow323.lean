import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow323
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof323 : fastRootRowOK 323 cuts323=true := by decide +kernel
theorem derivedNumericRowProof323 : rootRowOK 323 cuts323=true :=
  (fast_root_rows_eq 323 cuts323) ▸ fastNumericRowProof323
def fastNumericRow323 : CheckedRow := ⟨certified323,derivedNumericRowProof323⟩
end Recovery1155
