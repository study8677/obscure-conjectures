import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow463
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof463 : fastRootRowOK 463 cuts463=true := by decide +kernel
theorem derivedNumericRowProof463 : rootRowOK 463 cuts463=true :=
  (fast_root_rows_eq 463 cuts463) ▸ fastNumericRowProof463
def fastNumericRow463 : CheckedRow := ⟨certified463,derivedNumericRowProof463⟩
end Recovery1155
