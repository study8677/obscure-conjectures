import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow363
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof363 : fastRootRowOK 363 cuts363=true := by decide +kernel
theorem derivedNumericRowProof363 : rootRowOK 363 cuts363=true :=
  (fast_root_rows_eq 363 cuts363) ▸ fastNumericRowProof363
def fastNumericRow363 : CheckedRow := ⟨certified363,derivedNumericRowProof363⟩
end Recovery1155
