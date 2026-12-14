import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow509
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof509 : fastRootRowOK 509 cuts509=true := by decide +kernel
theorem derivedNumericRowProof509 : rootRowOK 509 cuts509=true :=
  (fast_root_rows_eq 509 cuts509) ▸ fastNumericRowProof509
def fastNumericRow509 : CheckedRow := ⟨certified509,derivedNumericRowProof509⟩
end Recovery1155
