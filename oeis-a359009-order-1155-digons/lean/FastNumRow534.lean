import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow534
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof534 : fastRootRowOK 534 cuts534=true := by decide +kernel
theorem derivedNumericRowProof534 : rootRowOK 534 cuts534=true :=
  (fast_root_rows_eq 534 cuts534) ▸ fastNumericRowProof534
def fastNumericRow534 : CheckedRow := ⟨certified534,derivedNumericRowProof534⟩
end Recovery1155
