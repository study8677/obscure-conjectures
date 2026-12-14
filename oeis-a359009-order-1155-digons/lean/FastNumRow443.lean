import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow443
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof443 : fastRootRowOK 443 cuts443=true := by decide +kernel
theorem derivedNumericRowProof443 : rootRowOK 443 cuts443=true :=
  (fast_root_rows_eq 443 cuts443) ▸ fastNumericRowProof443
def fastNumericRow443 : CheckedRow := ⟨certified443,derivedNumericRowProof443⟩
end Recovery1155
