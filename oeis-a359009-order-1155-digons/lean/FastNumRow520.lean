import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow520
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof520 : fastRootRowOK 520 cuts520=true := by decide +kernel
theorem derivedNumericRowProof520 : rootRowOK 520 cuts520=true :=
  (fast_root_rows_eq 520 cuts520) ▸ fastNumericRowProof520
def fastNumericRow520 : CheckedRow := ⟨certified520,derivedNumericRowProof520⟩
end Recovery1155
