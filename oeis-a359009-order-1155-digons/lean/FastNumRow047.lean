import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow047
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof047 : fastRootRowOK 47 cuts047=true := by decide +kernel
theorem derivedNumericRowProof047 : rootRowOK 47 cuts047=true :=
  (fast_root_rows_eq 47 cuts047) ▸ fastNumericRowProof047
def fastNumericRow047 : CheckedRow := ⟨certified047,derivedNumericRowProof047⟩
end Recovery1155
