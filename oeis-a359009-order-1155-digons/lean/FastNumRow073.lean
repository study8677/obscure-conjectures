import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow073
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof073 : fastRootRowOK 73 cuts073=true := by decide +kernel
theorem derivedNumericRowProof073 : rootRowOK 73 cuts073=true :=
  (fast_root_rows_eq 73 cuts073) ▸ fastNumericRowProof073
def fastNumericRow073 : CheckedRow := ⟨certified073,derivedNumericRowProof073⟩
end Recovery1155
