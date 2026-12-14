import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow027
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof027 : fastRootRowOK 27 cuts027=true := by decide +kernel
theorem derivedNumericRowProof027 : rootRowOK 27 cuts027=true :=
  (fast_root_rows_eq 27 cuts027) ▸ fastNumericRowProof027
def fastNumericRow027 : CheckedRow := ⟨certified027,derivedNumericRowProof027⟩
end Recovery1155
