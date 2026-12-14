import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow321
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof321 : fastRootRowOK 321 cuts321=true := by decide +kernel
theorem derivedNumericRowProof321 : rootRowOK 321 cuts321=true :=
  (fast_root_rows_eq 321 cuts321) ▸ fastNumericRowProof321
def fastNumericRow321 : CheckedRow := ⟨certified321,derivedNumericRowProof321⟩
end Recovery1155
