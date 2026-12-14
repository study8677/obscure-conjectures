import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow145
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof145 : fastRootRowOK 145 cuts145=true := by decide +kernel
theorem derivedNumericRowProof145 : rootRowOK 145 cuts145=true :=
  (fast_root_rows_eq 145 cuts145) ▸ fastNumericRowProof145
def fastNumericRow145 : CheckedRow := ⟨certified145,derivedNumericRowProof145⟩
end Recovery1155
