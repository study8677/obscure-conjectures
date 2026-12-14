import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow148
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof148 : fastRootRowOK 148 cuts148=true := by decide +kernel
theorem derivedNumericRowProof148 : rootRowOK 148 cuts148=true :=
  (fast_root_rows_eq 148 cuts148) ▸ fastNumericRowProof148
def fastNumericRow148 : CheckedRow := ⟨certified148,derivedNumericRowProof148⟩
end Recovery1155
