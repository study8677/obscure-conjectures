import Std

theorem reducedCap (m : Nat) (h : m ≤ 22)
    (h17 : m ≠ 17) (h18 : m ≠ 18) (h19 : m ≠ 19) (h20 : m ≠ 20) (h21 : m ≠ 21) (h22 : m ≠ 22) :
    m ≤ 16 := by omega

theorem replayCount : (7914655 : Nat)+1909593+348705+49210+5495+462+22=10228142 := by decide

#print axioms reducedCap
#print axioms replayCount
