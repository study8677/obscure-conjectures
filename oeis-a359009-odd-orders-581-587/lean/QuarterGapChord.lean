import QuarterGap

namespace GeneralOddShell.QuarterGapPilot
open A359AllOrder GeneralOddShell

theorem reverseChordDiff {n : Nat} (a b : Fin n) (ne : a≠b) :
    (finChordDiff a b).val=n-(finChordDiff b a).val := by
  have ha := a.isLt
  have hb := b.isLt
  have hab : a.val≠b.val := fun r=>ne (Fin.ext r)
  unfold finChordDiff
  dsimp only
  by_cases h : a.val<b.val
  · have E : b.val+n-a.val=(b.val-a.val)+n := by omega
    rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : b.val-a.val<n)]
    rw [Nat.mod_eq_of_lt (by omega : a.val+n-b.val<n)]
    omega
  · have E : a.val+n-b.val=(a.val-b.val)+n := by omega
    rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a.val-b.val<n)]
    rw [Nat.mod_eq_of_lt (by omega : b.val+n-a.val<n)]
    omega

theorem shortChordOmissions {n : Nat} (P : Polygon n) (a b : Fin n) (ne : a≠b)
    (d : Nat) (hd : (finChordDiff b a).val=d) (hs : 2*d<n) :
    (P.dualPhaseOmissions a b).1%n=2*d ∧ (P.dualPhaseOmissions a b).2%n=n-2*d := by
  have hrev := reverseChordDiff a b ne
  rw [hd] at hrev
  unfold Polygon.dualPhaseOmissions
  dsimp only
  rw [hd,hrev,Nat.mod_eq_of_lt hs,residue_mod_double]
  rw [show n+2*(n-d)=(n-2*d)+n+n by omega]
  simp only [Nat.add_mod_right]
  have hp : 0<d := by
    by_cases H : d=0
    · rw [H,Nat.sub_zero] at hrev
      have := (finChordDiff a b).isLt
      omega
    · omega
  rw [Nat.mod_eq_of_lt (by omega : n-2*d<n)]
  simp

#print axioms reverseChordDiff
#print axioms shortChordOmissions

end GeneralOddShell.QuarterGapPilot
