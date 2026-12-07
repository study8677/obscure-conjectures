import Std

theorem thresholdBound (x u t : Nat) (h : x ≤ u) :
    x ≤ t + (u-t) := by omega

def overlapSum (xs : List (Nat × Nat)) : Nat :=
  (xs.map Prod.fst).sum

def reserveSum (xs : List (Nat × Nat)) (t : Nat) : Nat :=
  (xs.map (fun x => x.2 - t)).sum

theorem aggregateBound (xs : List (Nat × Nat)) (t : Nat)
    (hb : ∀ p ∈ xs, p.1 ≤ p.2) :
    overlapSum xs ≤ xs.length * t + reserveSum xs t := by
  induction xs with
  | nil => simp [overlapSum,reserveSum]
  | cons a rest ih =>
    have ha := thresholdBound a.1 a.2 t (hb a (by simp))
    have ht := ih (fun p hp => hb p (by simp [hp]))
    simp only [overlapSum,reserveSum,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul] at *
    omega

theorem capacityExclusion (cap need n : Nat) (h : 0 < n → need ≤ cap)
    (hc : cap < need) : n = 0 := by
  by_cases hn : 0 < n
  · exact False.elim ((Nat.not_le_of_gt hc) (h hn))
  · omega

#print axioms thresholdBound
#print axioms overlapSum
#print axioms reserveSum
#print axioms aggregateBound
#print axioms capacityExclusion
