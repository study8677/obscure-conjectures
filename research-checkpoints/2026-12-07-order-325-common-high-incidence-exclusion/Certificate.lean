import Std

theorem listSumDivisible (g : Int) (xs : List Int)
    (h : ∀ x ∈ xs, g ∣ x) : g ∣ xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    exact Int.dvd_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem latticeShift (g s total : Int) (xs : List Int)
    (hh : total = s + xs.sum) (h : ∀ x ∈ xs, g ∣ x) : g ∣ total-s := by
  have hc : total-s = xs.sum := by omega
  rw [hc]
  exact listSumDivisible g xs h

theorem incidenceInterval (L U self actual : Int)
    (a : L ≤ actual+self) (b : actual+self ≤ U) :
    L-self ≤ actual ∧ actual ≤ U-self := by omega

#print axioms listSumDivisible
#print axioms latticeShift
#print axioms incidenceInterval
