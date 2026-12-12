import PsiLocal

namespace PoweredCatalan.CallanGrowth

def rightMins : List Nat → List Nat
  | [] => []
  | a::w => if w.all (fun x => decide (a<x)) then a::rightMins w else rightMins w

def revLeftMins (w : List Nat) : List Nat := rightMins w.reverse

theorem rightMins_subset (w : List Nat) (x : Nat) (h : x∈rightMins w) : x∈w := by
  induction w with
  | nil => simp [rightMins] at h
  | cons a t ih =>
    by_cases q : t.all (fun y=>decide (a<y)) = true
    · rw [rightMins,ite_eq_left q] at h
      rcases List.mem_cons.mp h with rfl|hh
      · simp
      · exact List.mem_cons_of_mem _ (ih hh)
    · rw [rightMins,ite_eq_right q] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem revLeftMins_subset (w : List Nat) (x : Nat) (h : x∈revLeftMins w) : x∈w := by
  simpa [revLeftMins] using rightMins_subset w.reverse x h

theorem rightMins_split (L R : List Nat)
    (hL : ∀ x∈L,1<x) (hR : ∀ x∈R,1<x) :
    rightMins (L++1::R)=1::rightMins R := by
  induction L with
  | nil =>
    have hh : R.all (fun x => decide (1<x))=true := by simpa [List.all_eq_true] using hR
    simp [rightMins,hh]
  | cons a L ih =>
    have no : ¬ (L++1::R).all (fun x=>decide (a<x))=true := by
      intro hp
      have hlt := (List.all_eq_true.mp hp) 1 (by simp)
      have ax := hL a (by simp)
      have hlt' : a<1 := of_decide_eq_true hlt
      omega
    simp only [List.cons_append,rightMins,no]
    exact ih fun x hx => hL x (by simp [hx])

theorem revLeftMins_split (L R : List Nat)
    (hL : ∀ x∈L,1<x) (hR : ∀ x∈R,1<x) :
    revLeftMins (L++1::R)=1::revLeftMins L := by
  simp only [revLeftMins,List.reverse_append,List.reverse_cons]
  rw [List.append_assoc, List.singleton_append]
  exact rightMins_split R.reverse L.reverse
    (fun x hx => hR x (by simpa using hx)) (fun x hx => hL x (by simpa using hx))

theorem rightMins_relabel (g : Nat → Nat) (w : List Nat)
    (ord : ∀ a∈w, ∀ b∈w, g a<g b ↔ a<b) :
    rightMins (w.map g) = (rightMins w).map g := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hrec := ih (fun a ha b hb => ord a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have pred : (xs.map g).all (fun y=>decide (g x<y))=xs.all (fun y=>decide (x<y)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,List.mem_map,decide_eq_true_eq]
      constructor
      · intro hh y hy
        exact (ord x (by simp) y (by simp [hy])).mp (hh (g y) ⟨y,hy,rfl⟩)
      · intro hh z hz
        obtain ⟨y,hy,rfl⟩ := hz
        exact (ord x (by simp) y (by simp [hy])).mpr (hh y hy)
    simp only [List.map_cons,rightMins,pred,hrec]
    split <;> rfl

theorem revLeftMins_standard (w : List Nat) :
    revLeftMins (standard w)=(revLeftMins w).map (rankOf w) := by
  simp only [revLeftMins,standard_ranks,← List.map_reverse]
  exact rightMins_relabel _ _ (fun a ha b hb => rank_lt w a b (by simpa using ha) (by simpa using hb))

theorem last_rightMins (w : List Nat) : (rightMins w).getLast?=w.getLast? := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [rightMins]
    | cons b u =>
      have ne : (b::u).getLast? ≠ none := by simp [List.getLast?_cons]
      have hr : (rightMins (b::u)).getLast? ≠ none := by rwa [ih]
      by_cases tt : (b::u).all (fun y=>decide (a<y)) = true
      · simp only [rightMins, ite_eq_left tt]
        change (a :: rightMins (b::u)).getLast? = (a::b::u).getLast?
        cases h : (b::u).getLast? with
        | none => contradiction
        | some x =>
          rw [List.getLast?_cons,List.getLast?_cons,ih,h]
      · simp only [rightMins,ite_eq_right tt]
        change (rightMins (b::u)).getLast? = (a::b::u).getLast?
        cases h : (b::u).getLast? with
        | none => contradiction
        | some x =>
          rw [List.getLast?_cons,ih,h]
          rfl

theorem revLeftMins_last (w : List Nat) :
    (revLeftMins w).getLast?=w.head? := by
  rw [revLeftMins,last_rightMins,List.getLast?_reverse]

end PoweredCatalan.CallanGrowth
