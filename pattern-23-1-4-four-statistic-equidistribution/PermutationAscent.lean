import PermutationFacts

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.Crossing

def topsAfter (x : Nat) : List Nat → List Nat
  | [] => []
  | y::ys => (if x<y then [y] else []) ++ topsAfter y ys

def ascentTops : List Nat → List Nat
  | [] => []
  | x::ys => topsAfter x ys

theorem topsAfter_append (x : Nat) (u v : List Nat) :
    topsAfter x (u++v)=topsAfter x u ++ topsAfter (u.getLast?.getD x) v := by
  induction u generalizing x with
  | nil => rfl
  | cons y ys ih => simp [topsAfter,ih,List.getLast?_cons,List.append_assoc]

theorem tops_split (L R : List Nat) (hL : ∀ x∈L,1<x) (hR : ∀ x∈R,1<x) :
    ascentTops (L++1::R)=ascentTops L ++ (R.head?.toList ++ ascentTops R) := by
  have tail : topsAfter 1 R=R.head?.toList ++ ascentTops R := by
    cases R with
    | nil => rfl
    | cons x t =>
      have h := hR x (by simp)
      simp [topsAfter, ascentTops,h]
  cases L with
  | nil => simpa [ascentTops] using tail
  | cons x L =>
    have hlast : 1<(L.getLast?.getD x) := by
      cases hl : L.getLast? with
      | none => exact hL x (by simp)
      | some y => exact hL y (List.mem_cons_of_mem _ (List.mem_of_getLast? hl))
    have hn : ¬L.getLast?.getD x<1 := by omega
    change topsAfter x (L++1::R) = _
    rw [topsAfter_append]
    simp [topsAfter,hn,tail,ascentTops]

theorem topsAfter_relabel (f : Nat → Nat) (x : Nat) (w : List Nat)
    (ord : ∀ a∈x::w, ∀ b∈x::w, f a<f b ↔ a<b) :
    topsAfter (f x) (w.map f)=(topsAfter x w).map f := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    have hr := ord x (by simp) y (by simp)
    have he := ih y (fun a ha b hb => ord a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,topsAfter,List.map_append,he]
    by_cases t : x<y
    · simp [t,hr.mpr t]
    · have no : ¬f x<f y := fun hh=>t (hr.mp hh)
      simp [t,no]

theorem ascentTops_relabel (f : Nat → Nat) (w : List Nat)
    (ord : ∀ a∈w, ∀ b∈w, f a<f b ↔ a<b) :
    ascentTops (w.map f)=(ascentTops w).map f := by
  cases w with
  | nil => rfl
  | cons x t => exact topsAfter_relabel f x t ord

theorem ascentTops_standard (w : List Nat) :
    ascentTops (standard w)=(ascentTops w).map (rankOf w) := by
  rw [standard_ranks]
  exact ascentTops_relabel _ _ (fun a ha b hb => rank_lt w a b ha hb)

theorem atD_cons_zero (a : Nat) (xs : List Nat) : atD (a::xs) 0=a := rfl

theorem atD_cons_succ (a : Nat) (xs : List Nat) (i : Nat) :
    atD (a::xs) (i+1)=atD xs i := rfl

theorem ascentTops_mem_iff (w : List Nat) (x : Nat) :
    x∈ascentTops w ↔
      ∃ i, i+1<w.length ∧ atD w i < atD w (i+1) ∧ atD w (i+1)=x := by
  induction w with
  | nil => simp [ascentTops]
  | cons a w ih =>
    cases w with
    | nil => simp [ascentTops,topsAfter]
    | cons b t =>
      have shape : ascentTops (a::b::t) = (if a<b then [b] else []) ++ ascentTops (b::t) := rfl
      rw [shape,List.mem_append,ih]
      constructor
      · intro e
        rcases e with h|⟨i,hi,hlt,eq⟩
        · by_cases ab : a<b
          · simp [ab] at h
            exact ⟨0,by simp,ab,h.symm⟩
          · simp [ab] at h
        · exact ⟨i+1,by simp only [List.length_cons] at *; omega,hlt,eq⟩
      · rintro ⟨i,hi,hlt,hx⟩
        cases i with
        | zero =>
          change a<b at hlt
          change b=x at hx
          left
          rw [ite_eq_left hlt]
          simp [hx]
        | succ i =>
          right
          exact ⟨i,by simp only [List.length_cons] at *; omega,hlt,hx⟩

theorem ascentTops_mem (w : List Nat) (x : Nat) (hx : x∈ascentTops w) : x∈w := by
  obtain ⟨i,hi,_,rfl⟩ := (ascentTops_mem_iff w x).mp hx
  simp [atD,List.getElem?_eq_getElem hi]

def CrossBound (L R : List Nat) : Prop := ∀ a∈ascentTops L, ∀ r∈R, r<a

theorem crossBound_of_not_crosses (L R : List Nat)
    (h : ¬Crosses L R) (nd : (L++R).Nodup) : CrossBound L R := by
  intro a ha r hr
  obtain ⟨i,hi,hai,eq⟩ := (ascentTops_mem_iff L a).mp ha
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hr
  have hf : atD R k = R[k] := by simp [atD,List.getElem?_eq_getElem hk]
  have hn : a≠R[k] := (List.nodup_append.mp nd).2.2 a (ascentTops_mem L a ha) _ (List.getElem_mem hk)
  by_cases rr : R[k]<a
  · exact rr
  · exact False.elim (h ⟨i,k,hi,hk,hai,by rw [eq,hf]; omega⟩)

end PoweredCatalan.CallanGrowth
