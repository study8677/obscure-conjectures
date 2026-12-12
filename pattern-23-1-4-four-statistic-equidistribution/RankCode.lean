import ThetaBijection
import Crossing

namespace PoweredCatalan.CallanGrowth

theorem insertOrdered_perm (x : Nat) (w : List Nat) :
    (insertOrdered x w).Perm (x::w) := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertOrdered]
    split
    · rfl
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem ordered_perm (w : List Nat) : (ordered w).Perm w := by
  induction w with
  | nil => rfl
  | cons x xs h =>
    exact (insertOrdered_perm x (ordered xs)).trans (h.cons x)

theorem insertOrdered_sorted (x : Nat) (w : List Nat) (h : List.Pairwise (·≤·) w) :
    List.Pairwise (·≤·) (insertOrdered x w) := by
  induction w with
  | nil => simp [insertOrdered]
  | cons y t ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp h
    simp only [insertOrdered]
    by_cases xy : x ≤ y
    · rw [ite_eq_left xy,List.pairwise_cons]
      refine ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact xy
      · exact Nat.le_trans xy (hb z hz)
    · rw [ite_eq_right xy,List.pairwise_cons]
      refine ⟨?_,ih ht⟩
      intro z hz
      rcases List.mem_cons.mp ((insertOrdered_perm x t).mem_iff.mp hz) with rfl|hz
      · omega
      · exact hb z hz

theorem ordered_sorted (w : List Nat) : List.Pairwise (·≤·) (ordered w) := by
  induction w with
  | nil => simp [ordered]
  | cons x xs ih => exact insertOrdered_sorted x (ordered xs) ih

theorem ordered_mem (x : Nat) (w : List Nat) : x∈ordered w ↔ x∈w :=
  (ordered_perm w).mem_iff

def rankOf (w : List Nat) (x : Nat) : Nat := (ordered w).idxOf x + 1

theorem rank_lt (w : List Nat) (x y : Nat) (hx : x∈w) (hy : y∈w) :
    rankOf w x < rankOf w y ↔ x<y := by
  let z := ordered w
  let a := z.idxOf x
  let b := z.idxOf y
  have ha : a<z.length := List.idxOf_lt_length_iff.mpr ((ordered_mem x w).mpr hx)
  have hb : b<z.length := List.idxOf_lt_length_iff.mpr ((ordered_mem y w).mpr hy)
  have sa : z[a] = x := List.getElem_idxOf ha
  have sb : z[b] = y := List.getElem_idxOf hb
  have mono := List.pairwise_iff_getElem.mp (ordered_sorted w)
  change a+1 < b+1 ↔ _
  constructor
  · intro h
    have cm := mono a b ha hb (by omega)
    rw [sa,sb] at cm
    have ne : x≠y := by
      intro eq
      have ee : a=b := congrArg (fun v => z.idxOf v) eq
      omega
    omega
  · intro h
    have hne : a≠b := by
      intro eq
      have e1 := List.getElem?_eq_getElem ha
      have e2 := List.getElem?_eq_getElem hb
      rw [sa,eq] at e1
      rw [sb] at e2
      rw [e2] at e1
      simp at e1
      omega
    by_cases eq : a<b
    · omega
    · have cm := mono b a hb ha (by omega)
      rw [sa,sb] at cm
      omega

theorem standard_ranks (w : List Nat) : standard w=w.map (rankOf w) := rfl

theorem rank_eq_position (w : List Nat) (nd : w.Nodup)
    (i : Nat) (hi : i<(ordered w).length) :
    rankOf w (ordered w)[i]=i+1 := by
  let z := ordered w
  let j := z.idxOf z[i]
  have hj : j<z.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have he : z[j]=z[i] := List.getElem_idxOf hj
  have zn : z.Nodup := (ordered_perm w).nodup_iff.mpr nd
  have pair : List.Pairwise (fun x y : Nat => x≠y) z := zn
  have point := List.pairwise_iff_getElem.mp pair
  have eq : i=j := by
    by_cases e : i<j
    · exact False.elim (point i j hi hj e he.symm)
    · by_cases e' : j<i
      · exact False.elim (point j i hj hi e' he)
      · omega
  change j+1=i+1
  omega

theorem standard_normalized (w : List Nat) (nd : w.Nodup) :
    (standard w).Perm ((List.range w.length).map Nat.succ) := by
  rw [standard_ranks]
  refine ((ordered_perm w).symm.map (rankOf w)).trans ?_
  have len : (ordered w).length=w.length := (ordered_perm w).length_eq
  have eq : ((ordered w).map (rankOf w))=((List.range w.length).map Nat.succ) := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    exact rank_eq_position w nd i (by simpa using hi)
  rw [eq]

open PoweredCatalan.Crossing in
theorem occurs_standard (w : List Nat) : Occurs (standard w) ↔ Occurs w := by
  have at_eq (i : Nat) (hi : i<w.length) : atD (standard w) i = rankOf w (atD w i) := by
    simp [standard_ranks,atD,List.getElem?_eq_getElem hi]
  have mem (i : Nat) (hi : i<w.length) : atD w i ∈ w := by
    simp [atD,List.getElem?_eq_getElem hi]
  have aux (i j k : Nat) (hij : i+1<j) (hjk : j<k) (hk : k<w.length) :
      (atD (standard w) j < atD (standard w) i ∧
       atD (standard w) i < atD (standard w) (i+1) ∧
       atD (standard w) (i+1) < atD (standard w) k) ↔
      (atD w j < atD w i ∧ atD w i < atD w (i+1) ∧ atD w (i+1) < atD w k) := by
    rw [at_eq _ (by omega),at_eq _ (by omega),at_eq _ (by omega),at_eq _ hk]
    rw [rank_lt w _ _ (mem _ (by omega)) (mem _ (by omega)),
        rank_lt w _ _ (mem _ (by omega)) (mem _ (by omega)),
        rank_lt w _ _ (mem _ (by omega)) (mem _ hk)]
  constructor
  · rintro ⟨i,j,k,hij,hjk,hk,h⟩
    simp only [standard_ranks,List.length_map] at hk
    exact ⟨i,j,k,hij,hjk,hk,(aux i j k hij hjk hk).mp h⟩
  · rintro ⟨i,j,k,hij,hjk,hk,h⟩
    exact ⟨i,j,k,hij,hjk,by simpa [standard_ranks] using hk,(aux i j k hij hjk hk).mpr h⟩

theorem sourceSplit_eq (p : List Nat) (h : 1∈p) :
    p=(sourceSplit p).1 ++ (1::(sourceSplit p).2) := by
  unfold sourceSplit
  let j:=p.idxOf 1
  have hi : j<p.length := List.idxOf_lt_length_iff.mpr h
  have he : p[j]=1 := List.getElem_idxOf hi
  have hh := List.take_append_drop j p
  rw [List.drop_eq_getElem_cons hi,he] at hh
  exact hh.symm

end PoweredCatalan.CallanGrowth
