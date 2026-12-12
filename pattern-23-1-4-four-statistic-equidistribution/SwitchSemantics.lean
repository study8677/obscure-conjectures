import SwitchFinish

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

def lowMarks (offset cutoff : Nat) (f : Forest) : List Nat :=
  (f.unaryFirst.map (fun x=>x+offset)).filter (fun x=>decide (x<cutoff))

def readState (offset cutoff : Nat) (f : Forest) : State :=
  ⟨f.len,f.score none,lowMarks offset cutoff f⟩

def labelMark (p cutoff : Nat) : Option Nat := if p<cutoff then some p else none

theorem marks_before_first (p cutoff : Nat) (f : Forest) (h : cutoff≤p) :
    lowMarks p cutoff f=[] := by
  unfold lowMarks
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  have no : ¬j+p<cutoff := by omega
  simp [no]

theorem leaf_read (p cutoff : Nat) (f : Forest) (small : cutoff≤p)
    (pos : ∀ x∈f.labels, 0<x) :
    readState (p-1) cutoff (addLeaf f) = leaf (readState p cutoff f) := by
  have fresh : lowMarks (p-1) cutoff (addLeaf f)=[] := by simp [lowMarks,addLeaf_unaryFirst]
  simp only [readState,leaf,fresh,addLeaf_score f pos,marks_before_first p cutoff f small]
  simp [addLeaf,Forest.len]

def wrappedForest (f : Forest) (b a : Nat) : Forest :=
  addInternal f (b-1-a) (f.len-b+1)

theorem lifted_mark_shift (xs : List Nat) (p : Nat) (hp : 0<p) :
    ((xs.map Nat.succ).map (fun x=>x+(p-1))) = xs.map (fun x=>x+p) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  change x+1+(p-1)=x+p
  omega

theorem wrapped_read (p cutoff : Nat) (f : Forest) (b a : Nat)
    (hp : 0<p) (hab : a<b) (hb : b≤f.len)
    (pos : ∀ x∈f.labels,0<x) :
    readState (p-1) cutoff (wrappedForest f b a) =
      wrap (labelMark p cutoff) (readState p cutoff f) b a := by
  let i := b-1-a
  let c := f.len-b+1
  have iv : i+c≤f.len := by dsimp [i,c]; omega
  have cv : 0<c := by dsimp [c]; omega
  have hd : (wrappedForest f b a).len=b := by
    change (addInternal f i c).len=b
    rw [addInternal_len _ _ _ iv]
    dsimp [c]
    omega
  have hs : (wrappedForest f b a).score none =
      f.score none+(if b<f.len ∨ a+1=f.len then 1 else 0) := by
    change (addInternal f i c).score none=_
    rw [addInternal_score _ _ _ iv cv pos]
    have eq : (2≤c ∨ i=0) ↔ (b<f.len ∨ a+1=f.len) := by dsimp [i,c]; omega
    simp [eq]
  have hm : lowMarks (p-1) cutoff (wrappedForest f b a) =
      if b=f.len ∧ a+1=f.len then
        (labelMark p cutoff).toList ++ lowMarks p cutoff f
      else lowMarks p cutoff f := by
    unfold lowMarks
    change ((addInternal f i c).unaryFirst.map (fun x => x+(p-1))).filter _ = _
    rw [addInternal_unaryFirst _ _ _ iv cv]
    have equiv : (i=0 ∧ c=1) ↔ (b=f.len ∧ a+1=f.len) := by dsimp [i,c]; omega
    by_cases he : b=f.len ∧ a+1=f.len
    · have q := equiv.mpr he
      rw [ite_eq_left q,ite_eq_left he,List.map_cons,lifted_mark_shift _ p hp]
      have one : 1+(p-1)=p := by omega
      rw [one]
      unfold labelMark
      by_cases pcut : p<cutoff <;> simp [pcut]
    · rw [ite_eq_right (fun x=>he (equiv.mp x)),ite_eq_right he,lifted_mark_shift _ p hp]
  unfold readState wrap
  rw [hd,hs,hm]

def concreteInterior (f : Forest) : List Forest :=
  (List.range f.len).flatMap fun j =>
    (List.range (j+1)).map fun a=>wrappedForest f (j+1) a

theorem read_concreteInterior (p cutoff : Nat) (f : Forest)
    (hp : 0<p) (pos : ∀ x∈f.labels,0<x) :
    (concreteInterior f).map (readState (p-1) cutoff)=
      interior (labelMark p cutoff) (readState p cutoff f) := by
  unfold concreteInterior interior
  rw [List.map_flatMap]
  apply flatMap_congr_mem
  intro j hj
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  have A := List.mem_range.mp ha
  have J := List.mem_range.mp hj
  exact wrapped_read p cutoff f (j+1) a hp A (by omega) pos

end PoweredCatalan.SwitchWords
