import SwitchSemantics
import PsiSurjection

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

/-- All target growth histories with prescribed absolute leaf indicator C,
using one-based labels within the current forest. -/
def targetForests : Nat → (Nat → Bool) → List Forest
  | 0,_ => [.nil]
  | n+1,C =>
    let prev := targetForests n (fun i=>C (i+1))
    if C 1 then prev.map addLeaf else prev.flatMap concreteInterior

def targetEvents : Nat → (Nat → Bool) → Nat → Nat → List Event
  | 0,_,_,_ => []
  | n+1,C,offset,cutoff =>
    targetEvents n (fun i=>C (i+1)) (offset+1) cutoff ++
    [if C 1 then Event.addLeaf else Event.internal (labelMark (offset+1) cutoff)]

theorem mem_concreteInterior (f v : Forest) :
    v∈concreteInterior f ↔ ∃ b a, a<b ∧ b≤f.len ∧ v=wrappedForest f b a := by
  unfold concreteInterior
  constructor
  · intro h
    obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hv
    exact ⟨j+1,a,List.mem_range.mp ha,by have hh := List.mem_range.mp hj; omega,e.symm⟩
  · rintro ⟨b,a,hab,hb,rfl⟩
    refine List.mem_flatMap.mpr ⟨b-1,List.mem_range.mpr (by omega),?_⟩
    have eq : b-1+1=b := by omega
    rw [eq]
    exact List.mem_map.mpr ⟨a,List.mem_range.mpr hab,rfl⟩

theorem target_valid (n : Nat) (C : Nat → Bool) (f : Forest)
    (mem : f∈targetForests n C) : IsCallan n f := by
  induction n generalizing C f with
  | zero =>
    have e : f=.nil := by simpa [targetForests] using mem
    subst f
    exact history_callan .empty
  | succ n ih =>
    by_cases h : C 1=true
    · simp only [targetForests,h,ite_true] at mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      exact addLeaf_callan p (ih _ p hp)
    · simp only [targetForests,h] at mem
      obtain ⟨p,hp,hf⟩ := List.mem_flatMap.mp mem
      obtain ⟨b,a,ha,hb,rfl⟩ := (mem_concreteInterior p f).mp hf
      exact addInternal_callan _ (ih _ p hp) _ _ (by omega) (by omega)

theorem replay_append (u v : List Event) (x y : States) :
    replay (u++v) x y = replay v (replay u x y).1 (replay u x y).2 := by
  unfold replay
  simp [List.foldl_append]

theorem target_read (n : Nat) (C : Nat → Bool) (offset cutoff : Nat)
    (hCut : ∀ i, 0<i → i≤n → C i=true → cutoff≤offset+i) :
    (targetForests n C).map (readState offset cutoff)=
      (replay (targetEvents n C offset cutoff) [base] []).1 := by
  induction n generalizing C offset with
  | zero => rfl
  | succ n ih =>
    let older := targetForests n (fun i=>C (i+1))
    have hOld := ih (fun i=>C (i+1)) (offset+1)
      (fun i hi hin hC => by have h:=hCut (i+1) (by omega) (by omega) hC; omega)
    change older.map (readState (offset+1) cutoff) = _ at hOld
    rw [targetEvents,replay_append]
    by_cases h : C 1=true
    · rw [ite_eq_left h]
      simp only [targetForests,h,ite_true,replay,List.foldl_cons,List.foldl_nil,eventUpdate,List.map_map]
      change older.map (readState offset cutoff ∘ addLeaf)=
        ((replay (targetEvents n (fun i=>C (i+1)) (offset+1) cutoff) [base] []).1).map leaf
      rw [← hOld,List.map_map]
      apply List.map_congr_left
      intro f hf
      have fValid := target_valid n _ f hf
      have pos := labels_positive fValid
      have h1 : cutoff≤offset+1 := hCut 1 (by omega) (by omega) h
      change readState offset cutoff (addLeaf f)=leaf (readState (offset+1) cutoff f)
      exact leaf_read (offset+1) cutoff f h1 pos
    · rw [ite_eq_right h]
      simp only [targetForests,h,replay,List.foldl_cons,List.foldl_nil,eventUpdate]
      change (older.flatMap concreteInterior).map (readState offset cutoff)=
        sweep (labelMark (offset+1) cutoff)
          ((replay (targetEvents n (fun i=>C (i+1)) (offset+1) cutoff) [base] []).1)
      rw [←hOld,sweep,List.map_flatMap,List.flatMap_map]
      apply flatMap_congr_mem
      intro f hf
      have pos := labels_positive (target_valid n _ f hf)
      exact read_concreteInterior (offset+1) cutoff f (by omega) pos

theorem target_finish_read (n : Nat) (C : Nat → Bool) (cutoff : Nat)
    (ht : C 1 = false) (hc : 1<cutoff)
    (hCut : ∀ i, 0<i → i≤n+1 → C i=true → cutoff≤i) :
    ((targetForests (n+1) C).map (readState 0 cutoff)).map output |>.Perm
      (finishSource
        (replay (targetEvents n (fun i=>C (i+1)) 1 cutoff) [base] []).2) := by
  rw [target_read (n+1) C 0 cutoff (by simpa using hCut)]
  rw [targetEvents,replay_append]
  have htf : ¬C 1=true := by simp [ht]
  simp only [htf,replay,List.foldl_cons,List.foldl_nil,eventUpdate,labelMark,hc,ite_true]
  exact (switch_replay (targetEvents n (fun i=>C (i+1)) 1 cutoff)).symm

end PoweredCatalan.SwitchWords
