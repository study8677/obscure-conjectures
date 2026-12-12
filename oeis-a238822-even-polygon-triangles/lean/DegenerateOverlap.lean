import RadiusZeroShape
import FoldCount
import OppositeCount

namespace A238822Even

open FiniteLists ResidueLift

def overlapRadii (k : Nat) : List Triple := permutations k (3*k) (5*k)

theorem overlap_length (k : Nat) : (overlapRadii k).length=6 := rfl

theorem overlap_nodup {k : Nat} (hk : 0<k) : (overlapRadii k).Nodup := by
  let scale : Triple → Triple := fun a => (a.1*k,a.2.1*k,a.2.2*k)
  have e : overlapRadii k=(overlapRadii 1).map scale := by simp [overlapRadii,permutations,scale]
  rw [e]
  apply map_nodup (by decide : (overlapRadii 1).Nodup)
  intro a b _ _ h
  exact Prod.ext (Nat.mul_right_cancel hk (congrArg Prod.fst h))
    (Prod.ext (Nat.mul_right_cancel hk (congrArg (fun x : Triple=>x.2.1) h))
      (Nat.mul_right_cancel hk (congrArg (fun x : Triple=>x.2.2) h)))

private theorem signed_perm_of_perm (N : Nat) {l r : List Nat} (h : l.Perm r) :
    (l.flatMap (fun a=>[a,N-a])).Perm (r.flatMap (fun a=>[a,N-a])) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a h ih =>
    simpa only [List.flatMap_cons] using (List.Perm.refl [a,N-a]).append ih
  | swap a b l =>
    have E := List.perm_append_comm (l₁:=[b,N-b]) (l₂:=[a,N-a])
    simpa only [List.flatMap_cons,List.append_assoc] using
      E.append (List.Perm.refl (l.flatMap (fun a=>[a,N-a])))
  | trans hp hq ihp ihq => exact ihp.trans ihq

private theorem move_head {n a b c d e f : Nat}
    (p : [a,b,c].Perm [d,e,f])
    (h : Stable (6*n) (2*n) (signed (6*n) a b c)) :
    Stable (6*n) (2*n) (signed (6*n) d e f) := by
  have hp : (signed (6*n) a b c).Perm (signed (6*n) d e f) := signed_perm_of_perm _ p
  intro j jB
  rw [← hp.count_eq j,← hp.count_eq ((j+2*n)%(6*n))]
  exact h j jB

private theorem centered_fold {k a b c : Nat} (ha : a=3*k) (h : TriFold (2*k) (a,b,c)) :
    (b=k ∧ c=5*k) ∨ (b=5*k ∧ c=k) := by
  change a≠2*k ∧ a≠2*(2*k) ∧ ((b=foldLeft (2*k) a ∧ c=foldRight (2*k) a) ∨
    (b=foldRight (2*k) a ∧ c=foldLeft (2*k) a)) at h
  have H := h.2.2
  rwa [ha,(central_fold k).1,(central_fold k).2] at H

theorem overlap_mem {k : Nat} {r : Triple} (k0 : 0<k) :
    r∈overlapRadii k ↔ r∈rawRadii (2*k) ∧ Opposite k r ∧ TriFold (2*k) r := by
  rcases r with ⟨a,b,c⟩
  constructor
  · intro h
    simp only [overlapRadii,permutations,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    have e1 : k+5*k=6*k := by omega
    have e2 : 5*k+k=6*k := by omega
    have o0 : Opposite k (k,3*k,5*k) := Or.inr (Or.inl ⟨rfl,e1⟩)
    have o1 : Opposite k (k,5*k,3*k) := Or.inr (Or.inr ⟨rfl,e1⟩)
    have o2 : Opposite k (3*k,k,5*k) := Or.inl ⟨rfl,e1⟩
    have o3 : Opposite k (3*k,5*k,k) := Or.inl ⟨rfl,e2⟩
    have o4 : Opposite k (5*k,k,3*k) := Or.inr (Or.inr ⟨rfl,e2⟩)
    have o5 : Opposite k (5*k,3*k,k) := Or.inr (Or.inl ⟨rfl,e2⟩)
    rcases h with h|h|h|h|h|h <;> rcases h with ⟨ea,eb,ec⟩ <;> rw [ea,eb,ec]
    all_goals
      refine ⟨?_,?_,?_⟩
      · rw [raw_radii_mem]
        simp only [Proper,PairBounds,SameParity]
        omega
      · first | exact o0 | exact o1 | exact o2 | exact o3 | exact o4 | exact o5
      · simp only [TriFold,foldLeft,foldRight,Nat.min_def]
        refine ⟨by omega,by omega,?_⟩
        split <;> first | (apply Or.inl; omega) | (apply Or.inr; omega)
  · rintro ⟨hm,opp,tri⟩
    have proper := (raw_radii_mem.mp hm).1
    change (0<a ∧ a<3*(2*k) ∧ 0<b ∧ b<3*(2*k) ∧ 0<c ∧ c<3*(2*k)) at proper
    rcases proper with ⟨a0,aB,b0,bB,c0,cB⟩
    have S := (third_turn_shape_iff a0 aB b0 bB c0 cB).mpr tri
    change (a=3*k ∧ b+c=6*k) ∨ (b=3*k ∧ a+c=6*k) ∨ (c=3*k ∧ a+b=6*k) at opp
    rcases opp with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
    · have h := centered_fold eq tri
      rcases h with ⟨e1,e2⟩|⟨e1,e2⟩ <;> simp [overlapRadii,permutations,eq,e1,e2]
    · have S' : Stable (6*(2*k)) (2*(2*k)) (signed (6*(2*k)) b a c) :=
        move_head (List.Perm.swap b a [c]) S
      have H := third_turn_radius_shape b0 bB a0 aB c0 cB S'
      have h := centered_fold eq H
      rcases h with ⟨e1,e2⟩|⟨e1,e2⟩ <;> simp [overlapRadii,permutations,eq,e1,e2]
    · have S' : Stable (6*(2*k)) (2*(2*k)) (signed (6*(2*k)) c a b) :=
        move_head (List.perm_middle (l₁:=[a,b]) (a:=c) (l₂:=[])) S
      have H := third_turn_radius_shape c0 cB a0 aB b0 bB S'
      have h := centered_fold eq H
      rcases h with ⟨e1,e2⟩|⟨e1,e2⟩ <;> simp [overlapRadii,permutations,eq,e1,e2]

theorem exceptional_separate {k m : Nat} (m0 : 0<m) (e : 2*k=10*m) {r : Triple}
    (h : r∈exceptionalRadii m) :
    r∈rawRadii (2*k) ∧ ¬Opposite k r ∧ ¬TriFold (2*k) r := by
  have H := exceptional_proper m0 h
  rw [← e] at H
  refine ⟨raw_radii_mem.mpr H,?_⟩
  rcases r with ⟨a,b,c⟩
  simp only [exceptionalRadii,permutations,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;>
    simp only [Opposite,TriFold,foldLeft,foldRight,Nat.min_def] <;>
    split <;> omega

end A238822Even

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
