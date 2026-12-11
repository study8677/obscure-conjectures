import Lean

namespace AwgnCompletion

def threePairsOneGuardRank (k : Fin 4) : Nat := if k.val<3 then 1 else 0

def threePairsOneGuardIndex (k : Fin 4) (j : Fin (threePairsOneGuardRank k+1)) : Fin 7 :=
  ⟨if k.val<3 then 2*k.val+j.val else k.val+3, by
    have hk := k.isLt
    have hj := j.isLt
    by_cases h : k.val<3
    · simp only [h,ite_true,threePairsOneGuardRank] at hj ⊢
      omega
    · simp only [h,ite_false]
      omega⟩

def threePairsOneGuardOwner (i : Fin 7) : Fin 4 :=
  ⟨if i.val<6 then i.val/2 else i.val-3, by
    have hi := i.isLt
    split <;> omega⟩

def threePairsOneGuardSlot (i : Fin 7) : Fin (threePairsOneGuardRank (threePairsOneGuardOwner i)+1) :=
  ⟨if i.val<6 then i.val%2 else 0, by
    have hi := i.isLt
    change (if i.val<6 then i.val%2 else 0) <
      ((if (if i.val<6 then i.val/2 else i.val-3)<3 then 1 else 0)+1)
    by_cases h : i.val<6
    · simp only [h,ite_true]
      have q : i.val/2<3 := by omega
      simp only [q,ite_true]
      omega
    · simp only [h,ite_false]
      have q : ¬i.val-3<3 := by omega
      simp only [q,ite_false]
      omega⟩

@[simp] theorem threePairsOneGuard_owner_index (k : Fin 4) (j : Fin (threePairsOneGuardRank k+1)) :
    threePairsOneGuardOwner (threePairsOneGuardIndex k j)=k := by
  apply Fin.ext
  change (if (if k.val<3 then 2*k.val+j.val else k.val+3)<6
    then (if k.val<3 then 2*k.val+j.val else k.val+3)/2
    else (if k.val<3 then 2*k.val+j.val else k.val+3)-3)=k.val
  have h := j.isLt
  by_cases c : k.val<3
  · simp only [threePairsOneGuardRank,c,ite_true] at h ⊢
    have b : 2*k.val+j.val<6 := by omega
    simp only [b,ite_true]
    omega
  · simp only [c,ite_false]
    have b : ¬k.val+3<6 := by omega
    simp only [b,ite_false]
    omega

theorem threePairsOneGuard_index_owner_slot (i : Fin 7) :
    threePairsOneGuardIndex (threePairsOneGuardOwner i) (threePairsOneGuardSlot i)=i := by
  apply Fin.ext
  change (if (if i.val<6 then i.val/2 else i.val-3)<3
    then 2*(if i.val<6 then i.val/2 else i.val-3)+(if i.val<6 then i.val%2 else 0)
    else (if i.val<6 then i.val/2 else i.val-3)+3)=i.val
  by_cases h : i.val<6
  · simp only [h,ite_true]
    have b : i.val/2<3 := by omega
    simp only [b,ite_true]
    omega
  · simp only [h,ite_false]
    have b : ¬i.val-3<3 := by omega
    simp only [b,ite_false]
    omega

theorem threePairsOneGuard_index_injective (k : Fin 4) :
    Function.Injective (threePairsOneGuardIndex k) := by
  intro i j e
  apply Fin.ext
  have h := congrArg Fin.val e
  change (if k.val<3 then 2*k.val+i.val else k.val+3)=
    (if k.val<3 then 2*k.val+j.val else k.val+3) at h
  by_cases b : k.val<3
  · simp only [b,ite_true] at h
    omega
  · have hi:=i.isLt
    have hj:=j.isLt
    simp only [threePairsOneGuardRank,b,ite_false] at hi hj
    omega

theorem threePairsOneGuard_index_disjoint (k l : Fin 4) (ne : k≠l)
    (i : Fin (threePairsOneGuardRank k+1)) (j : Fin (threePairsOneGuardRank l+1)) :
    threePairsOneGuardIndex k i≠threePairsOneGuardIndex l j := by
  intro h
  exact ne (by simpa only [threePairsOneGuard_owner_index] using congrArg threePairsOneGuardOwner h)

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
