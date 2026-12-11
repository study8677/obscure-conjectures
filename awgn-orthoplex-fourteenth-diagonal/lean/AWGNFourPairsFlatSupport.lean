import AWGNManyCenteredGroupsFlatRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

def fourPairIndex (k : Fin 4) (j : Fin 2) : Fin 8 :=
  ⟨2*k.val+j.val,by have hk:=k.isLt;have hj:=j.isLt;omega⟩

def fourPairBlock (a : Fin 8) : Fin 4 := ⟨a.val/2,by have h:=a.isLt;omega⟩
def fourPairSlot (a : Fin 8) : Fin 2 := ⟨a.val%2,by omega⟩

@[simp] theorem fourPairBlock_index (k : Fin 4) (j : Fin 2) : fourPairBlock (fourPairIndex k j)=k := by
  apply Fin.ext
  change (2*k.val+j.val)/2=k.val
  have h:=j.isLt
  omega

@[simp] theorem fourPairSlot_index (k : Fin 4) (j : Fin 2) : fourPairSlot (fourPairIndex k j)=j := by
  apply Fin.ext
  change (2*k.val+j.val)%2=j.val
  have h:=j.isLt
  omega

@[simp] theorem fourPairIndex_block_slot (a : Fin 8) : fourPairIndex (fourPairBlock a) (fourPairSlot a)=a := by
  apply Fin.ext
  change 2*(a.val/2)+a.val%2=a.val
  omega

theorem four_pair_coordinate_mask {d : Nat} (A : Fin 8→Fin d→R) (a : Fin 2→R) (k : Fin 4) (j : Fin d) :
    coordinates A (fun i=>if fourPairBlock i=k then a (fourPairSlot i) else 0) j=
      coordinates (fun i=>A (fourPairIndex k i)) a j := by
  classical
  unfold coordinates
  let L : Fin 8→R := fun i=>if i=fourPairIndex k 0 then a 0*A i j else 0
  let R₀ : Fin 8→R := fun i=>if i=fourPairIndex k 1 then a 1*A i j else 0
  have e : (fun i:Fin 8=>(if fourPairBlock i=k then a (fourPairSlot i) else 0)*A i j)=(fun i=>L i+R₀ i) := by
    funext i
    by_cases h : fourPairBlock i=k
    · have cases : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
      rcases cases (fourPairSlot i) with s|s
      · have ed : i=fourPairIndex k 0 := by
          have e := fourPairIndex_block_slot i
          rw [h,s] at e
          exact e.symm
        have ne : i≠fourPairIndex k 1 := by
          intro he
          have w := congrArg fourPairSlot (ed.symm.trans he)
          simp only [fourPairSlot_index] at w
          exact (by decide : (0:Fin 2)≠1) w
        have nd : fourPairIndex k 0≠fourPairIndex k 1 := fun e=>ne (ed.trans e)
        simp only [L,R₀,ed,fourPairBlock_index,fourPairSlot_index,ite_true,nd,ite_false,AwgnFieldToolkit.add_zero]
      · have ed : i=fourPairIndex k 1 := by
          have e := fourPairIndex_block_slot i
          rw [h,s] at e
          exact e.symm
        have ne : i≠fourPairIndex k 0 := by
          intro he
          have w := congrArg fourPairSlot (ed.symm.trans he)
          simp only [fourPairSlot_index] at w
          exact (by decide : (1:Fin 2)≠0) w
        have nd : fourPairIndex k 1≠fourPairIndex k 0 := fun e=>ne (ed.trans e)
        simp only [L,R₀,ed,fourPairBlock_index,fourPairSlot_index,ite_true,nd,ite_false,AwgnFieldToolkit.zero_add]
    · have ne (p : Fin 2) : i≠fourPairIndex k p := fun e=>h ((congrArg fourPairBlock e).trans (fourPairBlock_index _ _))
      simp only [h,L,R₀,ne,ite_false,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
  rw [e,AwgnFieldProjection.finSum_add,show finSum L=a 0*A (fourPairIndex k 0) j by exact AwgnFieldProjection.finSum_single (fun i=>a 0*A i j) _,
    show finSum R₀=a 1*A (fourPairIndex k 1) j by exact AwgnFieldProjection.finSum_single (fun i=>a 1*A i j) _,
    AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
