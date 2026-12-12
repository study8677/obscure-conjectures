import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 13000000 in
theorem plane_triangle_all_guards_normalize_general {n m b p₀ : Nat} (hb : b=2)
    (V : Fin m→Fin n→R) (T : Fin (p₀+2)→Fin m) (Ti : Function.Injective T)
    (D : Fin b→Fin n→R)
    (td : ∀ d : Fin 2,V (T (Fin.natAdd p₀ d))=D (Fin.cast hb.symm d))
    (I : Fin 3→Fin m) (Ii : Function.Injective I)
    (c : Fin 3→R) (cp : ∀ a,0<c a)
    (bal : coordinates (fun a=>V (I a)) c=(fun _=>0))
    (ind : ∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i))))
    (inside : ∀ a,∃ t,I a=T t)
    (guards : ∀ d : Fin 2,∃ a,I a=T (Fin.natAdd p₀ d)) :
    ∃ t : Fin p₀, (∃ a,I a=T (Fin.castAdd 2 t)) ∧
     (∀ z,z≠t→∀ a,I a≠T (Fin.castAdd 2 z)) ∧
     ∃ u : Fin b→R,(∀ d,0<u d) ∧
       V (T (Fin.castAdd 2 t))=(fun a=> -(coordinates D u a)) := by
  obtain ⟨a,ae⟩ := guards 0
  obtain ⟨b₀,be⟩ := guards 1
  have ab : a≠b₀ := by
    intro eq
    have pr := Ti (ae.symm.trans ((congrArg I eq).trans be))
    have vl := congrArg (fun p : Fin (p₀+2)=>p.val) pr
    change p₀+0=p₀+1 at vl
    omega
  obtain ⟨j,ja,jb⟩ := (by decide : ∀ a b : Fin 3,∃ j,j≠a∧j≠b) a b₀
  obtain ⟨p,pe⟩ := inside j
  have noG (b : Fin 2) : p≠Fin.natAdd p₀ b := by
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) b with rfl|rfl
    · exact fun h=>ja (Ii (pe.trans ((congrArg T h).trans ae.symm)))
    · exact fun h=>jb (Ii (pe.trans ((congrArg T h).trans be.symm)))
  obtain ⟨t,te⟩ : ∃ t : Fin p₀,p=Fin.castAdd 2 t :=
    Fin.addCases (motive:=fun p=>(∀ b : Fin 2,p≠Fin.natAdd p₀ b)→∃ t : Fin p₀,p=Fin.castAdd 2 t)
      (fun t _=>⟨t,rfl⟩) (fun b h=>(h b rfl).elim) p noG
  have je : I j=T (Fin.castAdd 2 t) := pe.trans (congrArg T te)
  have cases z : z=a∨z=b₀∨z=j :=
    (by decide : ∀ a b j : Fin 3,a≠b→j≠a→j≠b→∀ z,z=a∨z=b∨z=j) a b₀ j ab ja jb z
  let Id : Fin 3→Fin m := Fin.cases (T (Fin.castAdd 2 t)) (fun d : Fin 2=>T (Fin.natAdd p₀ d))
  have con z : ∃ l,Id l=I z := by
    rcases cases z with rfl|rfl|rfl
    · exact ⟨1,ae.symm⟩
    · exact ⟨2,be.symm⟩
    · exact ⟨0,je.symm⟩
  obtain ⟨_,c',pc',bc',_⟩ := contained_full_circuit_reindex V I Id Ii con c cp bal ind
  let c0 (d : Fin b) := c' (Fin.cast hb d).succ
  let u d := c0 d/c' 0
  have pu d : 0<u d := (dual_positive_quantities_nonzero _ _ (pc' (Fin.cast hb d).succ) (pc' 0)).2.2.2
  refine ⟨t,⟨j,je⟩,?_,u,pu,?_⟩
  · intro z nz s eq
    rcases cases s with rfl|rfl|rfl
    · have eq' := Ti (ae.symm.trans eq)
      have vq := congrArg (fun a : Fin (p₀+2)=>a.val) eq'
      change p₀+0=z.val at vq
      have lt := z.isLt
      omega
    · have eq' := Ti (be.symm.trans eq)
      have vq := congrArg (fun a : Fin (p₀+2)=>a.val) eq'
      change p₀+1=z.val at vq
      have lt := z.isLt
      omega
    · exact nz (Fin.ext (congrArg (fun a : Fin (p₀+2)=>a.val) (Ti (je.symm.trans eq))).symm)
  · funext j
    have zz := congrFun bc' j
    change finSum (fun t=>c' t*V (Id t) j)=0 at zz
    rw [AwgnFieldProjection.finSum_succ] at zz
    change c' 0*V (T (Fin.castAdd 2 t)) j+finSum (fun d : Fin 2=>c' d.succ*V (T (Fin.natAdd p₀ d)) j)=0 at zz
    have E : finSum (fun d : Fin 2=>c' d.succ*V (T (Fin.natAdd p₀ d)) j)=coordinates D c0 j := by
      simp only [td,coordinates]
      have F : (fun d : Fin 2=>c' d.succ*D (Fin.cast hb.symm d) j)=
          (fun d : Fin 2=>c0 (Fin.cast hb.symm d)*D (Fin.cast hb.symm d) j) := by
        funext d
        have e : Fin.cast hb (Fin.cast hb.symm d)=d := Fin.ext rfl
        simp only [c0,e]
      rw [F]
      exact finSum_cast_real hb.symm (fun d=>c0 d*D d j)
    rw [E] at zz
    have ne : c' 0≠0 := by have p:=pc' 0;grind only
    have scale : u=(fun d=>(1/c' 0)*c0 d) := funext (fun d=>by dsimp [u];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have a := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ne
    have z' := congrArg (fun x:R=>x*(1/c' 0)) zz
    grind only

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
