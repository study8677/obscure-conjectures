import AWGNThreeSpaceCircuitExteriorCapacity
import AWGNContainedFullCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

abbrev mixedSecondaryTriangleLabels (i j k : Fin 5) : Fin 3→Fin 5 :=
  Fin.cases i (Fin.cases j (fun _=>k))

abbrev mixedSecondaryTrianglePacket {n f : Nat}
    (M : Fin 3→Fin n→R) (G : Fin 2→Fin n→R) (w : Fin 3→R) (y : Fin f→Fin n→R)
    (T : Fin 3→Fin 5) : Prop :=
  let A : Fin 5→Fin n→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin n→R) M G
  let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>R) w (fun _ : Fin 2=>0)
  ∃ v : Fin 3→R,(∀ t,0<v t) ∧
    (∀ t,W (T t)=0) ∧ coordinates (fun t=>A (T t)) v=(fun _=>0) ∧
    CoordinateIndependent (fun u : Fin 2=>A (T u.succ)) ∧
    (∀ j,(∀ t,T t≠j)→∀ t,dot (A (T t)) (A j)=0) ∧
    (∀ j t,dot (A (T t)) (y j)=0)

private theorem mixedSecondaryTriangleSupport :
    ∀ p q r : Fin 5,p≠q→p≠r→q≠r→
    let J := mixedSecondaryTriangleLabels p q r
    (∀ t,J t≠3 ∧ J t≠4) ∨
    (∃ i : Fin 3,∀ t,∃ u,J t=mixedSecondaryTriangleLabels (Fin.castAdd 2 i) 3 4 u) ∨
    (∃ i j : Fin 3,∃ d : Fin 2,i.val<j.val ∧
      ∀ t,∃ u,J t=mixedSecondaryTriangleLabels (Fin.castAdd 2 i) (Fin.castAdd 2 j) (Fin.natAdd 3 d) u) := by decide

set_option maxHeartbeats 22000000 in
theorem mixed_pair_three_space_short_triangle {n f : Nat}
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (M : Fin 3→Fin (n+7)→R) (G : Fin 2→Fin (n+7)→R) (w : Fin 3→R) (y : Fin f→Fin (n+7)→R)
    (NM : ∀ i j,dot (N i) (M j)=0) (NG : ∀ i j,dot (N i) (G j)=0) (Gi : CoordinateIndependent G)
    (I : Fin 3→Fin (3+(2+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i) :
    let V : Fin (3+(2+f))→Fin (n+7)→R := Fin.addCases M (Fin.addCases G y)
    let wt : Fin (3+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,wt (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∃ i : Fin 3,mixedSecondaryTrianglePacket M G w y (mixedSecondaryTriangleLabels (Fin.castAdd 2 i) 3 4)) ∨
    (∃ i j : Fin 3,∃ d : Fin 2,i.val<j.val ∧
      mixedSecondaryTrianglePacket M G w y (mixedSecondaryTriangleLabels (Fin.castAdd 2 i) (Fin.castAdd 2 j) (Fin.natAdd 3 d))) := by
  intro V wt iz cz bas ex
  let A : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin (n+7)→R) M G
  let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>R) w (fun _ : Fin 2=>0)
  let packet := mixedSecondaryTrianglePacket M G w y
  obtain ⟨J,Ji,zJ,dep,ind,ort,fy,_⟩ :=
    five_active_three_space_circuit_restrict rfl M w G y I Ii c iz cz bas ex (fun bad=>False.elim (by omega))
  change (∀ t,W (J t)=0) at zJ
  change coordinates (fun t=>A (J t)) c=(fun _=>0) at dep
  change (∀ t,CoordinateIndependent (fun u=>A (J (omitFamilyIndex t u)))) at ind
  change (∀ j,(∀ t,J t≠j)→∀ t,dot (A (J t)) (A j)=0) at ort
  change (∀ j t,dot (A (J t)) (y j)=0) at fy
  have J5 t : J t=mixedSecondaryTriangleLabels (J 0) (J 1) (J 2) t := by
    rcases (by decide : ∀ t : Fin 3,t=0∨t=1∨t=2) t with rfl|rfl|rfl <;> rfl
  have give (T : Fin 3→Fin 5) (incl : ∀ t,∃ u,J t=T u) : packet T := by
    obtain ⟨e,v,vp,vz,vi⟩ := contained_full_circuit_reindex A J T Ji
      (fun t=>let ⟨u,h⟩ := incl t; ⟨u,h.symm⟩) c cp dep ind
    let C t := Classical.choose (e t)
    have row t : T t=J (C t) := (Classical.choose_spec (e t)).symm
    exact ⟨v,vp,fun t=>by rw [row];exact zJ _,vz,vi,
      fun j outside t=>by rw [row];exact ort j (fun r h=>let ⟨u,hu⟩ := incl r;outside u (hu.symm.trans h)) (C t),
      fun j t=>by rw [row];exact fy j (C t)⟩
  rcases mixedSecondaryTriangleSupport (J 0) (J 1) (J 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (Ji e))
    (fun e=>(by decide : (0:Fin 3)≠2) (Ji e))
    (fun e=>(by decide : (1:Fin 3)≠2) (Ji e)) with out|⟨i,h⟩|⟨i,j,d,ij,h⟩
  · have nA a (b : Fin 5) : dot (N a) (A b)=0 := Fin.addCases (motive:=fun b=>dot (N a) (A b)=0)
      (fun (b : Fin 3)=>by simpa only [A,Fin.addCases_left] using NM a b)
      (fun (b : Fin 2)=>by simpa only [A,Fin.addCases_right] using NG a b) b
    have out' t (b : Fin 2) : J t≠Fin.natAdd 3 b := by
      rw [J5]
      exact Fin.cases (motive:=fun b=>mixedSecondaryTriangleLabels (J 0) (J 1) (J 2) t≠Fin.natAdd 3 b)
        (out t).1 (fun b=>by have e : b=0 := Subsingleton.elim _ _; subst b; exact (out t).2) b
    have o t b : dot (A (J t)) (G (id b))=0 := by
      simpa only [A,Fin.addCases_right,id_eq] using ort _ (fun t=>out' t b) t
    have cap := three_space_circuit_exterior_capacity N Ni A nA G Gi NG J (ind 0) id
      (fun _ _ e=>e) o
    omega
  · exact Or.inl ⟨i,give _ (fun t=>by rw [J5];exact h t)⟩
  · exact Or.inr ⟨i,j,d,ij,give _ (fun t=>by rw [J5];exact h t)⟩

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
