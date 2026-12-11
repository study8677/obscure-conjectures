import AWGNPreparedFamilyRelativeScores
import AWGNBoundedAnyFamilyFullPolarCone
import AWGNGuardFullNormalSpanning
import AWGNPreparedFamilyFullGuardPolarRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 10000000 in
theorem prepared_block_family_last_guard_routes {m n h k f : Nat} (a : Fin k→Nat)
    (W : Nat→Fin n→Fin (h+1)→R) (Z : Nat→CentroidBlock m→Fin (h+1)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (sp : ∀ t,0<s t)
    (A : (i : Fin k)→Fin (a i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin k)→Fin (a i)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j u,F i≠A j u)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K)
    (y : Fin f→Fin (h+1)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (H : Fin h→Fin (h+1)→R) (HI : CoordinateIndependent H)
    (D : Fin (h+1)→R) (dp : 0<dot D D) (orth : ∀ i,dot (H i) D=0)
    (Ω : Fin k→R) (x : Fin k→Fin (h+1)→R)
    (mass : ∀ i,Ω i+coordSize (x i)=1)
    (xn : ∀ i j,dot (H i) (x j)=0) (yn : ∀ i j,dot (H i) (y j)=0)
    (xp : ∀ i,dot D (x i)≤0) (yp : ∀ i,dot D (y i)≤0) :
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    let Rf := fun t i=>orthogonalResidual (fun j=>W t ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0
    (∀ i,RealConverges (fun t=>w t i) (Ω i)) →
    (∀ i j,RealConverges (fun t=>w t i*Rf t i j) (x i j)) →
    HasTargetDotEdges (k+f) (fun t=>Fin.addCases (U t) (fun i=>Z t (F i))) ∨
    ∃ (sel : Fin k) (c : R),0<c ∧ Ω sel=0 ∧ x sel=(fun j=> -(c*D j)) ∧
      (∀ i,i≠sel→Ω i=1 ∧ x i=(fun _=>0) ∧ ∀ j,RealConverges (fun t=>Rf t i j) 0) ∧
      (∀ i,y i=(fun _=>0) ∧ ∀ j,RealConverges (fun t=>Z t (F i) j) 0) := by
  intro U Rf w wL xL
  let V := fun _ : Fin 1=>D
  have vi : CoordinateIndependent V := one_row_independent_of_positive _ dp
  have off (i j : Fin 1) (ne : i≠j) : dot (V i) (V j)≤0 := (ne (Subsingleton.elim _ _)).elim
  rcases prepared_block_family_full_guard_polar_routes a W Z o good s K S sp A ag aa α αp αm P F fg fa cap
    y yL H HI V vi (fun i _=>orth i) off Ω x mass xn yn (fun _=>xp) (fun _=>yp) wL xL with
    win|⟨sel,sz,c,_,cx,⟨u,up⟩,_,ort,fw⟩
  · exact Or.inl win
  have cp : 0<c 0 := by simpa only [show u=(0:Fin 1) from Subsingleton.elim _ _] using up
  have ex : x sel=(fun j=> -(c 0*D j)) := by
    rw [cx];funext j
    simp only [V,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have atAll (j : Fin 1) : 0<c j := by simpa only [show j=(0:Fin 1) from Subsingleton.elim _ _] using cp
  refine Or.inr ⟨sel,c 0,cp,sz,ex,?_,?_⟩
  · intro i ne
    have z := full_normal_guard_orthogonal_zero H HI V vi (fun j _=>orth j) off (x i)
      (fun j=>xn j i) (fun j=>ort j (atAll j) i (Ne.symm ne))
    have m := mass i
    have zz : coordSize (fun _ : Fin (h+1)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rw [z,zz,AwgnFieldToolkit.add_zero] at m
    refine ⟨m,z,fun j=>?_⟩
    have pos : 0<Ω i := by grind only
    have rr := recovery_limit_when_weight_positive _ _ _ _ pos (wL i) (xL i j)
    have e : x i j/Ω i=0 := by rw [congrFun z j,m];grind only
    rwa [e] at rr
  · intro i
    have z := full_normal_guard_orthogonal_zero H HI V vi (fun j _=>orth j) off (y i)
      (fun j=>yn j i) (fun j=>fw j (atAll j) i)
    exact ⟨z,fun j=>by rw [←congrFun z j];exact yL i j⟩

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
