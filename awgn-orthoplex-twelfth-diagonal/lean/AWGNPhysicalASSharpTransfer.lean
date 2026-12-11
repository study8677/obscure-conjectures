import AWGNPhysicalASCorrectedProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg)

set_option maxHeartbeats 4400000 in
theorem physical_AS_sharp_transfer {m n d a b ra rb : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ j,good (B j)) (AB : ∀ i j,A i≠B j)
    (p : Fin (ra+rb)→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (pa : ∀ i,o (p (Fin.castAdd rb i))=A (oa i)) (pb : ∀ j,o (p (Fin.natAdd ra j))=B (ob j))
    (hi : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (ha : ∀ t,CoordinateIndependent (fun i : Fin ra=>W t (p (Fin.castAdd rb i))))
    (hb : ∀ t,CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd ra j))))
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R) (lam mu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t j,0<β t j)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t j,0≤γ t j)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (lowA : ∀ t i,lam t*α t i≤2*θ t i) (lowB : ∀ t j,mu t*β t j≤2*γ t j)
    (domA : ∀ t i,θ t i≤2*lam t*α t i) (domB : ∀ t j,γ t j≤2*mu t*β t j) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun j=>β t j*N t (B j))
    let U := fun t=>coordinates (X t) (θ t)
    let V := fun t=>coordinates (Y t) (γ t)
    let Wp := fun t i=>W t (p i)
    let P := fun t=>orthogonalResidual (fun i : Fin ra=>Wp t (Fin.castAdd rb i)) (ha t) (U t)
    let Rb := fun t=>orthogonalResidual (fun j : Fin rb=>Wp t (Fin.natAdd ra j)) (hb t) (V t)
    let Pre := fun t j=>P t j+Rb t j
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    (∀ t i,N t (A i)≤LA t*α t i) →
    (∀ t j,N t (B j)≤LB t*β t j) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    (∃ J,∀ t,J≤t→0<D t) →
    (∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) →
    (∀ j,RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t j*β t j))) 0) →
    let Xall : Nat→Fin (a+b)→Fin d→R := fun t=>Fin.addCases (X t) (Y t)
    let weights : Nat→Fin (a+b)→R := fun t=>Fin.addCases (θ t) (γ t)
    let RAW := fun t=>coordinates (Xall t) (weights t)
    let P_AS := fun t=>orthogonalResidual (Wp t) (hi t) (Pre t)
    let outside := fun C=>good C ∧ (∀ i,C≠A i) ∧ (∀ j,C≠B j)
    ∃ J : Nat,∃ aerr eaxis : Nat→R,
      (∀ t,0≤aerr t) ∧ RealConverges aerr 0 ∧ (∀ t,0≤eaxis t) ∧ RealConverges eaxis S ∧
      (∀ t,orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J)) (P_AS (t+J))=
        orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J)) (RAW (t+J))) ∧
      (∀ t i,dot (W (t+J) (p i)) (P_AS (t+J))=0) ∧
      (∀ t C,outside C→dot (RAW (t+J)) (Z (t+J) C)≤K ∧
        realAbs (dot (RAW (t+J)) (Z (t+J) C)-dot (P_AS (t+J)) (Z (t+J) C))≤
          aerr t*(K-dot (RAW (t+J)) (Z (t+J) C))) ∧
      ∀ t i,outside (o i)→realAbs (dot (W (t+J) i) (P_AS (t+J)))≤
        (s (t+J)*eaxis t)*(K-dot (RAW (t+J)) (Z (t+J) (o i))) := by
  intro N X Y PA PB U V Wp P Rb Pre D NA NB la lb pos restA restB Xall weights RAW P_AS outside
  have fa : PhysicalMixedFrameTail Z W o good s K H Q S G := frame
  obtain ⟨J,e,e0,eL,w0,mass,representation,budget⟩ :=
    physical_AS_corrected_projection W Z o good s K H Q S G fa A B ag bg AB p pi oa ob pa pb hi ha hb
      α θ β γ lam mu LA LB sp lp mp αp βp α1 β1 θ0 γ0 LA0 LB0 sum lowA lowB domA domB NA NB la lb pos restA restB
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own,same,gc,xc,sm,gs,xs,cap⟩ := frame
  let ρ : Fin (ra+rb)→Fin (a+b) := Fin.addCases (fun i=>Fin.castAdd b (oa i)) (fun j=>Fin.natAdd a (ob j))
  let c0 : Nat→Fin (ra+rb)→R := fun t=>Fin.addCases
    (projectionCoefficients (fun i : Fin ra=>Wp t (Fin.castAdd rb i)) (ha t) (U t))
    (projectionCoefficients (fun i : Fin rb=>Wp t (Fin.natAdd ra i)) (hb t) (V t))
  let c := fun t i=>c0 t i+projectionCoefficients (Wp t) (hi t) (Pre t) i
  let err := fun t=>((ra+rb:Nat):R)*S*e t
  let ax := fun t=>S+((ra+rb:Nat):R)*G*e t
  have n0 : 0≤(((ra+rb:Nat):R)) := nat_real_nonnegative _
  have ax0 t : 0≤ax t := by
    have h := mul_nonneg (mul_nonneg n0 G0) (e0 t)
    dsimp [ax]
    grind only
  have axL : RealConverges ax S := by
    have H := limit_add _ _ _ _ (limit_const S) (dual_scale_const_limit _ (((ra+rb:Nat):R)*G) eL)
    simpa only [AwgnFieldToolkit.add_zero] using H
  have label t i : Xall t (ρ i)=Z t (o (p i)) := by
    refine Fin.addCases (motive:=fun i=>Xall t (ρ i)=Z t (o (p i))) (fun i=>?_) (fun j=>?_) i
    · simp only [ρ,Xall,Fin.addCases_left,pa,X]
    · simp only [ρ,Xall,Fin.addCases_right,pb,Y]
  have ext_ne (C : CentroidBlock m) (out : outside C) : ∀ j,o (p j)≠C := by
    intro i
    exact Fin.addCases (motive:=fun i=>o (p i)≠C)
      (fun j=>by rw [pa];exact Ne.symm (out.2.1 _))
      (fun j=>by rw [pb];exact Ne.symm (out.2.2 _)) i
  have ext_cap t C (out : outside C) j : dot (Xall t j) (Z t C)≤K := by
    exact Fin.addCases (motive:=fun j=>dot (Xall t j) (Z t C)≤K)
      (fun i=>by simp only [Xall,Fin.addCases_left];exact cap t _ _ (ag i) out.1 (Ne.symm (out.2.1 i)))
      (fun i=>by simp only [Xall,Fin.addCases_right];exact cap t _ _ (bg i) out.1 (Ne.symm (out.2.2 i))) j
  refine ⟨J,err,ax,fun t=>mul_nonneg (mul_nonneg n0 S0) (e0 t),
    dual_scale_const_limit _ (((ra+rb:Nat):R)*S) eL,ax0,axL,fun t=>?_,fun t i=>?_,fun t C out=>?_,fun t i out=>?_⟩
  · have h := (two_own_projection_representation (Wp (t+J)) (hi (t+J)) (ha (t+J)) (hb (t+J)) (U (t+J)) (V (t+J))).2.1
    have F : RAW (t+J)=(fun j=>U (t+J) j+V (t+J) j) := by
      have H := coordinates_of_two_row_parts (Xall (t+J)) (θ (t+J)) (γ (t+J))
      simpa only [RAW,weights,Xall,Fin.addCases_left,Fin.addCases_right,U,V] using H
    have G := orthogonal_residual_absorbs_source_rows (W (t+J)) (hW (t+J)) p (Wp (t+J)) (hi (t+J)) (fun _=>rfl)
      (fun j=>U (t+J) j+V (t+J) j)
    change orthogonalResidual (W (t+J)) (hW (t+J)) (P_AS (t+J))=_
    rw [show P_AS (t+J)=orthogonalResidual (Wp (t+J)) (hi (t+J)) (Pre (t+J)) from rfl,h,G,←F]
  · exact orthogonal_residual_spec (Wp (t+J)) (hi (t+J)) _ i
  · have h := sharp_merged_exterior_score (Xall (t+J)) (Wp (t+J)) (Z (t+J) C)
      ρ (weights (t+J)) (c (t+J)) (s (t+J)) (e t) S K (s0 _) (e0 t) S0 (w0 t) (mass t)
      (ext_cap _ _ out) (budget t) (fun i=>by rw [label];exact xs _ _ _ out.1 (ext_ne _ out i))
    change _ ∧ realAbs (dot (RAW (t+J)) (Z (t+J) C)-dot (fun j=>RAW (t+J) j-coordinates (Wp (t+J)) (c (t+J)) j) (Z (t+J) C))≤_ at h
    rwa [←representation t] at h
  · have axraw j : realAbs (dot (W (t+J) i) (Xall (t+J) j))≤
        (S*s (t+J))*(K-dot (Xall (t+J) j) (Z (t+J) (o i))) := by
      refine Fin.addCases (motive:=fun j=>realAbs (dot (W (t+J) i) (Xall (t+J) j))≤(S*s (t+J))*(K-dot (Xall (t+J) j) (Z (t+J) (o i)))) (fun j=>?_) (fun j=>?_) j
      · simp only [Xall,Fin.addCases_left]
        rw [dot_comm (X (t+J) j)]
        exact xs _ _ _ (ag j) (out.2.1 j)
      · simp only [Xall,Fin.addCases_right]
        rw [dot_comm (Y (t+J) j)]
        exact xs _ _ _ (bg j) (out.2.2 j)
    have gx j : realAbs (dot (W (t+J) i) (Wp (t+J) j))≤
        (G*(s (t+J)*s (t+J)))*(K-dot (Xall (t+J) (ρ j)) (Z (t+J) (o i))) := by
      have ne := Ne.symm (ext_ne _ out j)
      have index : i≠p j := fun h=>ne (congrArg o h)
      have eq : axisDefect (W (t+J)) i (p j)= -(dot (W (t+J) i) (Wp (t+J) j)) := by
        unfold Wp
        simp only [axisDefect,index,ite_false]
        grind only
      have H := gs (t+J) i (p j) ne
      rw [eq,dot_comm (Z (t+J) (o i))] at H
      rw [label]
      unfold realAbs at *
      split at H <;> split <;> grind only
    have h := sharp_merged_exterior_axis (Xall (t+J)) (Wp (t+J)) (Z (t+J) (o i)) (W (t+J) i)
      ρ (weights (t+J)) (c (t+J)) (s (t+J)) (e t) S G K (s0 _) (e0 t) G0 (w0 t) (mass t)
      (ext_cap _ _ out) (budget t) axraw gx
    change realAbs (dot (W (t+J) i) (fun j=>RAW (t+J) j-coordinates (Wp (t+J)) (c (t+J)) j))≤_ at h
    rwa [←representation t] at h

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
