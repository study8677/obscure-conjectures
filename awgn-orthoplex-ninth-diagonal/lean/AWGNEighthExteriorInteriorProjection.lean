import AWGNEighthPhysicalTwoPairsExteriorDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 2000000 in
theorem eighth_exterior_interior_projected_balance {m n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (hw : ∀ t,CoordinateIndependent (W t)) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (s : Nat→R) (K : R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u : Nat→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R)
    (rates : EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u v p q 0 0)
    (bn : ∀ i,dot (W0 i) q=0) (dn : ∀ i,dot (W0 i) (v D)=0)
    (ab : dot (v (A 0)) (v (B 0))=0)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (opA : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (opB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (c d : R) (cp : 0<c) (dp : 0<d)
    (anti : ∀ j,p j= -(c*q j+d*v D j))
    (inde : CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>v D))) :
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    ∃ J : Nat,∃ Θ Γ : Nat→Fin 2→R,∃ lam mu nu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ 0<nu t ∧ lam t+mu t+nu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) c ∧
      RealConverges (fun t=>w (t+J)*(nu t/lam t)/z (t+J)) d ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
      ∀ t,orthogonalResidual (W (t+J)) (hw (t+J))
        (fun j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+
          coordinates (fun i=>Z (t+J) (B i)) (Γ t) j+nu t*Z (t+J) D j)=(fun _=>0) := by
  intro z
  let F := fun t E=>orthogonalResidual (W t) (hw t) (Z t E)
  let aa := fun t (i : Fin 2)=>F t (A i)
  let bb := fun t (i : Fin 2)=>F t (B i)
  let da := fun t (i : Fin 2)=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
  let db := fun t (i : Fin 2)=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
  let eA := fun _ : Fin 1=>v (A 1)
  let eB := fun _ : Fin 1=>v (B 1)
  let g : Fin 2→Fin (n+4)→R := Fin.cases q (fun _ : Fin 1=>v D)
  have e1A : v (A 1)=(fun j=>(-cA)*v (A 0) j) := by funext j;rw [opA];grind only
  have e1B : v (B 1)=(fun j=>(-cB)*v (B 0) j) := by funext j;rw [opB];grind only
  have aaP : 0<dot (v (A 1)) (v (A 1)) := by
    rw [e1A,dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos cAp (AwgnFieldToolkit.mul_pos cAp rates.ownedNonzero.1)
    grind only
  have bbP : 0<dot (v (B 1)) (v (B 1)) := by
    rw [e1B,dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos cBp (AwgnFieldToolkit.mul_pos cBp rates.ownedNonzero.2)
    grind only
  have eiA : CoordinateIndependent eA := one_row_independent_of_positive _ aaP
  have eiB : CoordinateIndependent eB := one_row_independent_of_positive _ bbP
  have ei := AwgnFieldProjection.independent_orthogonal_join eA eB eiA eiB (fun _ _=>by change dot (v (A 1)) (v (B 1))=0;rw [e1A,e1B,dot_scale_left_real,dot_scale_right_real,ab];grind only)
  have Ge i j : dot (g i) (joinVectors eA eB j)=0 := by
    have H : dot (v (A 0)) (g i)=0 ∧ dot (v (B 0)) (g i)=0 := by
      refine Fin.cases (rates.orthLimits _ (Or.inr (Or.inl rfl)))
        (fun _=>rates.orthLimits _ (Or.inr (Or.inr rfl))) i
    rw [dot_comm]
    refine Fin.addCases (m:=1) (n:=1) (fun _=>?_) (fun _=>?_) j
    · simp only [joinVectors,Fin.addCases_left,eA]
      rw [e1A,dot_scale_left_real,H.1,AwgnFieldToolkit.mul_zero]
    · simp only [joinVectors,Fin.addCases_right,eB]
      rw [e1B,dot_scale_left_real,H.2,AwgnFieldToolkit.mul_zero]
  have gg : CoordinateIndependent (joinVectors g (joinVectors eA eB)) :=
    AwgnFieldProjection.independent_orthogonal_join g (joinVectors eA eB) inde ei Ge
  have ident : joinVectors g (joinVectors eA eB)=Fin.cases q (Fin.cases (v D) (joinVectors eA eB)) := by
    funext i
    refine Fin.addCases (m:=2) (n:=2) (fun i=>?_) (fun i=>?_) i
    · refine Fin.cases rfl (fun k=>?_) i
      have A : k=0 := Subsingleton.elim _ _
      subst k
      rfl
    · simp only [joinVectors,Fin.addCases_right]
      have E : Fin.natAdd 2 i=i.succ.succ := Fin.ext (by change 2+i.val=i.val+1+1;omega)
      rw [E,Fin.cases_succ,Fin.cases_succ]
      rfl
  rw [ident] at gg
  have rN i j : dot (W0 j) (Fin.cases q (Fin.cases (v D) (joinVectors eA eB)) i)=0 := by
    refine Fin.cases (bn j) (fun i=>?_) i
    refine Fin.cases (dn j) (fun i=>?_) i
    refine Fin.addCases (m:=1) (n:=1) (fun _=>?_) (fun _=>?_) i
    · simp only [Fin.cases_succ,joinVectors,Fin.addCases_left,eA]
      rw [e1A,dot_scale_right_real,rates.orthOwned.1 j,AwgnFieldToolkit.mul_zero]
    · simp only [Fin.cases_succ,joinVectors,Fin.addCases_right,eB]
      rw [e1B,dot_scale_right_real,rates.orthOwned.2 j,AwgnFieldToolkit.mul_zero]
  obtain ⟨amL,aL,aRate⟩ := rates.fullA rfl
  obtain ⟨bmL,bL,bRate⟩ := rates.fullB rfl
  have aRef (i : Fin 1) j : RealConverges (fun t=>da t i.succ*aa t i.succ j) (eA i j) := by
    have E : i=0 := Subsingleton.elim _ _
    subst i
    exact aL 1 j
  have bRef (i : Fin 1) j : RealConverges (fun t=>db t i.succ*bb t i.succ j) (eB i j) := by
    have E : i=0 := Subsingleton.elim _ _
    subst i
    exact bL 1 j
  obtain ⟨J,Θ,Γ,lam,mu,nu,mass,ratio,ratioY,sums,boxA,boxB,zero⟩ := rotated_dual_simplex_singleton_solve
    W W0 WL rates.orthRows.1 rates.orthRows.2 aa bb
    (fun t i j=>orthogonal_residual_spec (W t) (hw t) (Z t (A i)) j)
    (fun t i j=>orthogonal_residual_spec (W t) (hw t) (Z t (B i)) j)
    α da β db w u ap bp am bm wp up eA eB (fun t=>F t D) z
    (fun t=>compact_weight_positive _ _) (fun t j=>orthogonal_residual_spec (W t) (hw t) (Z t D) j)
    p q (v D) c d cp dp anti rates.fullD aRef bRef amL bmL aRate bRate gg rN
  refine ⟨J,Θ,Γ,lam,mu,nu,mass,ratio,ratioY,sums,boxA,boxB,fun t=>?_⟩
  rw [orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
    weighted_projection_residual_commute,weighted_projection_residual_commute,fixed_frame_residual_scale]
  exact funext (zero t)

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
