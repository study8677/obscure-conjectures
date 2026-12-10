import AWGNOwnResidualCrossFrameBudget
import AWGNPhysicalWeightedDeficitTail
import AWGNActualMixedPairSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_of_lt)

/-- Weighted pair deficits, rather than a common raw-profile majorizer,
suffice to transfer projection scores for any number of macro sources. -/
theorem physical_weighted_deficit_projection_with_axis_and_coefficient_rate {m n r a d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (A : Fin a→CentroidBlock m) (good : CentroidBlock m→Prop)
    (ag : ∀ i,good (A i)) (ainj : ∀ i j,A i=A j→i=j)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (p : Fin r→Fin n) (ρ : Fin r→Fin a) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i))
    (hi : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin a→R) (γ0 : ∀ t i,0<γ t i) (γ1 : ∀ t,finSum (γ t)=1)
    (D : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0) :
    let E := fun t i=>W t (p i)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (E t) (hi t) (U t)
    ∃ u b M : Nat→R, (∀ t,0≤M t) ∧ RealConverges M 0 ∧ (∀ t,0≤u t) ∧ (∀ t,0≤b t) ∧ RealConverges u 0 ∧
      RealConverges (fun t=>b t/s t) S ∧
      (∀ D,good D→RealConverges (fun t=>b t*centroidRawProfile (Z t D)) 0) ∧
    ∃ N,∀ t,N≤t→
      (∀ D,good D→(∀ j,D≠A j)→dot (U t) (Z t D)≤K ∧
        realAbs (dot (U t) (Z t D)-dot (P t) (Z t D))≤u t*(K-dot (U t) (Z t D))) ∧
      (∀ i,(∀ j,o i≠A j)→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Z t (o i)))) ∧
      (∀ i,s t*realAbs (projectionCoefficients (E t) (hi t) (U t) i)≤M t*γ t (ρ i)) := by
  intro E U P
  obtain ⟨shr,_,_,_,S0,G0,og,_,_,own0,same,_,_,_,gs,xs,cap⟩ := frame
  let cost := fun t=>weightedDeficitCost (fun i=>Z t (A i)) (γ t) (s t) K
  let rhs := fun t=>S*(a:R)*cost t
  let loss := fun t=>2*rhs t*S*(r:R)
  let ext := fun t=>s t*(S+2*rhs t*G*(r:R))
  have capA t i j (ne : i≠j) : dot (Z t (A i)) (Z t (A j))≤K :=
    cap t _ _ (ag i) (ag j) (fun E=>ne (ainj _ _ E))
  have axis t i j : axisDefect (E t) i j=axisDefect (W t) (p i) (p j) := by
    by_cases h : i=j
    · subst j;simp [E,axisDefect]
    · have hh : p i≠p j := fun z=>h (pi _ _ z)
      simp [E,axisDefect,h,hh]
  have gram t i j : realAbs (axisDefect (E t) i j)≤
      G*(s t*s t)*zeroSelfDeficit (fun i=>Z t (A i)) K (ρ i) (ρ j) := by
    rw [axis]
    by_cases h : ρ i=ρ j
    · have jj : o (p i)=o (p j) := by rw [po,po,h]
      rw [same _ _ _ jj,zeroSelfDeficit,ite_eq_left h]
      simp [realAbs,AwgnFieldToolkit.mul_zero]
    · have ne : o (p i)≠o (p j) := by rw [po,po];exact fun e=>h (ainj _ _ e)
      have Q := gs t _ _ ne
      rw [zeroSelfDeficit,ite_eq_right h]
      rwa [po,po] at Q
  have row t i j : realAbs (dot (E t i) (Z t (A j)))≤
      S*s t*zeroSelfDeficit (fun i=>Z t (A i)) K (ρ i) j := by
    by_cases h : ρ i=j
    · have ss : o (p i)=A j := by rw [po,h]
      change realAbs (dot (W t (p i)) (Z t (A j)))≤_
      rw [own0 t _ _ (ag j) ss,zeroSelfDeficit,ite_eq_left h]
      simp [realAbs,AwgnFieldToolkit.mul_zero]
    · have ne : o (p i)≠A j := by rw [po];exact fun e=>h (ainj _ _ e)
      have Q := xs t _ _ (ag j) ne
      rw [zeroSelfDeficit,ite_eq_right h]
      rwa [po] at Q
  have budget t := physical_weighted_deficit_row_budget (E t) (fun i=>Z t (A i)) ρ (γ t) (s t) K G S
    (le_of_lt (sp t)) G0 S0 (γ0 t) (capA t) (gram t) (row t)
  have CL : RealConverges cost 0 := weightedDeficitCost_limit _ _ _ _ D
  have RL : RealConverges rhs 0 := by
    have L := limit_mul _ _ _ _ (limit_const (S*(a:R))) CL
    rwa [AwgnFieldToolkit.mul_zero] at L
  have R0 t : 0≤rhs t := mul_nonneg (mul_nonneg S0 (nat_real_nonnegative _)) (budget t).1
  have Rn := nat_real_nonnegative r
  have loss0 t : 0≤loss t := mul_nonneg (mul_nonneg (mul_nonneg (by grind only) (R0 t)) S0) Rn
  have ext0 t : 0≤ext t := by
    have X := mul_nonneg (mul_nonneg (mul_nonneg (by grind only : (0:R)≤2) (R0 t)) G0) Rn
    exact mul_nonneg (le_of_lt (sp t)) (by grind only)
  have mulL (val : R) : RealConverges (fun t=>2*rhs t*val*(r:R)) 0 := by
    have L := limit_mul _ _ _ _ (limit_const (2*val*(r:R))) RL
    rw [AwgnFieldToolkit.mul_zero] at L
    have Q : (fun t=>(2*val*(r:R))*rhs t)=(fun t=>2*rhs t*val*(r:R)) := by funext t;grind only
    rwa [Q] at L
  have bL (D : CentroidBlock m) (dg : good D) : RealConverges (fun t=>ext t*centroidRawProfile (Z t D)) 0 := by
    have L := limit_add _ _ _ _ (limit_const S) (mulL G)
    rw [AwgnFieldToolkit.add_zero] at L
    have B := limit_mul _ _ _ _ L (shr D dg)
    rw [AwgnFieldToolkit.mul_zero] at B
    have eq : (fun t=>(S+2*rhs t*G*(r:R))*(s t*centroidRawProfile (Z t D)))=
      (fun t=>ext t*centroidRawProfile (Z t D)) := by funext t;dsimp [ext];grind only
    rwa [eq] at B
  have EL := limit_mul _ _ _ _ (limit_const (G*(r:R))) CL
  rw [AwgnFieldToolkit.mul_zero] at EL
  obtain ⟨J,JH⟩ := EL (1/2) (by grind only)
  have extL : RealConverges (fun t=>ext t/s t) S := by
    have eq t : ext t/s t=S+2*rhs t*G*(r:R) := by
      have sn : s t≠0 := by have T:=sp t;grind only
      have V := AwgnFieldToolkit.div_mul_cancel (a:=ext t) sn
      have T := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) sn
      have E : ext t=s t*(S+2*rhs t*G*(r:R)) := rfl
      have J := congrArg (fun u:R=>u*(1/s t)) V
      grind only
    simpa only [eq,AwgnFieldToolkit.add_zero] using limit_add _ _ _ _ (limit_const S) (mulL G)
  let M := fun t=>2*rhs t
  have M0 t : 0≤M t := mul_nonneg (by grind only) (R0 t)
  have ML : RealConverges M 0 := by
    have H := limit_mul _ _ _ _ (limit_const 2) RL
    simpa only [M,AwgnFieldToolkit.mul_zero] using H
  refine ⟨loss,ext,M,M0,ML,loss0,ext0,mulL S,extL,bL,J,fun t jt=>?_⟩
  have eSmall : (G*(r:R))*cost t≤1/2 := by have L:=(JH t jt).1;dsimp [cost];grind only
  obtain ⟨score,extA⟩ := second_normalized_union_transfer (E t) (hi t)
    (fun i=>Z t (A i)) (γ t) ρ (U t) (fun j=>γ t (ρ j)) 1 (s t) (rhs t) (G*(r:R)*cost t) G S K
    (by grind only) (sp t) (R0 t) G0 S0 (γ0 t) (γ1 t)
    (fun _=>by rw [Lean.Grind.Semiring.one_mul])
    (fun _=>by rw [Lean.Grind.Semiring.one_mul])
    (budget t).2.2 eSmall (budget t).2.1
  have UC (D : CentroidBlock m) (dg : good D) (dn : ∀ i,D≠A i) : dot (U t) (Z t D)≤K := by
    rw [dot_comm]
    unfold U
    rw [AwgnFieldProjection.dot_coordinates]
    have A := AwgnFieldProjection.finSum_le (fun i=>γ t i*dot (Z t D) (Z t (A i))) (fun i=>K*γ t i) (fun i=>by
      have M := cap t _ _ dg (ag i) (dn i)
      have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left M (le_of_lt (γ0 t i))
      grind only)
    rwa [AwgnFieldProjection.finSum_scale,γ1,Lean.Grind.Semiring.mul_one] at A
  refine ⟨?_,?_,?_⟩
  · intro D dg dn
    refine ⟨UC D dg dn,score (Z t D) (fun j=>cap t _ _ (ag j) dg (Ne.symm (dn j))) ?_⟩
    intro j
    have ne : o (p j)≠D := by rw [po];exact Ne.symm (dn _)
    have J := xs t (p j) D dg ne
    rwa [po] at J
  · intro i dn
    apply extA (Z t (o i)) (W t i)
    · exact fun j=>cap t _ _ (ag j) (og i) (Ne.symm (dn j))
    · intro j
      have J := xs t i (A j) (ag j) (dn j)
      rwa [dot_comm (Z t (o i))] at J
    · intro j
      have ne : o i≠o (p j) := by rw [po];exact dn _
      have ij : i≠p j := fun e=>ne (congrArg o e)
      have J := gs t i (p j) ne
      have F : axisDefect (W t) i (p j)= -(dot (W t i) (E t j)) := by
        unfold axisDefect E
        rw [ite_eq_right ij]
        grind only
      rw [F,po,dot_comm (Z t (o i))] at J
      have A : realAbs (-(dot (W t i) (E t j)))=realAbs (dot (W t i) (E t j)) := by
        unfold realAbs;split <;> split <;> grind only
      rwa [A] at J
  · let v := fun i=>s t*dot (E t i) (U t)
    let x := fun i=>s t*projectionCoefficients (E t) (hi t) (U t) i
    have v0 i : realAbs (v i)≤rhs t*γ t (ρ i) := by
      dsimp [v]
      rw [site_abs_mul_nonnegative _ _ (le_of_lt (sp t))]
      exact (budget t).2.2 i
    have eq i : x i=v i+finSum (fun j=>axisDefect (E t) i j*x j) := by
      have H := weighted_projection_solve_defect (E t) (hi t) (U t) i
      have Q := congrArg (fun u:R=>s t*u) H
      have e : (fun j=>axisDefect (E t) i j*x j)=
          (fun j=>s t*(axisDefect (E t) i j*projectionCoefficients (E t) (hi t) (U t) j)) := by
        funext j;dsimp [x];grind only
      rw [e,AwgnFieldProjection.finSum_scale]
      dsimp [x,v]
      grind only
    have K := weighted_row_contraction_solve (fun i=>γ t (ρ i)) v x (axisDefect (E t))
      (G*(r:R)*cost t) (rhs t) (fun i=>γ0 t (ρ i)) v0 eSmall (budget t).2.1 eq
    intro i
    have B := K i
    dsimp only [v,x] at B
    rwa [site_abs_mul_nonnegative _ _ (le_of_lt (sp t))] at B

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
