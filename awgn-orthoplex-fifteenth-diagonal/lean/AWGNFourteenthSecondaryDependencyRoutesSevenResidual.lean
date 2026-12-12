import AWGNFourteenthLastSecondaryTripleTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def LowOneGuardInitialActivationSevenResidual.secondBoundaryDependence {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) : Prop :=
    ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (Ω : R) (x : Fin (n+7)→R)
      (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesOneSites i d) (fun t=>H.stage.θ (σ t))),
      let ρ := fun t=>H.stage.σ (σ t)
      let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (σ t))
      let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
      Ω+coordSize x=1 ∧ RealConverges w Ω ∧ (∀ l,RealConverges (fun t=>w t*pr t l) (x l)) ∧
      (∀ l,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l)) ∧
      (∀ a,dot (P.W0 a) x=0) ∧ (∀ a,dot (B.activatesOneProbes i d a) x=0) ∧
      (∀ a : Fin (B.k j),dot (v (B.A j a.succ)) x=0) ∧
      (∀ D,D∈base→(∀ u,D≠B.activatesOneSites i d u)→ω D=0→dot (v D) x≤0) ∧
      ∃ g a b : R,0≤g ∧ 0≤a ∧ 0≤b ∧ (0<a∨0<b) ∧ (0<a→Ω=0) ∧ (0<b→(P.cov j).pk.weight=0) ∧
        (g=0∨a=0∨b=0) ∧
        ∀ u,g*v (B.D l) u+a*x u+b*(P.cov j).pk.val u=0


set_option maxHeartbeats 18000000 in
theorem LowOneGuardInitialActivationSevenResidual.secondary_dependency_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (dl : d≠l) (sp : ∀ t,0<s t)
    (dep : H.secondGuardedDependence l) :
    H.secondPositiveTriple l ∨ H.secondBoundaryDependence l := by
  classical
  obtain ⟨σ,ss,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,g,a,b,g0,a0,b0,ab,az,bz,rel⟩ := dep
  have bd (zz : g=0∨a=0∨b=0) : H.secondBoundaryDependence l :=
    ⟨σ,ss,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,g,a,b,g0,a0,b0,ab,az,bz,zz,rel⟩
  by_cases gp : 0<g
  · by_cases ap : 0<a
    · by_cases bp : 0<b
      · have Ωz := az ap
        have kz := bz bp
        rw [Ωz,AwgnFieldToolkit.zero_add] at xM
        let A := B.activatesOneSites i d
        let C := B.A j
        let D' := B.D l
        let q := (P.cov j).pk.val
        let e := v D'
        let ρ := fun t=>H.stage.σ (σ t)
        have rs := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
        let Pj := (P.cov j).pk
        let pc := Pj.rebase ρ rs
        let QC := pc.asPrepared (fun t=>sp (ρ t))
        let U := fun t=>coordinates (fun u=>Z (ρ t) (A u)) (H.stage.θ (σ t))
        let V := fun t=>coordinates (fun u=>Z (ρ t) (C u)) (pc.α t)
        let Pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
        let Qr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (QC.p u)) (QC.hp t) (V t)
        let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
        let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr t) 0
        let gf := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (ρ t) D') 0
        have wl : RealConverges w 0 := Ωz ▸ wL
        have qx : dot q x≤0 := by
          rw [dot_comm]
          exact normalized_relative_pair_score_nonpositive _ Pr Qr w u K 0 0 x q
            (two_prepared_blocks_relative_score _ _ P.o (fun D=>D∈base) _ (fun t=>sp (ρ t)) K P.S A C
              (B.am j) H.jdis (fun t=>H.stage.θ (σ t)) pc.α (fun t i=>le_of_lt (pc.ap t i)) pc.am D QC)
            (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
            wl (kz ▸ pc.weightL) (by rw [AwgnFieldToolkit.zero_mul]) xL pc.valL
        have gd i : D'≠A i := Fin.addCases (motive:=fun i=>D'≠A i)
          (fun i=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l _ i)
          (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right,D'] using
            (show B.D l≠B.D d from fun e=>dl (B.di e.symm))) i
        have ex : dot e x≤0 := pol _ (B.dm l) gd (B.dz l)
        have qe : dot q e≤0 :=
          normalized_relative_pair_score_nonpositive _ Qr (fun t=>Z (ρ t) D') u gf K 0 0 q e
            (QC.external_relative D' (B.dm l) (B.da l j))
            (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
            (kz ▸ pc.weightL) (B.dz l ▸ limit_along_strict_steps _ _ (P.iw _ (B.dm l)) ρ rs)
            (by rw [AwgnFieldToolkit.zero_mul]) pc.valL
            (fun k=>limit_along_strict_steps _ _ (P.iv _ (B.dm l) k) ρ rs)
        have xn : ∃ k,x k≠0 := by
          apply Classical.byContradiction
          intro no
          have Z : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
          rw [Z] at xM
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
          grind only
        have en : ∃ k,e k≠0 := by
          apply Classical.byContradiction
          intro no
          let c : Fin B.b→R := fun j=>if j=l then 1 else 0
          have w k : finSum (fun j=>c j*v (B.D j) k)=0 := by
            have D : (fun j=>c j*v (B.D j) k)=(fun _=>0) := by
              funext j
              by_cases jl : j=l
              · subst j
                have ek : e k=0 := Classical.byContradiction (fun h=>no ⟨k,h⟩)
                change c l*e k=0
                rw [ek,AwgnFieldToolkit.mul_zero]
              · simp only [c,jl,ite_false,AwgnFieldToolkit.zero_mul]
            rw [D,AwgnFieldProjection.finSum_zero]
          have Z := B.dd c w l
          simp only [c,ite_true] at Z
          grind only
        have ce k : x k+(b/a)*q k+(g/a)*e k=0 := by
          have H : a*x k+b*q k+g*e k+(0:R)*x k=0 := by
            have E := rel k
            change g*e k+a*x k+b*q k=0 at E
            grind only
          have T := awgn_normalize_quad _ _ _ _ _ _ _ _ ap H
          rwa [awgn_div_zero_num _ ap,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
        have ind := positive_nonacute_triple_independent_pair x q e xn
          (physical_covering_val_nonzero_of_weight_zero Pj kz) en qe qx ex _ _ ce
        exact Or.inl ⟨σ,ss,x,D,kz,xM,wl,xL,xG,b/a,g/a,
          (dual_positive_quantities_nonzero _ _ bp ap).2.2.2,(dual_positive_quantities_nonzero _ _ gp ap).2.2.2,ce,ind⟩
      · exact Or.inr (bd (Or.inr (Or.inr (by grind only))))
    · exact Or.inr (bd (Or.inr (Or.inl (by grind only))))
  · exact Or.inr (bd (Or.inl (by grind only)))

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
