import AWGNPhysicalFourInteriorResult
import AWGNEighthFourBalancedUnionLine
import AWGNInteriorPhysicalUnionBalance
import AWGNFourBalancedPhysicalClose
import AWGNBoundedMacroAllScoresEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1500000 in
/-- The strict interior divergent case is closed for the physical frame:
construct a convex four-block macro, then compress its normal to a line. -/
theorem physical_four_interior_line_scores {m n h k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (srcInj : ∀ i j,fourSource A B i=fourSource A B j→i=j)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (old : Fin h→Fin n) (oldOwn : ∀ i,∃ j,o (old i)=A j)
    (ho : ∀ t,CoordinateIndependent (fun i=>W t (old i)))
    (α : Nat→Fin 2→R) (LA w a : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (la0 : ∀ t,0≤LA t) (wp : ∀ t,0<w t) (wl : RealConverges w 0)
    (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (bal : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (oldBudget : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (vA vB : Fin 2→Fin (n+4)→R) (v : Fin (n+4)→R) (c : R) (β : Fin 2→R)
    (cp : 0<c) (opp : ∀ j,vA 1 j= -(c*vA 0 j)) (vAp : 0<dot (vA 0) (vA 0))
    (vN : ∃ j,v j≠0)
    (wi : CoordinateIndependent W0)
    (eh : ∀ i,dot (W0 i) (vA 0)=0) (vNorm : ∀ i,dot (W0 i) v=0)
    (bNorm : ∀ i j,dot (W0 j) (vB i)=0)
    (perp : ∀ i,dot (vA 0) (vB i)=0)
    (det : 0<dot (vB 0) (vB 0)*dot (vB 1) (vB 1)-dot (vB 0) (vB 1)*dot (vB 0) (vB 1))
    (bp : ∀ i,0<β i) (decomp : ∀ j,v j= -(β 0*vB 0 j+β 1*vB 1 j))
    (weight : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (value : CentroidBlock m→Fin (n+4)→R)
    (wt0 : ∀ t D,0≤weight t D)
    (wtL : ∀ D,good D→RealConverges (fun t=>weight t D) (ω D))
    (valL : ∀ D,good D→∀ j,RealConverges (fun t=>weight t D*Z t D j) (value D j))
    (mass : ∀ D,good D→ω D+coordSize (value D)=1)
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i))
    (Fd : ∀ i j,F i≠fourSource A B j) (f : Fin k→Fin (n+4)→R)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0)
    (fe : ∀ i,dot (vA 0) (f i)=0)
    (fb : ∀ i j,dot (vB j) (f i)=0) :
    let u := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (old i)) (ho t) (U t)
    let Aa := fun t i=>orthogonalResidual (fun j=>W t (old j)) (ho t) (Z t (A i))
    (∀ i j,RealConverges (fun t=>u t (A i)*Z t (A i) j) (vA i j)) →
    (∀ i j,RealConverges (fun t=>u t (B i)*Z t (B i) j) (vB i j)) →
    (∀ i,RealConverges (fun t=>u t (B i)) 0) →
    (∀ j,RealConverges (fun t=>w t*P t j) (v j)) →
    (∀ t,dot (Aa t 0) (P t)=0) →
    (∀ t i,realAbs (dot (U t) (Z t (B i))-dot (P t) (Z t (B i)))≤a t*(K-dot (U t) (Z t (B i)))) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 4→R,
      (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      TargetMacroLimitEdges k
        (fun t=>coordinates (fun j=>Z (σ t) (fourSource A B j)) (γ t)) (fun t i=>Z (σ t) (F i)) := by
  intro u U P Aa aL bL uw pL first err
  obtain ⟨l,p,ρ,po,pi,co,h1,J,γ,γ0,γ1,eL,xL,e0,x0,cost⟩ :=
    interior_physical_union_balance W W0 WL Z o good A B ag bg srcInj s K H Q S G K0
      frame old oldOwn ho α LA w a ap am la0 wp wl a0 al bal oldBudget vA vB v c β cp opp
      vAp vN vNorm perp det bp decomp aL bL uw pL first err
  let X := fun t i=>Z t (fourSource A B i)
  let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (h1 t) (X t i)
  let RefE := fun t j=>u t (A 0)*Aa t 0 j
  let RefB := fun t i j=>u t (B i)*Y t (Fin.natAdd 2 i) j
  let sh := fun t=>t+J
  have ML (f : Nat→R) (x : R) (hh : RealConverges f x) := convergence_after_common_tail _ _ hh J
  have srcGood i : good (fourSource A B i) :=
    Fin.addCases (m:=2) (n:=2) (fun i=>by simpa only [fourSource_left] using ag i)
      (fun i=>by simpa only [fourSource_right] using bg i) i
  let U4 := fun t=>coordinates (X (sh t)) (γ t)
  have E t : orthogonalResidual (fun i=>W (sh t) (p i)) (h1 (sh t)) (U4 t)=coordinates (Y (sh t)) (γ t) := by
    unfold U4
    rw [weighted_projection_residual_commute]
  obtain ⟨J',σ,ss,nz⟩ := four_balanced_physical_union_line (fun t=>W (sh t)) W0
    (fun i j=>ML _ _ (WL i j)) (fun t=>Z (sh t)) o good (fourSource A B) srcGood srcInj
    (fun t=>s (sh t)) K H Q S G (fun t=>sp (sh t))
    (physical_mixed_frame_tail_shift Z W o good s K H Q S G J frame)
    p ρ pi po co (fun t=>h1 (sh t)) γ γ0 γ1 cost
    (fun t=>RefE (sh t)) (fun t=>RefB (sh t) 0) (fun t=>RefB (sh t) 1) (vA 0) (vB 0) (vB 1)
    wi eh (bNorm 0) (bNorm 1) vAp (perp 0) (perp 1) det
    (fun j=>ML _ _ (eL j)) (fun j=>ML _ _ (xL 0 j)) (fun j=>ML _ _ (xL 1 j))
    (fun t=>weight (sh t)) ω value (fun t=>wt0 (sh t)) (fun D dg=>ML _ _ (wtL D dg))
    (fun D dg j=>ML _ _ (valL D dg j)) mass F fg Fd f (fun i j=>ML _ _ (fL i j)) fn fe (fun i=>fb i 0) (fun i=>fb i 1)
    (fun t=>by change dot (RefE (sh t)) (orthogonalResidual _ _ (U4 t))=0;rw [E];exact e0 t)
    (fun t=>by change dot (RefB (sh t) 0) (orthogonalResidual _ _ (U4 t))=0;rw [E];exact x0 t 0)
    (fun t=>by change dot (RefB (sh t) 1) (orthogonalResidual _ _ (U4 t))=0;rw [E];exact x0 t 1)
  let τ := fun t=>σ t+J'+J
  have TS : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.add_lt_add_right (ss t) J') J
  exact ⟨τ,TS,fun t=>γ (σ t+J'),fun t i=>AwgnFieldToolkit.le_of_lt (γ0 _ _),fun t=>γ1 _,nz⟩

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
