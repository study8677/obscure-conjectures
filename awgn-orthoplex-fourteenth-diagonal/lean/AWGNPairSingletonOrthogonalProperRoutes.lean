import AWGNPairSingletonNegativeLineCoverRoutes
import AWGNOrthogonalFixedNegativeRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8500000 in
theorem fixed_pair_singleton_orthogonal_proper_routes {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D E : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (eg : good E)
    (ai : Function.Injective A) (da : ∀ i,D≠A i)
    (ba : ∀ i j,B i≠A j) (bd : ∀ i,B i≠D)
    (ea : ∀ i,E≠A i) (ed : E≠D)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0) (dz : ω D=0) (ez : ω E=0)
    (pa : PairCoveringCompactOnFour W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (cA : R) (cp : 0<cA) (opp : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (la : Fin 2→R) (lap : ∀ i,0<la i) (laz : coordinates (fun j=>v (B j)) la=(fun _=>0))
    (wa : pa.weight=0) (wb : 0<pb.weight)
    (r : R) (rp : 0<r) (bv : R) (bv0 : bv≤0) (bvE : pb.val=(fun j=>bv*v E j))
    (pv : ∀ j,pa.val j= -(r*v D j))
    (ep : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v D) (v D)) (eq : dot (v (A 0)) (v D)=0)
    (BP : 0<dot (v (B 0)) (v (B 0)))
    (AB : dot (v (A 0)) (v (B 0))=0) (BD : dot (v (B 0)) (v D)=0)
    (AE : dot (v (A 0)) (v E)=0) (BE : dot (v (B 0)) (v E)=0)
    (DE : dot (v D) (v E)=0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fb : ∀ i j,F i≠B j) (fi : Function.Injective F) (fd : ∀ i,F i≠D)
    (coefF : Fin f→R) (fn : ∀ i,coefF i≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (coefF i*v E j))
    (Epos : 0<dot (v E) (v E)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ γ : Nat→Fin 3→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (HasTargetDotEdges (f+2) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (γ t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) (fun i=>Z (σ t) (F i)))) ∨
      ∃ r : Nat,∃ p : Fin r→Fin n,∃ hp : ∀ t,CoordinateIndependent (fun i=>W (σ t) (p i)),
      ∃ c : R,c<0 ∧
        (let P := fun t=>orthogonalResidual (fun i=>W (σ t) (p i)) (hp t)
          (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (γ t))
         (RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) 0) ∧
         (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (c*v E j))) ∧
        (∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (σ t) (pb.p i)) (pb.h (σ t))
          (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) j) 0) ∧
        (∀ i j,RealConverges (fun t=>Z (σ t) (F i) j) 0)) := by
  intro inv invL vL
  let Ax : Fin 2→Fin (n+4)→R := Fin.cases (v (A 0)) (fun _ : Fin 1=>v (B 0))
  let Ref := joinVectors Ax (fun _ : Fin 1=>v D)
  have AxI : CoordinateIndependent Ax := by
    change CoordinateIndependent (joinVectors (fun _ : Fin 1=>v (A 0)) (fun _ : Fin 1=>v (B 0)))
    exact AwgnFieldProjection.independent_orthogonal_join _ _
      (one_row_independent_of_positive _ ep) (one_row_independent_of_positive _ BP) (fun _ _=>AB)
  have AXD i : dot (Ax i) (v D)=0 := Fin.cases (motive:=fun i=>dot (Ax i) (v D)=0) eq (fun _=>BD) i
  have RI : CoordinateIndependent Ref := AwgnFieldProjection.independent_orthogonal_join _ _ AxI
    (one_row_independent_of_positive _ qp) (fun i _=>AXD i)
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have nor D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geom.2.1 D dg _ (fun t=>inv t D) (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (vL D dg) i
  have RW i j : dot (W0 i) (Ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (Ref j)=0)
    (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases (nor _ (ag 0) i) (fun _=>nor _ (bg 0) i) a)
    (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact nor _ dg i) j
  have ER j : dot (Ref j) (v E)=0 := Fin.addCases (motive:=fun j=>dot (Ref j) (v E)=0)
    (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases AE (fun _=>BE) a)
    (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact DE) j
  have span x (xW : ∀ i,dot (W0 i) x=0) (Ao : dot (v (A 0)) x=0)
      (Dx : dot (v D) x=0) (Bx : ∀ i,dot (v (B i)) x=0) (Ex : dot (v E) x≤0) :
      ∃ c:R,c≤0 ∧ x=(fun j=>c*v E j) :=
    orthogonal_fixed_negative_ray W0 geom.1 Ref RI RW (v E) Epos (nor _ eg) ER x xW
      (fun j=>Fin.addCases (motive:=fun j=>dot (Ref j) x=0)
        (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases Ao (fun _=>Bx 0) a)
        (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact Dx) j) Ex
  exact fixed_pair_singleton_negative_line_cover_routes W W0 WL Z o good s K H Q S G K0 sp fr A B D E
    ag bg dg eg ai da ba bd ea ed v ω bz dz ez pa pb cA cp opp la lap laz wa wb r rp bv bv0 bvE pv ep qp eq
    span F fg fa fb fi fd coefF fn fL Epos invL vL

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
