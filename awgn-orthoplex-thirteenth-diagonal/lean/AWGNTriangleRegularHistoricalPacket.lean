import AWGNTriangleRegularHistoricalRooms
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9800000 in
theorem triangle_regular_historical_packet {m n r d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (α lam : Nat→Fin 3→R) (den LA : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (LA0 : ∀ t,0≤LA t) (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (dp : ∀ t,0<den t)
    (v : CentroidBlock m→Fin d→R) (x : Fin d→R) (l : Fin 3→R)
    (lp : ∀ i,0<l i) (ll : ∀ i,RealConverges (fun t=>lam t i) (l i))
    (lamP : ∀ t i,0<lam t i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (xp : 0<dot x x) (xn : ∀ i,dot (W0 i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun j=>W t (p j)) (hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    let hw := frame.2.2.2.2.2.2.2.1
    let X := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
    let NA := fun t i=>centroidRawProfile (Z t (A i))
    (∀ t i,α t i=lam t i*inv t (A i)/den t) →
    (∀ i j,RealConverges (fun t=>inv t (A i)*Z t (A i) j) (v (A i) j)) →
    (∀ i j,RealConverges (fun t=>inv t (B i)*Z t (B i) j) (v (B i) j)) →
    (∀ i,RealConverges (fun t=>inv t (B i)) 0) →
    RealConverges q 0 →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i))) (fun t=>dot (P t) (Z t (B i))) K) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ g : Nat→R, ∃ D : Nat→Fin 2→Fin 3→R,
      (∀ t,0<g t) ∧ RealConverges (fun t=>g t/q (σ t)) 0 ∧
      RealConverges (fun t=>s (σ t)/g t) 0 ∧
      (∀ i,RealConverges (fun t=>s (σ t)/(g t*α (σ t) i)) 0) ∧
      (∀ i j,RealConverges (fun t=>coordinates (X (σ t)) (D t i) j) (v (A i.succ) j)) ∧
      (∀ i j,∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (D t i j/(g t*α (σ t) j))≤C) ∧
      (∀ j,RealConverges (fun t=>q (σ t)*orthogonalResidual (W (σ t)) (hw (σ t)) (U (σ t)) j) (x j)) ∧
      (∀ i,RealConverges (fun t=>q (σ t)*inv (σ t) (B i)*(K-dot (U (σ t)) (Z (σ t) (B i)))) (-(dot x (v (B i))))) ∧
      (∀ i j,NestedPairCoarseGauges (fun t=>s (σ t)) (fun t=>α (σ t) i) (fun t=>α (σ t) j)
        (fun t=>NA (σ t) i) (fun t=>NA (σ t) j)) ∧
      RealConverges (fun t=>s (σ t)*s (σ t)*LA (σ t)) 0 := by
  classical
  intro inv U P q hw X NA de Araw Braw BL qL pL rel
  have qp t : 0<q t := compact_weight_positive _ _
  have xp' : ∃ j,x j≠0 := by
    by_cases H : ∃ j,x j≠0
    · exact H
    · have E : x=(fun _=>0) := funext (fun j=>by by_cases J : x j=0; exact J; exact False.elim (H ⟨j,J⟩))
      have J := xp
      rw [E] at J
      have Z : dot (fun _ : Fin d=>(0:R)) (fun _=>0)=0 := by
        unfold dot; simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
      rw [Z] at J
      grind only
  obtain ⟨Xa,_,Xq,Zroom,Sroom,_⟩ := physical_triangle_full_normalizer W W0 WL Z o good s K H Q S G frame
    p hp A (B 0) ag (bg 0) α lam den q dp qp (fun i=>v (A i)) x (v (B 0)) l
    lp ll lamP lm lz xp' xn de Araw (Braw 0) pL
  obtain ⟨σ,ss,g,gp,gap,sw,sRoom,zRoom⟩ := diagonal_two_historical_rooms q s qp qL frame.2.1 α
    (fun t i=>inv t (A i)) ap am (fun _ _=>le_of_lt (compact_weight_positive _ _)) Sroom Zroom 0
  let ST := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  obtain ⟨D,DL,Droom⟩ := regular_simplex_probe_rows_from_compact_densities (fun t=>X (σ t))
    (fun i : Fin 2=>v (A i.succ)) (fun i=>i.succ) (fun t i=>inv (σ t) (A i)) (fun t=>α (σ t))
    g gp (fun t=>ap (σ t)) (fun i j=>ST _ _ (Xa i.succ j)) (fun i=>zRoom i.succ)
  have eq t : orthogonalResidual (W t) (hw t) (U t)=coordinates (X t) (α t) := by
    unfold U X
    rw [weighted_projection_residual_commute]
  refine ⟨σ,ss,g,D,gp,gap,sw,sRoom,DL,Droom,fun j=>?_,fun i=>?_,?_,?_⟩
  · simpa only [eq] using ST _ _ (Xq j)
  · refine ST (fun t=>q t*inv t (B i)*(K-dot (U t) (Z t (B i)))) _ ?_
    exact nested_fine_macro_deficit_limit U (fun t=>Z t (B i)) P (fun t=>Z t (B i)) q
      (fun t=>inv t (B i)) K x (v (B i)) (fun t=>le_of_lt (qp t))
      (fun _=>le_of_lt (compact_weight_positive _ _)) qL (BL i) pL (Braw i) (rel i)
  · apply nested_pair_coarse_gauges_replay _ (fun _=>1) (fun t=>LA (σ t)) (fun t=>α (σ t))
    · intro t;grind only
    · exact fun t=>ap (σ t)
    · exact fun t=>LA0 (σ t)
    · exact fun t i=>AwgnFieldToolkit.le_trans (by grind only : (0:R)≤1) (site_profile_ge_one (fun _ : Fin 1=>Z (σ t) (A i)) 0)
    · intro t i
      have T := ap (σ t) i
      grind only
    · intro t i
      have T := ap (σ t) i
      grind only
    · exact fun t=>major (σ t)
    · exact ST _ _ shr
  · exact ST _ _ (nested_profile_coarse_small_from_weighted s LA α NA frame.2.1 LA0
      (fun t i=>le_of_lt (ap t i)) am (fun t i=>site_profile_ge_one (fun _ : Fin 1=>Z t (A i)) 0) shr)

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
