import AWGNSimplexFamilyNegativeRayDichotomySevenResidual
import AWGNSimplexSingletonWithGenericFamilySeven
import AWGNOmitFamilyIndex
import AWGNSixHeavyNormalProbeSpanSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9500000 in
theorem full_tail_rank_one_guard_routes_seven {m n f q : Nat} (a : Fin (q+1)→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin (q+1))→Fin (a i+1)→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i j,D≠A i j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k) (fd : ∀ i,F i≠D)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (l : (i : Fin (q+1))→Fin (a i+1)→R)
    (lp : ∀ i j,0<l i j) (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)))
    (ad : ∀ i j,dot (v (A i j)) (v D)=0) (dp : 0<dot (v D) (v D))
    (pick : Fin 6→Sigma (fun i : Fin (q+1)=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (p : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ready : ∀ i,(p i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (A i) s K H Q S G fr v (p i)))
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    (HasTargetDotEdges (q+1+f) (fun t=>Fin.addCases
      (fun i=>coordinates (fun j=>Z t (A i j)) ((p i).α t)) (fun i=>Z t (F i)))) ∨
    (∃ i,let ix := omitFamilyIndex i
      ∃ τ,StrictSteps τ ∧ ∃ θ : Nat→Fin ((a i+1)+1)→R,(∀ t j,0≤θ t j) ∧ (∀ t,finSum (θ t)=1) ∧
        HasTargetDotEdges ((q+f)+1) (fun t=>Fin.cases
          (coordinates (fun j=>Z (τ t) (appendReservedOwner (A i) D j)) (θ t))
          (Fin.addCases (fun j=>coordinates (fun k=>Z (τ t) (A (ix j) k)) ((p (ix j)).α (τ t))) (fun i=>Z (τ t) (F i))))) := by
  intro inv iw iv
  rcases simplex_family_negative_ray_dichotomy_sevenResidual (fun i=>a i+1) W W0 WL Z o good
    A ag aa F fg fi fa s K H Q S G fr ω v az l lp lz pick EI D dg dz dp da (fun i=>Ne.symm (fd i))
    (fun i=>ad _ _) id (fun t=>Nat.lt_succ_self t) p y yL iw iv with goodEdges|⟨i,wz,r,rp,pr,other,yz⟩
  · exact Or.inl goodEdges
  · let ix := omitFamilyIndex i
    have away j : ix j≠i := omitFamilyIndex_not i j
    have ji : Function.Injective ix := omitFamilyIndex_inj i
    have gg := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
    have norm B (bg : good B) j : dot (W0 j) (v B)=0 :=
      gg.2.1 _ bg _ (fun t=>inv t B) (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (iv B bg) j
    let E := fun k=>v (A (pick k).1 (pick k).2)
    have span (z : Fin (n+7)→R) (zw : ∀ j,dot (W0 j) z=0) (za : ∀ j : Fin (a i),dot (v (A i j.succ)) z=0) (zd : dot (v D) z=0)
        (zb : ∀ j k,dot (v (A (ix j) k)) z=0) : z=(fun _=>0) := by
      apply six_heavy_with_transverse_probe_spanSevenResidual W0 gg.1 E EI
        (fun j k=>norm _ (ag _ _) j) (v D) dp (norm D dg) (fun k=>ad _ _) z zw ?_ zd
      intro k
      change dot (v (A (pick k).1 (pick k).2)) z=0
      rcases omitFamilyIndex_covers i (pick k).1 with h|⟨b,h⟩
      · generalize (pick k).2=j
        revert j
        rw [h]
        intro j
        refine Fin.cases ?_ za j
        have L := congrArg (dot z) (lz i)
        rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right] at L
        rw [AwgnFieldProjection.finSum_succ] at L
        have g : (fun k : Fin (a i)=>l i k.succ*dot z (v (A i k.succ)))=(fun _=>0) := by
          funext k
          rw [AwgnFieldProjection.dot_comm z,za,AwgnFieldToolkit.mul_zero]
        rw [g,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at L
        have nz : l i 0≠0 := by have P:=lp i 0;grind only
        have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
        have E := congrArg (fun b:R=>b*(1/l i 0)) L
        rw [AwgnFieldProjection.dot_comm]
        grind only
      · generalize (pick k).2=j
        revert j
        rw [h]
        exact zb b
    obtain ⟨pA⟩ := ready i wz
    have F0 j k : RealConverges (fun t=>Z t (F j) k) 0 := by simpa only [yz] using yL j k
    obtain ⟨τ,ts,θ,θ0,θ1,ed⟩ := divergent_centered_simplex_with_singleton_and_family_seven
      (fun j=>a (ix j)) W W0 WL Z o good s K H Q S G K0 sp fr (A i) D
      (ag i) dg (ai i) (da i) (fun j=>A (ix j)) (fun j=>ag (ix j))
      (fun j=>aa _ _ (away j)) (fun j k=>Ne.symm (da _ _))
      (fun j k ne=>aa _ _ (fun e=>ne (ji e))) v ω dz (fun j=>az (ix j))
      (p i) pA (fun j=>p (ix j)) F fg (fun j=>fa j i) fd (fun j k=>fa j (ix k)) F0
      (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j)) wz
      (fun j=>(other _ (away j)).1) (fun j=>(other _ (away j)).2)
      r rp pr (ta i) dp (fun j=>ad i j.succ) span iw iv
    exact Or.inr ⟨i,τ,ts,θ,θ0,θ1,ed⟩
end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
