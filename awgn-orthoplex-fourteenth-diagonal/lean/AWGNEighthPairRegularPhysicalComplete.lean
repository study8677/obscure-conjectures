import AWGNEighthPairRegularBoundedOrFull
import AWGNEighthPairRegularProperComplete
import AWGNPhysicalPairRegularCoveringPacketFour
import AWGNEighthRegularSpanningSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 7800000 in
theorem eighth_pair_regular_four_normal_target_edges {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ins : Function.Injective (pairRegularSites A B))
    (cover : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (cA : R) (cAp : 0<cA) (oppA : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (s : Nat→R) (K H Q S G : R) (ps : ∀ t,0<s t) (sL : RealConverges s 0) (K0 : 0≤K) (Qp : 0<Q) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (w : Nat→CentroidBlock m→R) (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (opp : dot (v (A 1)) (v (A 0))<0)
    (bz : ∀ i,ω (B i)=0) (VI : CoordinateIndependent (fun i=>v (B i)))
    (off : ∀ i j,i≠j→dot (v (B i)) (v (B j))≤0)
    (an : ∀ i,dot (W0 i) (v (A 0))=0)
    (bn : ∀ i j,dot (W0 i) (v (B j))=0)
    (abor : ∀ i,dot (v (A 0)) (v (B i))=0)
    (f : Fin (k+1)→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0) (afor : ∀ i,dot (v (A 0)) (f i)=0) :
    (∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+2) (fun t=>Fin.cases
        (coordinates (fun j=>Z (τ t) (pairRegularSites A B j)) (θ t)) (fun i=>Z (τ t) (F i)))) := by
  obtain closed|⟨τ,ts,α,αp,α1,r,p,hp,LA,probe,x,c,LA0,major,shr,_,pO,pL,xW,qL,xL,xP,c0,ant,sep,cz,pol,rel⟩ :=
    eighth_pair_regular_bounded_or_full_support W W0 WI WL Z o good A B F ag bg fg ins cover ba fa fb v ω
      cA cAp oppA s K H Q S G ps sL K0 Qp fr w w0 wl vl mass az opp bz VI off an bn abor f fl fn afor
  · exact closed
  · let SL := fun (X : Nat→R) (a : R) (H : RealConverges X a)=>limit_along_strict_steps X a H τ ts
    let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
    obtain ⟨σ,ss,θ,pθ,mθ,edge⟩ := eighth_pair_regular_physical_proper_complete
      (fun t=>W (τ t)) W0 (fun i j=>SL _ _ (WL i j)) WI
      (fun t=>Z (τ t)) o good A B F ag bg fg ins cover fa fb v ω
      (fun t=>s (τ t)) K H Q S G K0 frτ (fun t=>ps _) (SL _ _ sL)
      (fun t=>w (τ t)) (fun t=>w0 _) (fun D h=>SL _ _ (wl D h)) (fun D h j=>SL _ _ (vl D h j)) mass
      az cA cAp oppA bz VI an bn off abor f (fun i j=>SL _ _ (fl i j)) fn afor r p hp
      α αp α1 LA LA0 major shr probe pL x xW xP c c0 cz ant sep pol pO xL qL rel
    have comp : StrictSteps (fun t=>τ (σ t)) := by
      intro t
      exact Nat.lt_of_lt_of_le (ts (σ t)) (AwgnBisection.strict_steps_mono τ ts _ _ (ss t))
    exact ⟨fun t=>τ (σ t),comp,θ,pθ,mθ,edge⟩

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
