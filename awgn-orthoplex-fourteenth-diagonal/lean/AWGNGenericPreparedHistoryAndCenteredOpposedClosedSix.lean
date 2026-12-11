import AWGNGenericPreparedHistoryAndCenteredOpposedRetuneSix
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem generic_prepared_history_and_centered_opposed_closed_six {m n a b h k f : Nat} (arity : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A) (ix : Fin a)
    (E : Fin h→Fin (n+6)→R)
    (τA : Nat→Nat) (ssA : StrictSteps τA)
    (θA : Nat→Fin a→R) (θAp : ∀ t i,0<θA t i) (θAm : ∀ t,finSum (θA t)=1)
    (rateA : ∀ i j,RealConverges (fun t=>s (τA t)*s (τA t)*
      zeroSelfDeficit (fun l=>Z (τA t) (A l)) K i j*θA t j/θA t i) 0)
    (g₀ : Nat→R) (g₀p : ∀ t,0<g₀ t)
    (smallA : ∀ j,RealConverges (fun t=>g₀ t*orthogonalResidual (W (τA t)) (fr.2.2.2.2.2.2.2.1 (τA t))
      (coordinates (fun u=>Z (τA t) (A u)) (θA t)) j) 0)
    (srA : ∀ j,RealConverges (fun t=>s (τA t)/(g₀ t*θA t j)) 0)
    (calA : Nat→Fin h→Fin a→R)
    (calLA : ∀ i j,RealConverges
      (fun t=>coordinates (fun k=>orthogonalResidual (W (τA t)) (fr.2.2.2.2.2.2.2.1 (τA t))
        (Z (τA t) (A k))) (calA t i) j) (E i j))
    (cRoomA : ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (calA t i j/(g₀ t*θA t j))≤C)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bi : Function.Injective B) (ab : ∀ i j,A i≠B j)
    (v : CentroidBlock m→Fin (n+6)→R)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id) (bz : pb.weight=0)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (σ : Nat→Nat) (ss : StrictSteps σ) (κ : Nat→R) (κp : ∀ t,0<κ t)
    (P : Nat→Fin (n+6)→R) (κL : RealConverges κ 0)
    (x : Fin (n+6)→R) (c : R) (cp : 0<c)
    (anti : x=(fun j=> -(c*pb.val j)))
    (nz : ∃ j,x j≠0)
    (EI : CoordinateIndependent (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ)))))
    (D : (i : Fin k)→Fin (arity i+1)→CentroidBlock m) (dg : ∀ i j,good (D i j))
    (da : ∀ i j u,D i j≠A u) (db : ∀ i j u,D i j≠B u) (dd : ∀ i j,i≠j→∀ u w,D i u≠D j w)
    (ω : CentroidBlock m→R) (dz : ∀ i j,ω (D i j)=0)
    (l : (i : Fin k)→Fin (arity i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (D i j)) (l i)=(fun _=>0))
    (pd : ∀ i,SimplexCompactCovering W W0 Z o good (D i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (fd : ∀ i j h,F i≠D j h)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→
      (∀ i,dot (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ))) i) x=0)→
      (∀ i j,dot (v (D i j)) x=0)→x=(fun _=>0)) :
    let τ := fun t=>τA (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (θA (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (pb.α (τ t))
    let Rf := fun t=>orthogonalResidual (fun i=>W (τ t) (pb.p i)) (pb.h (τ t)) (V t)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ j,RealConverges (fun t=>κ t*P t j) (x j)) →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (x j)) →
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Rf t)) K →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ i j,RealConverges (fun t=>orthogonalResidual (fun l=>W (τ t) ((pd i).p l))
      ((pd i).h (τ t)) (coordinates (fun l=>Z (τ t) (D i l)) ((pd i).α (τ t))) j) 0) →
    (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
    ∃ ψ : Nat→Nat,StrictSteps ψ ∧ ∃ θ : Nat→Fin (a+(b+1))→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((k+f)+1) (fun t=>Fin.cases
        (coordinates (fun l=>Z (ψ t) (Fin.addCases A B l)) (θ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (ψ t) (D i j)) ((pd i).α (ψ t))) (fun i=>Z (ψ t) (F i)))) := by
  intro τ U V Rf inv pl xG rel iw iv d0 f0
  obtain ⟨χ,cs,θ,θp,θm,rate,probe⟩ := generic_prepared_history_and_centered_opposed_retune_six W W0 Z o good s K H Q S G K0 sp fr
    A ag ai ix E τA ssA θA θAp θAm rateA g₀ g₀p smallA srA calA calLA cRoomA B bg bi ab v pb bz RB σ ss κ κp P κL x c cp anti nz EI pl xG rel
  have ts : StrictSteps τ := strict_steps_compose_sequences τA σ ssA ss
  let ρ := fun t=>τ (χ t)
  have rs := strict_steps_compose_sequences τ χ ts cs
  let Lρ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l ρ rs
  let Lχ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l χ cs
  let frρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr
  let U' : Fin (a+(b+1))→CentroidBlock m := Fin.addCases A B
  have gu i : good (U' i) := Fin.addCases (motive:=fun i=>good (U' i))
    (fun i=>by simpa only [U',Fin.addCases_left] using ag i)
    (fun i=>by simpa only [U',Fin.addCases_right] using bg i) i
  have sep Y (ya : ∀ j,Y≠A j) (yb : ∀ j,Y≠B j) i : Y≠U' i :=
    Fin.addCases (motive:=fun i=>Y≠U' i)
      (fun j=>by simpa only [U',Fin.addCases_left] using ya j)
      (fun j=>by simpa only [U',Fin.addCases_right] using yb j) i
  obtain ⟨δ,ds,ed⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual arity
    (fun t=>W (ρ t)) W0 (fun i j=>Lρ _ _ (WL i j)) (fun t=>Z (ρ t)) o good
    (fun t=>s (ρ t)) K H Q S G (fun t=>sp (ρ t)) frρ U' gu (fin_join_injective_disjoint A B ai bi ab)
    θ θp θm rate (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ))))
    D dg (fun i j=>sep _ (da i j) (db i j)) dd v ω dz l lp lz span (fun i=>(pd i).rebase ρ rs)
    (fun i j=>Lχ _ _ (d0 i j)) F fg (fun i=>sep _ (fa i) (fb i)) fd (fun i j=>Lχ _ _ (f0 i j)) probe
    (fun D h=>Lρ _ _ (iw D h)) (fun D h j=>Lρ _ _ (iv D h j))
  exact ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,(fun t=>θ (δ t)),(fun t j=>θp _ _),(fun t=>θm _),ed⟩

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
