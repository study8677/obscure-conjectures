import AWGNEighthExteriorInteriorFullScores
import AWGNMacroZeroScoresGeneral

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem eighth_exterior_raw_certificate_lifts {m d k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (dm : D∈centroidBlocks C)
    (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rb : ∀ i,r (B i)=0)
    (rd : r D=0) (rf : ∀ i,r (F i)=i.succ)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    (∀ i j,RealConverges (fun t=>Z t (F i) j) 0) →
    (∃ J : Nat,∃ θ : Nat→Fin 5→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (t+J) (exteriorSites A B D j)) (θ t))
        (Z (t+J) (F i))) 0) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  intro Z fz cert
  obtain ⟨J,θ,θp,θm,lim⟩ := cert
  let σ := fun t=>t+J
  have σs : StrictSteps σ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let src := exteriorSites A B D
  have mem : ∀ i,src i∈centroidBlocks C := by
    refine exterior_sites_cases (fun i=>src i∈centroidBlocks C) ?_ ?_ ?_
    · intro i;simpa only [src,exteriorSites_A] using am i
    · intro i;simpa only [src,exteriorSites_B] using bm i
    · simpa only [src,exteriorSites_D] using dm
  have ret : ∀ i,r (src i)=0 := by
    refine exterior_sites_cases (fun i=>r (src i)=0) ?_ ?_ ?_
    · intro i;simpa only [src,exteriorSites_A] using ra i
    · intro i;simpa only [src,exteriorSites_B] using rb i
    · simpa only [src,exteriorSites_D] using rd
  exact ⟨σ,σs,actual_macro_zero_scores_lower_general C full reg ho (fun t=>X (σ t))
    (fun i j=>limit_along_strict_steps _ _ (hX i j) σ σs) (fun t=>T (σ t)) src F mem fm r ret rf
    θ (fun t i=>le_of_lt (θp t i)) θm φ φ0 φ1
    (fun i j=>limit_along_strict_steps _ _ (fz i j) σ σs) lim⟩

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
