import AWGNGeneralPhysicalOppositeScalar
import AWGNPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem general_finite_common_tail {k : Nat} (P : Nat→Fin k→Prop)
    (H : ∀ i,∃ N,∀ t,N≤t→P t i) :
    ∃ N,∀ t,N≤t→∀ i,P t i := by
  induction k with
  | zero => exact ⟨0,fun _ _ i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨A,HA⟩ := H 0
    obtain ⟨B,HB⟩ := ih (fun t i=>P t i.succ) (fun i=>H i.succ)
    refine ⟨A+B,fun t ht i=>?_⟩
    exact Fin.cases (HA t (by omega)) (HB t (by omega)) i

theorem general_opposite_mixed_scalar_transfer {d k : Nat} (hk : 1≤k)
    (x y : Nat→Fin (2+k)→Fin d→R) (T : Nat→R) (α : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (ζ : Nat→R) (z : Nat→Fin k→R) (v : Fin k→R) (K D : R) (hD : 0<D)
    (a : Nat→R) (b : Nat→Fin k→R)
    (hza : ∀ i,RealConverges (fun t=>z t i) (v i))
    (ha : RealConverges a 0) (hb : ∀ i,RealConverges (fun t=>b t i) 0)
    (ha0 : ∀ t,0≤a t) (hb0 : ∀ t i,0≤b t i)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (generalOppositeAnchor i)) (α t)
    let U := fun t i=>dot (A t) (X t (generalOppositeResidual i))
    (∀ t i,U t i≤K)→
    (∀ t i,realAbs (U t i-ζ t*z t i)≤a t*(K-U t i)+b t i)→
    (∀ i j,RealConverges (fun t=>dot (X t (generalOppositeResidual i)) (X t (generalOppositeResidual j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A U hu err fin
  apply eventual_lower_via_subsequence
  intro σ hσ
  obtain ⟨τ,hτ,L⟩ := scalar_signed_trichotomy_subsequence (fun t=>ζ (σ t))
  let ω := fun t=>σ (τ t)
  have comp (Z : Nat→R) (u : R) (h : RealConverges Z u) :
      RealConverges (fun t=>Z (ω t)) u :=
    limit_along_strict_steps _ _ (limit_along_strict_steps _ _ h σ hσ) τ hτ
  rcases L with ⟨q,hq⟩|divg
  · refine ⟨τ,?_⟩
    apply general_physical_opposite_bounded_scalar_lower hk (fun t=>x (ω t)) (fun t=>y (ω t))
      (fun t=>T (ω t)) (fun t=>α (ω t)) (fun t=>hα (ω t)) (fun t=>hm (ω t)) (q/D) D (AwgnFieldToolkit.le_of_lt hD) v φ hφ0 hφ1
    · intro i
      have cv := limit_mul _ _ _ _ hq (comp _ _ (hza i))
      have below : ∃ N,∀ t,N≤t→q*v i-1≤ζ (ω t)*z (ω t) i := by
        obtain ⟨N,H⟩ := cv 1 (by grind)
        exact ⟨N,fun t ht=>by have P:=(H t ht).2;grind⟩
      have Rr := vanishing_projection_error_from_bounded_projected K (q*v i-1)
        (comp _ _ ha) (comp _ _ (hb i)) (fun t=>ha0 (ω t)) (fun t=>hb0 (ω t) i)
        (fun t=>hu (ω t) i) below (fun t=>err (ω t) i)
      have G := limit_add _ _ _ _ Rr cv
      have eq : (fun t=> (U (ω t) i-ζ (ω t)*z (ω t) i)+ζ (ω t)*z (ω t) i) =
          fun t=>U (ω t) i := by funext t;grind
      rw [eq,AwgnFieldToolkit.zero_add] at G
      have Eq : (q/D)*D=q := AwgnFieldToolkit.div_mul_cancel (by grind)
      have F : D*(q/D*v i)=q*v i := by grind
      rwa [F]
    · exact fun i j=>comp _ _ (fin i j)
  · obtain ⟨F,HF⟩ := ha 1 (by grind)
    obtain ⟨B,HB⟩ := general_finite_common_tail
      (fun t i=>b t i≤1) (fun i=>by
        obtain ⟨J,HJ⟩ := hb i 1 (by grind)
        exact ⟨J,fun t ht=>by have E:=(HJ t ht).1;grind⟩)
    let J := F+B
    let ρ := fun t=>ω (t+J)
    have ρlarge (t : Nat) : t+J≤ρ t := Nat.le_trans
      (AwgnBisection.strict_steps_ge_id τ hτ _) (AwgnBisection.strict_steps_ge_id σ hσ _)
    have cap (t : Nat) (i : Fin k) : ζ (ρ t)*z (ρ t) i≤K+1 := by
      have ja : F≤ρ t := by have G:=ρlarge t;dsimp [J] at G;omega
      have A := (HF (ρ t) ja).1
      have bi : b (ρ t) i≤1 := by
        apply HB (ρ t) _ i
        have G := ρlarge t
        dsimp [J] at G
        omega
      have Q := upper_projection_from_relative_budget K _ _ _ _ (hu (ρ t) i)
        (by grind) (err (ρ t) i)
      grind
    have dρ : (DivergesPositively (fun t=>ζ (ρ t)) ∧ ∀ t,0<ζ (ρ t)) ∨
             (DivergesPositively (fun t=> -ζ (ρ t)) ∧ ∀ t,0< -ζ (ρ t)) := by
      rcases divg with ⟨H,P⟩|⟨H,P⟩
      · exact Or.inl ⟨divergence_along_strict_steps _ H (fun t=>t+J) (fun t=>by dsimp;omega),
          fun t=>P (t+J)⟩
      · exact Or.inr ⟨divergence_along_strict_steps _ H (fun t=>t+J) (fun t=>by dsimp;omega),
          fun t=>P (t+J)⟩
    have cρ (Z : Nat→R) (u : R) (h : RealConverges Z u) :
        RealConverges (fun t=>Z (ρ t)) u :=
      limit_along_strict_steps _ _ (comp _ _ h) (fun t=>t+J) (fun t=>by dsimp;omega)
    exact ⟨fun t=>τ (t+J),general_physical_opposite_divergent_scalar_lower
      (fun t=>x (ρ t)) (fun t=>y (ρ t)) (fun t=>T (ρ t))
      (fun t=>ζ (ρ t)) (fun t=>z (ρ t)) v (K+1) D (AwgnFieldToolkit.le_of_lt hD) (fun i=>cρ _ _ (hza i)) cap dρ
      φ hφ0 hφ1 (fun i j=>cρ _ _ (fin i j))⟩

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
