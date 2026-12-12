import AWGNPhysicalOppositeScalar
import AWGNScalarTrichotomy
import AWGNMultiscaleDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot coordinates finSum)

theorem strict_steps_of_frequent {P : Nat→Prop}
    (h : ∀ N,∃ t,N≤t ∧ P t) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∀ t,P (σ t) := by
  classical
  let f := fun N=>Classical.choose (h N)
  have hf N : N≤f N ∧ P (f N) := Classical.choose_spec (h N)
  let σ (n : Nat) : Nat := Nat.rec (motive:=fun _=>Nat) (f 0) (fun _ prev=>f (prev+1)) n
  refine ⟨σ,fun t=>?_,fun t=>?_⟩
  · exact (hf (σ t+1)).1
  · cases t with
    | zero => exact (hf 0).2
    | succ t => exact (hf (σ t+1)).2

theorem eventual_lower_via_subsequence (E : Nat→R) (M : R)
    (h : ∀ σ : Nat→Nat,StrictSteps σ→
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→M-ε≤E (σ (τ t))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→M-ε≤E t := by
  intro ε he
  classical
  by_cases H : ∃ N,∀ t,N≤t→M-ε≤E t
  · exact H
  · have F (N : Nat) : ∃ t,N≤t ∧ E t<M-ε := by
      by_cases G : ∃ t,N≤t ∧ E t<M-ε
      · exact G
      · exact False.elim (H ⟨N,fun t ht=>by
          by_cases e : M-ε≤E t
          · exact e
          · exact False.elim (G ⟨t,ht,by grind⟩)⟩)
    obtain ⟨σ,hσ,bad⟩ := strict_steps_of_frequent F
    obtain ⟨τ,L⟩ := h σ hσ
    obtain ⟨N,Q⟩ := L ε he
    have A := Q N (by omega)
    have B := bad (τ N)
    grind

theorem upper_projection_from_relative_budget (K U W a b : R) (hu : U≤K)
    (ha : a≤1) (err : realAbs (U-W)≤a*(K-U)+b) :
    W≤K+b := by
  have E := (realAbs_bounds (U-W)).2.1
  have H := AwgnFieldToolkit.mul_nonneg (show 0≤1-a by grind) (show 0≤K-U by grind)
  grind

theorem opposite_mixed_scalar_transfer {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T : Nat→R) (α : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (ζ : Nat→R) (z : Nat→Fin 3→R) (v : Fin 3→R) (K D : R) (hD : 0<D)
    (a : Nat→R) (b : Nat→Fin 3→R)
    (hza : ∀ i,RealConverges (fun t=>z t i) (v i))
    (ha : RealConverges a 0) (hb : ∀ i,RealConverges (fun t=>b t i) 0)
    (ha0 : ∀ t,0≤a t) (hb0 : ∀ t i,0≤b t i)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (oppositeAnchor i)) (α t)
    let U := fun t i=>dot (A t) (X t (oppositeResidual i))
    (∀ t i,U t i≤K)→
    (∀ t i,realAbs (U t i-ζ t*z t i)≤a t*(K-U t i)+b t i)→
    (∀ i j,RealConverges (fun t=>dot (X t (oppositeResidual i)) (X t (oppositeResidual j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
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
    apply physical_opposite_bounded_scalar_lower (fun t=>x (ω t)) (fun t=>y (ω t))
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
    obtain ⟨F₀,HF₀⟩ := hb 0 1 (by grind)
    obtain ⟨F₁,HF₁⟩ := hb 1 1 (by grind)
    obtain ⟨F₂,HF₂⟩ := hb 2 1 (by grind)
    let J := F+F₀+F₁+F₂
    let ρ := fun t=>ω (t+J)
    have ρlarge (t : Nat) : t+J≤ρ t := Nat.le_trans
      (AwgnBisection.strict_steps_ge_id τ hτ _) (AwgnBisection.strict_steps_ge_id σ hσ _)
    have cap (t : Nat) (i : Fin 3) : ζ (ρ t)*z (ρ t) i≤K+1 := by
      have ja : F≤ρ t := by have G:=ρlarge t;dsimp [J] at G;omega
      have A := (HF (ρ t) ja).1
      have bi : b (ρ t) i≤1 := by
        have hh : i=0 ∨ i=1 ∨ i=2 := by omega
        have G := ρlarge t
        dsimp [J] at G
        rcases hh with E|E|E <;> subst i
        · have H := (HF₀ (ρ t) (by omega)).1
          grind
        · have H := (HF₁ (ρ t) (by omega)).1
          grind
        · have H := (HF₂ (ρ t) (by omega)).1
          grind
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
    exact ⟨fun t=>τ (t+J),physical_opposite_divergent_scalar_lower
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
