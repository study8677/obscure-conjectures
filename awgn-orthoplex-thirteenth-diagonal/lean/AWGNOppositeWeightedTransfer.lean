import AWGNOppositeWeightedScalar

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnBisection (StrictSteps)

theorem weighted_opposite_scalar_transfer {m d k : Nat} (hk : 1≤k)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin 2→R) (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (ζ : Nat→R) (z : Nat→Fin k→R) (v : Fin k→R) (K D : R) (hD : 0<D)
    (a : Nat→R) (b : Nat→Fin k→R)
    (hza : ∀ i,RealConverges (fun t=>z t i) (v i))
    (ha : RealConverges a 0) (hb : ∀ i,RealConverges (fun t=>b t i) 0)
    (ha0 : ∀ t,0≤a t) (hb0 : ∀ t i,0≤b t i)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let Z := centroidCodeScaled X T
    let M := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let U := fun t i=>dot (M t) (Z t (F i))
    (∀ t i,U t i≤K)→
    (∀ t i,realAbs (U t i-ζ t*z t i)≤a t*(K-U t i)+b t i)→
    (∀ i j,RealConverges (fun t=>dot (Z t (F i)) (Z t (F j))) (D*(v i*v j)))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z M U hu err fin
  apply eventual_lower_via_subsequence
  intro σ hσ
  obtain ⟨τ,hτ,Q⟩ := scalar_signed_trichotomy_subsequence (fun t=>ζ (σ t))
  let ω := fun t=>σ (τ t)
  have comp (f : Nat→R) (u : R) (h : RealConverges f u) :
      RealConverges (fun t=>f (ω t)) u :=
    limit_along_strict_steps _ _ (limit_along_strict_steps _ _ h σ hσ) τ hτ
  rcases Q with ⟨q,hq⟩|divg
  · refine ⟨τ,?_⟩
    apply weighted_opposite_bounded_scalar hk C hfull reg ho (fun t=>X (ω t))
      (fun i j=>comp _ _ (hX i j)) (fun t=>T (ω t)) A F am fm r ra rf
      (fun t=>α (ω t)) (fun t=>hα (ω t)) (fun t=>hm (ω t)) (q/D) D
      (AwgnFieldToolkit.le_of_lt hD) v _ (fun i j=>comp _ _ (fin i j)) φ hφ0 hφ1
    intro i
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
  · obtain ⟨F₀,HF⟩ := ha 1 (by grind)
    obtain ⟨B,HB⟩ := general_finite_common_tail
      (fun t i=>b t i≤1) (fun i=>by
        obtain ⟨J,HJ⟩ := hb i 1 (by grind)
        exact ⟨J,fun t ht=>by have E:=(HJ t ht).1;grind⟩)
    let J := F₀+B
    let ρ := fun t=>ω (t+J)
    have ρlarge (t : Nat) : t+J≤ρ t := Nat.le_trans
      (AwgnBisection.strict_steps_ge_id τ hτ _) (AwgnBisection.strict_steps_ge_id σ hσ _)
    have cap (t : Nat) (i : Fin k) : ζ (ρ t)*z (ρ t) i≤K+1 := by
      have ja : F₀≤ρ t := by have G:=ρlarge t;dsimp [J] at G;omega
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
    have cρ (Z : Nat→R) (u : R) (h : RealConverges Z u) : RealConverges (fun t=>Z (ρ t)) u :=
      limit_along_strict_steps _ _ (comp _ _ h) (fun t=>t+J) (fun t=>by dsimp;omega)
    let r' : CentroidBlock m→Fin k := fun B=>Fin.cases (⟨0,by omega⟩:Fin k) id (r B)
    have rF i : r' (F i)=i := by dsimp [r']; rw [rf]; rfl
    exact ⟨fun t=>τ (t+J),weighted_opposite_divergent_scalar C hfull reg ho (fun t=>X (ρ t))
      (fun i j=>cρ _ _ (hX i j)) (fun t=>T (ρ t)) F fm r' rF
      (fun t=>ζ (ρ t)) (fun t=>z (ρ t)) v (K+1) D (AwgnFieldToolkit.le_of_lt hD)
      (fun i=>cρ _ _ (hza i)) cap dρ (fun i j=>cρ _ _ (fin i j)) φ hφ0 hφ1⟩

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
