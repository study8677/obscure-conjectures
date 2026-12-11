import AWGNWeightedSiteProfileLimits
import AWGNSpanningTailAssembly
import AWGNBoundedPhysicalFourthDiagonal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnBisection (StrictSteps strict_steps_ge_id)

noncomputable def compactSiteWeight {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) : R :=
  1/siteProfile X i

theorem compact_weight_positive {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) :
    0<compactSiteWeight X i := by
  have H := site_profile_ge_one X i
  exact inverse_positive_of_positive _ (by grind)

theorem compact_weight_profile_mass {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) :
    compactSiteWeight X i*siteProfile X i=1 := by
  have H := site_profile_ge_one X i
  exact AwgnFieldToolkit.div_mul_cancel (by grind)

theorem compact_weight_le_one {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) :
    compactSiteWeight X i≤1 := by
  have H := compact_weight_profile_mass X i
  have Q := site_profile_ge_one X i
  have W := compact_weight_positive X i
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Q (AwgnFieldToolkit.le_of_lt W)
  grind

theorem compact_weight_times_coordinate_box {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) (j : Fin d) :
    -(1:R)≤compactSiteWeight X i*X i j ∧ compactSiteWeight X i*X i j≤1 := by
  obtain ⟨A,B⟩ := coord_size_contains (X i) j
  have P := compact_weight_positive X i
  have Lo := AwgnFieldToolkit.mul_le_mul_of_nonneg_left A (AwgnFieldToolkit.le_of_lt P)
  have Hi := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B (AwgnFieldToolkit.le_of_lt P)
  have W := compact_weight_profile_mass X i
  unfold siteProfile at W
  constructor <;> grind

theorem recovery_limit_when_weight_positive (w x : Nat→R) (b a : R) (hb : 0<b)
    (hw : RealConverges w b) (h : RealConverges (fun t=>w t*x t) a) :
    RealConverges x (a/b) := by
  let u := a/b
  have eu : u*b=a := AwgnFieldToolkit.div_mul_cancel (by grind)
  have Rr := limit_sub _ _ _ _ h (limit_mul _ _ _ _ (limit_const u) hw)
  rw [eu,show a-a=0 by grind] at Rr
  intro ε he
  obtain ⟨N,H⟩ := Rr (ε*(b/2)) (AwgnFieldToolkit.mul_pos he (by grind))
  obtain ⟨J,K⟩ := hw (b/2) (by grind)
  refine ⟨N+J,fun t ht=>?_⟩
  have G := H t (by omega)
  have Jt := K t (by omega)
  have wt : b/2<w t := by grind
  constructor
  · by_cases Q : x t-u<ε
    · exact Q
    · have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show ε≤x t-u by grind) (show 0≤w t by grind)
      have M := AwgnFieldToolkit.mul_pos he (show 0<w t-b/2 by grind)
      grind
  · by_cases Q : u-x t<ε
    · exact Q
    · have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show ε≤u-x t by grind) (show 0≤w t by grind)
      have M := AwgnFieldToolkit.mul_pos he (show 0<w t-b/2 by grind)
      grind

theorem profile_diverges_when_compact_weight_zero {m d : Nat}
    (X : Nat→Fin m→Fin d→R) (i : Fin m)
    (h : RealConverges (fun t=>compactSiteWeight (X t) i) 0) :
    DivergesPositively (fun t=>siteProfile (X t) i) := by
  intro M
  by_cases p : 0<M
  · obtain ⟨N,H⟩ := h (1/M) (inverse_positive_of_positive _ p)
    refine ⟨N,fun t ht=>?_⟩
    have J := (H t ht).1
    have G := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show M≠0 by grind)
    have K := AwgnFieldToolkit.mul_pos p (show 0<1/M-compactSiteWeight (X t) i by grind)
    have W := compact_weight_profile_mass (X t) i
    by_cases e : M<siteProfile (X t) i
    · exact e
    · have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show siteProfile (X t) i≤M by grind)
        (AwgnFieldToolkit.le_of_lt (compact_weight_positive (X t) i))
      grind
  · exact ⟨0,fun t _=>by have H:=site_profile_ge_one (X t) i;grind⟩

/-- Simultaneously extract the inverse size and the normalized vectors.
A zero weight limit is exactly the divergent type (the normal limit then
has L1 mass one). A positive weight limit gives an actual finite limit. -/
theorem simultaneous_compact_mixed_scale {m d : Nat} (X : Nat→Fin m→Fin d→R) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ ω : Fin m→R, ∃ v : Fin m→Fin d→R,
      (∀ i,0≤ω i ∧ ω i≤1) ∧
      (∀ i,RealConverges (fun t=>compactSiteWeight (X (σ t)) i) (ω i)) ∧
      (∀ i j,RealConverges (fun t=>compactSiteWeight (X (σ t)) i*X (σ t) i j) (v i j)) ∧
      (∀ i,ω i+coordSize (v i)=1) ∧
      (∀ i,ω i=0→DivergesPositively (fun t=>siteProfile (X (σ t)) i)) ∧
      (∀ i,0<ω i→∀ j,RealConverges (fun t=>X (σ t) i j) (v i j/ω i)) := by
  let box : Nat→Fin m→Fin (d+1)→R := fun t i=>Fin.addCases
    (fun j : Fin d=>compactSiteWeight (X t) i*X t i j)
    (fun _ : Fin 1=>compactSiteWeight (X t) i)
  have Hb t i j : -(1:R)≤box t i j ∧ box t i j≤1 := by
    refine Fin.addCases (fun l=>?_) (fun l=>?_) j
    · simpa [box] using compact_weight_times_coordinate_box (X t) i l
    · have H : -(1:R)≤compactSiteWeight (X t) i ∧ compactSiteWeight (X t) i≤1 :=
        ⟨by have H:=compact_weight_positive (X t) i;grind,compact_weight_le_one (X t) i⟩
      simpa only [box,Fin.addCases_right] using H
  obtain ⟨σ,hσ,W,hW⟩ := box_array_subsequence box 1 (by grind) Hb
  let ω := fun i=>W i (Fin.natAdd d (0:Fin 1))
  let v := fun i (j : Fin d)=>W i (Fin.castAdd 1 j)
  have hw i : RealConverges (fun t=>compactSiteWeight (X (σ t)) i) (ω i) := by
    simpa only [box,Fin.addCases_right,ω] using hW i (Fin.natAdd d (0:Fin 1))
  have hv i j : RealConverges (fun t=>compactSiteWeight (X (σ t)) i*X (σ t) i j) (v i j) := by
    simpa only [box,Fin.addCases_left,v] using hW i (Fin.castAdd 1 j)
  refine ⟨σ,hσ,ω,v,?_,hw,hv,?_,?_,?_⟩
  · intro i
    exact ⟨limit_preserves_le _ _ _ _ (limit_const 0) (hw i)
      ⟨0,fun t _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive (X (σ t)) i)⟩,
      limit_preserves_le _ _ _ _ (hw i) (limit_const 1) ⟨0,fun t _=>compact_weight_le_one (X (σ t)) i⟩⟩
  · intro i
    have P := weighted_site_profile_limit (fun t=>X (σ t)) _ (ω i) (v i) i
      (fun t=>AwgnFieldToolkit.le_of_lt (compact_weight_positive (X (σ t)) i)) (hw i) (hv i)
    have E : (fun t=>compactSiteWeight (X (σ t)) i*siteProfile (X (σ t)) i)=fun _=>1 :=
      funext (fun t=>compact_weight_profile_mass (X (σ t)) i)
    rw [E] at P
    exact limit_unique _ _ _ P (limit_const 1)
  · intro i H
    have P := hw i
    rw [H] at P
    exact profile_diverges_when_compact_weight_zero (fun t=>X (σ t)) i P
  · intro i H j
    exact recovery_limit_when_weight_positive _ _ _ _ H (hw i) (hv i j)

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
