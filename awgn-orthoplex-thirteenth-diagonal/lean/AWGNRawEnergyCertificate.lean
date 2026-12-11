import AWGNEnergyCertificate
import AWGNCentroidDeviation

namespace AwgnSphere
open AwgnCompletion
local notation "R" => RatCompletion

theorem finite_raw_energy_certificate (l : List Term) (cap E K δ : R)
    (hK : 0<K) (hE : 0≤E) (hc0 : 0≤cap) (hc : cap*K≤weights l+δ)
    (ht : ∀ a ∈ l,0≤a.weight ∧ a.weight≤cap ∧ 0≤a.value ∧ 1+a.score≤a.value)
    (hs : -δ≤scoreMass l) (he : values l≤E) :
    K*(weights l-δ)≤(weights l+δ)*E := by
  have H := weighted_tangent_pre l cap ht
  have H' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left he hc0
  have hm : weights l-δ≤cap*E := by grind
  have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hm (AwgnFieldToolkit.le_of_lt hK)
  have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hc hE
  grind

theorem eventual_raw_energy_certificate (E : Nat→R) (K a : R)
    (hK : 0<K) (ha : 0<a) (hE : ∀ t,0≤E t)
    (h : ∀ δ:R,0<δ → ∃ N,∀ t,N≤t→∃ (l : List Term) (cap : R),
      0≤cap ∧ cap*K≤weights l+δ ∧ a≤weights l ∧
        (∀ v ∈ l,0≤v.weight ∧ v.weight≤cap ∧ 0≤v.value ∧ 1+v.score≤v.value)
        ∧ -δ≤scoreMass l ∧ values l≤E t) :
    ∀ η:R,0<η→∃ N,∀ t,N≤t→K-η≤E t := by
  intro η hη
  let δ : R := (a*η)/(4*K)
  have hden : 0<4*K := by grind
  have eq : δ*(4*K)=a*η := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hp := AwgnFieldToolkit.mul_pos ha hη
  have hδ : 0<δ := by
    by_cases H : 0<δ
    · exact H
    have H' : δ≤0 := by grind
    have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H' (AwgnFieldToolkit.le_of_lt hden)
    rw [eq,AwgnFieldToolkit.zero_mul] at Q
    grind
  obtain ⟨N,hN⟩ := h δ hδ
  refine ⟨N,fun t ht=>?_⟩
  obtain ⟨l,cap,hc0,hc,hm,hT,hS,hL⟩ := hN t ht
  have Q := finite_raw_energy_certificate l cap (E t) K δ hK (hE t) hc0 hc hT hS hL
  by_cases H : K-η≤E t
  · exact H
  exfalso
  have hgap : η≤K-E t := by grind
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hm (AwgnFieldToolkit.le_of_lt hη)
  have L' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hgap (show 0≤weights l by grind)
  have hp' : E t≤K := by grind
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hp' (AwgnFieldToolkit.le_of_lt hδ)
  grind

open AwgnFieldProjection (finSum finSum_le finSum_sub finSum_scale) in
theorem raw_score_transfer {m : Nat} (w x y : Fin m→R) (δ : R)
    (hw : ∀ i,0≤w i) (hxy : ∀ i,-δ≤x i-y i)
    (hy : 0≤finSum (fun i=>w i*y i)) :
    -δ*finSum w≤finSum (fun i=>w i*x i) := by
  have H : finSum (fun i=> -δ*w i)≤finSum (fun i=>w i*(x i-y i)) := by
    apply finSum_le
    intro i
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hxy i) (hw i)
    grind
  rw [finSum_scale] at H
  have E : (fun i=>w i*(x i-y i))=(fun i=>w i*x i-w i*y i) := by
    funext i
    grind
  rw [E,finSum_sub] at H
  grind

end AwgnSphere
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
