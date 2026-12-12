import AWGNHistoricalCompactLastGuardActivationSeven
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem prepared_head_or_retained_last_activation_seven {m n a e k : Nat} (b : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j)) (bi : ∀ i,Function.Injective (B i))
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (need : ∀ i,(pb i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (B i) s K H Q S G fr v (pb i)))
    (E : Fin e→Fin (n+7)→R) (ei : CoordinateIndependent E)
    (ew : ∀ i j,dot (W0 i) (E j)=0)
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0)
    (da : ∀ i,D≠A i) (db : ∀ i j,D≠B i j)
    (dp : 0<dot (v D) (v D)) (de : ∀ i,dot (E i) (v D)=0)
    (bd : ∀ i (j : Fin (b i)),dot (v (B i j.succ)) (v D)=0)
    (bt : ∀ i,CoordinateIndependent (fun j : Fin (b i)=>v (B i j.succ))) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let τ := fun t=>L.σ (σ t)
    let ts := strict_steps_compose_sequences L.σ σ L.ss ss
    let F := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
    let ar : Fin (k+1)→Nat := Fin.cases a b
    let atoms : (i : Fin (k+1))→Fin (ar i+1)→CentroidBlock m :=
      Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A B
    let er : Fin (k+1)→Nat := Fin.cases e b
    let pr : (i : Fin (k+1))→Fin (er i)→Fin (n+7)→R :=
      Fin.cases (motive:=fun i=>Fin (er i)→Fin (n+7)→R) E (fun i j=>v (B i j.succ))
    let Ω : Fin (k+1)→R := Fin.cases PA.weight (fun i=>(pb i).weight)
    let x : Fin (k+1)→Fin (n+7)→R := Fin.cases PA.val (fun i=>(pb i).val)
    ∀ i (β : R),0<β → Ω i=0 → x i=(fun j=> -(β*v D j)) →
      Nonempty (ActivatedSimplexGuards (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G F
        (appendReservedOwner (atoms i) D) (joinVectors (pr i) (fun _ : Fin 1=>v D))) := by
  intro inv iw iv τ ts F ar atoms er pr Ω x i
  let Lτ := fun (x : Nat→R) (z : R) (l : RealConverges x z)=>limit_along_strict_steps x z l τ ts
  let goal := fun i=>Nonempty (ActivatedSimplexGuards (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G F
    (appendReservedOwner (atoms i) D) (joinVectors (pr i) (fun _ : Fin 1=>v D)))
  refine Fin.cases (motive:=fun i=>∀ β:R,0<β→Ω i=0→x i=(fun j=> -(β*v D j))→goal i) ?_ ?_ i
  · intro β βp z xx
    obtain ⟨J,P,_⟩ := PA.activateRemainingGuardOnSampledBaseSeven ss WL K0 sp ag ai ei ew D dg da dz dp de β βp z xx iw iv
    exact ⟨P⟩
  · intro i β βp z xx
    have z : (pb i).weight=0 := z
    have xx : (pb i).val=(fun j=> -(β*v D j)) := xx
    obtain ⟨rates⟩ := need i z
    have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
    have norm D (dg : good D) j : dot (W0 j) (v D)=0 := geom.2.1 _ dg _ _
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv D dg) j
    let J := joinVectors (fun j : Fin (b i)=>v (B i j.succ)) (fun _ : Fin 1=>v D)
    have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ (bt i)
      (one_row_independent_of_positive _ dp) (fun j _=>bd i j)
    have jw j k : dot (W0 j) (J k)=0 := Fin.addCases (motive:=fun k=>dot (W0 j) (J k)=0)
      (fun k=>by simpa only [J,joinVectors,Fin.addCases_left] using norm _ (bg i k.succ) j)
      (fun _=>by simpa only [J,joinVectors,Fin.addCases_right] using norm _ dg j) k
    have cx : ((pb i).rebase τ ts).val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>β) j)) := by
      change (pb i).val=_
      rw [xx]
      funext j
      simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    exact physical_simplex_first_regular_activation (fun t=>W (τ t)) W0 geom.1 (fun i j=>Lτ _ _ (WL i j))
      (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G F K0 (fun t=>sp (τ t))
      (B i) (fun _ : Fin 1=>D) (bg i) (fun _=>dg) (append_reserved_owner_injective _ _ (bi i) (fun j=>Ne.symm (db i j)))
      v ((pb i).rebase τ ts) z (rates.along τ ts) 0 (fun j : Fin (b i)=>j.succ) (fun _=>β) (fun _=>βp) cx ji jw
      (fun _ j=>Lτ _ _ (iv D dg j)) (fun _=>by simpa only [dz] using Lτ _ _ (iw D dg)) (fun _=>db i)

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
