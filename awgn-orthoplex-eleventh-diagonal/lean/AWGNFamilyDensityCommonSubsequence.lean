import AWGNDensitySimplexCover

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10000000 in
theorem physical_density_family_common_subsequence {m n d q : Nat} (k : Fin q→Nat)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin q)→Fin (k i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (l : (i : Fin q)→Fin (k i+1)→R) (lp : ∀ i j,0<l i j) (lm : ∀ i,finSum (l i)=1)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (aff : ∀ i (c : Fin (k i+1)→R),finSum c=0→coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      Nonempty ((i : Fin q)→DensitySimplexCover (fun t=>W (τ t)) W0 (fun t=>Z (τ t)) o good
        (fun t=>s (τ t)) K S (A i) v (l i) id) := by
  induction q generalizing W Z s with
  | zero => exact ⟨id,fun t=>Nat.lt_succ_self t,⟨fun i=>Fin.elim0 i⟩⟩
  | succ q ih =>
    obtain ⟨τ,ts,⟨P⟩⟩ := physical_density_simplex_cover W W0 WL Z o good s K H Q S G fr
      (A 0) (ag 0) ω v (l 0) (lp 0) (lm 0) (lz 0) (aff 0) iw iv
    have L (F : Nat→R) (c : R) (C : RealConverges F c) :=
      limit_along_strict_steps F c C τ ts
    obtain ⟨σ,ss,⟨tail⟩⟩ := ih (fun i=>k i.succ) (fun t=>W (τ t)) (fun i j=>L _ _ (WL i j))
      (fun t=>Z (τ t)) (fun t=>s (τ t))
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr)
      (fun i=>A i.succ) (fun i=>ag i.succ) (fun i=>l i.succ) (fun i=>lp i.succ) (fun i=>lm i.succ)
      (fun i=>lz i.succ) (fun i=>aff i.succ) (fun D h=>L _ _ (iw D h)) (fun D h j=>L _ _ (iv D h j))
    refine ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,⟨?_⟩⟩
    exact Fin.cases (motive:=fun i=>DensitySimplexCover (fun t=>W (τ (σ t))) W0 (fun t=>Z (τ (σ t)))
      o good (fun t=>s (τ (σ t))) K S (A i) v (l i) id) (P.rebase σ ss) tail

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
