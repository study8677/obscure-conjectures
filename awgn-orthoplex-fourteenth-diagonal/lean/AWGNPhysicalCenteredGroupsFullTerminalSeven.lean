import AWGNManyCenteredGroupsFlatRates
import AWGNPreparedSingleMergeNoGuardsSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15000000 in
theorem physical_centered_groups_full_terminal_seven {m n f a b c : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (A : Fin a→CentroidBlock m) (ix : Fin a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (fg : ∀ i,F i∈base) (fa : ∀ i j,F i≠A j)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (owner : Fin a→Option (Fin b)) (ref : Nat→Fin a→R) (rp : ∀ t i,0<ref t i)
    (E : Fin b→Fin (n+7)→R) (T : Fin c→Fin (n+7)→R) (size : b+c=7)
    (u : Fin (n+7)→R) (mass : Fin b→R) (mp : ∀ i,0<mass i)
    (D : Nat→Fin c→Fin a→R)
    (ei : CoordinateIndependent (joinVectors E T))
    (ew : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (ey : ∀ i j,dot (joinVectors E T i) (y j)=0)
    (balance : coordinates E mass=(fun j=> -(u j)))
    (rL : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*ref t j/ref t i) 0) :
    let V := fun t i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))
    (∀ j,RealConverges (fun t=>coordinates (V t) (fun i=>if owner i=none then ref t i else 0) j) (u j)) →
    (∀ k j,RealConverges (fun t=>coordinates (V t) (fun i=>if owner i=some k then ref t i else 0) j) (E k j)) →
    (∀ k j,RealConverges (fun t=>coordinates (V t) (D t k) j) (T k j)) →
    (∀ k i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t k i/ref t i)≤M) →
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  intro V aL eL fL bound
  obtain ⟨J,θ,θp,θm,rate,probe⟩ := many_centered_group_finished_weights
    (fun t i=>Z t (A i)) V s K ix owner ref rp E T u mass mp D ei aL eL fL bound balance rL
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (Y : Nat→R) (x : R) (l : RealConverges Y x)=>limit_along_strict_steps Y x l τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q S G τ ts fr
  have pp t i : dot (joinVectors E T i)
      (orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t))
        (coordinates (fun j=>Z (τ t) (A j)) (θ t)))=0 := by
    rw [weighted_projection_residual_commute]
    exact probe t i
  have done := prepared_single_merge_no_guards_terminalSevenResidual (d:=0) frτ ω v F y A
    (by have h:=ix.isLt; omega) ag ai fg fa (fun i j=>L _ _ (yl i j)) (joinVectors E T)
    ei ew ey (by omega) (fun i j=>L _ _ (WL i j)) (fun t=>sp (τ t))
    (fun D h=>L _ _ (iw D h)) (fun D h j=>L _ _ (iv D h j)) θ θp θm rate pp
  rcases done with ⟨⟨w⟩⟩|⟨σ,ss,ed⟩
  · exact Or.inl ⟨⟨fun t=>τ (w.σ t),strict_steps_compose_sequences τ w.σ ts w.ss,w.a,w.A,w.apos,
      w.ag,w.fa,w.θ,w.tp,w.tm,by simpa only [show 1+f-0=f+1 by omega] using w.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,by simpa only [show 1+f-0=f+1 by omega] using ed⟩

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
