import AWGNFourPairsFlatSupport
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNCenteredCoverRawSiteCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem physical_four_centered_pairs_terminal_seven {m n f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : Fin 4→Fin 2→CentroidBlock m)
    (bg : ∀ i j,B i j∈base) (bi : ∀ i,Function.Injective (B i))
    (bd : ∀ i j,i≠j→∀ a b,B i a≠B j b)
    (p : ∀ i,SimplexCompactCovering W W0 Z o (fun D=>D∈base) (B i) s K S v id)
    (P : ∀ i,CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) (B i) s K H Q S G fr v (p i))
    (pz : ∀ i,(p i).weight=0)
    (r : Fin 3→R) (rp : ∀ i,0<r i)
    (op : coordinates (fun i=>(p i.succ).val) r=(fun j=> -((p 0).val j)))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fa : ∀ i j a,F i≠B j a)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (ei : CoordinateIndependent (joinVectors (fun i=>(p i.succ).val) (fun i=>v (B i 1))))
    (ew : ∀ i j,dot (W0 i) (joinVectors (fun i=>(p i.succ).val) (fun i=>v (B i 1)) j)=0)
    (ey : ∀ i j,dot (joinVectors (fun i=>(p i.succ).val) (fun i=>v (B i 1)) i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  classical
  let hw := fr.2.2.2.2.2.2.2.1
  let Wt := fun t k=> (P k).w t
  let α := fun t k i=>(p k).α t i
  let A := fun i=>B (fourPairBlock i) (fourPairSlot i)
  let U := fun t i=>Z t (A i)
  let V := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
  let ref := fun t i=>Wt t (fourPairBlock i)*α t (fourPairBlock i) (fourPairSlot i)
  let owner (i : Fin 8) : Option (Fin 3) := Fin.cases none some (fourPairBlock i)
  let E := fun i : Fin 3=>(p i.succ).val
  let T := fun i : Fin 4=>v (B i 1)
  let Head := joinVectors E T
  let I := fun t k j=>compactSiteWeight (fun _ : Fin 1=>Z t (B k j)) 0
  let Cal := fun t k i=>if i=fourPairIndex k 1 then I t k 1 else 0
  have Wp t k : 0<Wt t k := (P k).wp t
  have bp t k j : 0<α t k j := (p k).ap t j
  have refp t i : 0<ref t i := mul_pos (Wp _ _) (bp _ _ _)
  have idx k j : A (fourPairIndex k j)=B k j := by simp only [A,fourPairBlock_index,fourPairSlot_index]
  have rf t k j : ref t (fourPairIndex k j)=Wt t k*α t k j := by simp only [ref,fourPairBlock_index,fourPairSlot_index]
  have cover i : ∃ k j,fourPairIndex k j=i := ⟨fourPairBlock i,fourPairSlot i,fourPairIndex_block_slot i⟩
  have ai : Function.Injective A := by
    intro i j eq
    by_cases bk : fourPairBlock i=fourPairBlock j
    · have h : fourPairSlot i=fourPairSlot j := bi _ (by simpa only [A,bk] using eq)
      have e := fourPairIndex_block_slot i
      rw [bk,h,fourPairIndex_block_slot] at e
      exact e.symm
    · exact False.elim (bd _ _ bk _ _ eq)
  have covCap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have cap t i j (ne : i≠j) : dot (U t i) (U t j)≤K := covCap _ _ _
    (bg (fourPairBlock i) (fourPairSlot i)) (bg (fourPairBlock j) (fourPairSlot j)) (fun h=>ne (ai h))
  have bCap t k i j (ne : i≠j) : dot (Z t (B k i)) (Z t (B k j))≤K :=
    covCap _ _ _ (bg k i) (bg k j) (fun h=>ne (bi k h))
  have wa k : RealConverges (fun t=>Wt t k) 0 := pz k ▸ (P k).wl
  let U0 := fun t k=>coordinates (fun a=>Z t (B k a)) (α t k)
  let Q0 := fun t k=>orthogonalResidual (fun a=>W t ((p k).p a)) ((p k).h t) (U0 t k)
  have deficit k l (ne : k≠l) := nested_fine_macro_deficit_limit (fun t=>U0 t k) (fun t=>U0 t l)
    (fun t=>Q0 t k) (fun t=>Q0 t l) (fun t=>Wt t k) (fun t=>Wt t l) K (p k).val (p l).val
    (fun t=>le_of_lt (Wp t k)) (fun t=>le_of_lt (Wp t l)) (wa k) (wa l)
    (P k).ownMacroL (P l).ownMacroL (covering_simplex_relative_cross (p k) (p l) (bg l) (bd l k (Ne.symm ne)) fr.2.1)
  have within k := covered_raw_within_rate (fun t a=>Z t (B k a)) (p k).α s (p k).major K K0
    (p k).ap (p k).major0 (p k).majorN (fun t i j h=>bCap t k i j h) (p k).majorL
  have rawR : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (U t) K i j*ref t j/ref t i) 0 := by
    refine many_centered_groups_flat_reference_entry_rates (fun _ : Fin 4=>1) fourPairIndex cover ?_ ?_
      U s K α Wt ref bp (fun t k=>(p k).am t) Wp rf cap ?_ (fun k i=>(P k).scaleRoom i)
      (fun k l=> -(dot (p k).val (p l).val)) ?_
    · intro k i j h
      simpa only [fourPairSlot_index] using congrArg fourPairSlot h
    · intro k l ne i j h
      exact ne (by simpa only [fourPairBlock_index] using congrArg fourPairBlock h)
    · intro k i j
      have e t : (fun a=>U t (fourPairIndex k a))=(fun a=>Z t (B k a)) := funext (fun a=>by dsimp [U];rw [idx])
      simpa only [e,α] using within k i j
    · intro k l ne
      have e t k : (fun a=>U t (fourPairIndex k a))=(fun a=>Z t (B k a)) := funext (fun a=>by dsimp [U];rw [idx])
      simpa only [e,U0] using deficit k l ne
  have mac (k : Fin 4) (t : Nat) (j : Fin (n+7)) :
      coordinates (V t) (fun i=>if fourPairBlock i=k then ref t i else 0) j=
      Wt t k*coordinates (fun a=>orthogonalResidual (W t) (hw t) (Z t (B k a))) (α t k) j := by
    have ee : (fun i=>if fourPairBlock i=k then ref t i else 0)=
        (fun i=>if fourPairBlock i=k then Wt t k*α t k (fourPairSlot i) else 0) := by
      funext i
      by_cases h:fourPairBlock i=k <;> simp only [ref,h,ite_true,ite_false]
    rw [ee,four_pair_coordinate_mask (V t) (fun a=>Wt t k*α t k a) k j,AwgnFieldProjection.coordinates_scale]
    have z : (fun a=>V t (fourPairIndex k a))=(fun a=>orthogonalResidual (W t) (hw t) (Z t (B k a))) := by
      funext a
      dsimp [V]
      rw [idx]
    rw [z]
  have macL k j : RealConverges (fun t=>coordinates (V t) (fun i=>if fourPairBlock i=k then ref t i else 0) j) ((p k).val j) := by
    simpa only [mac] using (P k).macroL j
  have own0 i : (owner i=none)↔fourPairBlock i=0 := by
    change (Fin.cases none some (fourPairBlock i)=none)↔fourPairBlock i=0
    exact Fin.cases (motive:=fun k=>(Fin.cases none some k=none)↔k=0) (by simp only [Fin.cases_zero])
      (fun _=>by simp only [Fin.cases_succ,Option.some_ne_none,Fin.succ_ne_zero]) (fourPairBlock i)
  have ownS i k : (owner i=some k)↔fourPairBlock i=k.succ := by
    change (Fin.cases none some (fourPairBlock i)=some k)↔fourPairBlock i=k.succ
    refine Fin.cases (motive:=fun l=>(Fin.cases none some l=some k)↔l=k.succ) ?_ ?_ (fourPairBlock i)
    · constructor
      · intro h;cases h
      · intro h; exact (Fin.succ_ne_zero _ h.symm).elim
    · intro l
      constructor
      · intro h;exact congrArg Fin.succ (Option.some.inj h)
      · intro h;exact congrArg some (Fin.succ_inj.mp h)
  have caL k j : RealConverges (fun t=>coordinates (V t) (Cal t k) j) (T k j) := by
    have eq t : coordinates (V t) (Cal t k) j=I t k 1*V t (fourPairIndex k 1) j := by
      unfold coordinates
      have e : (fun i=>Cal t k i*V t i j)=(fun i=>if i=fourPairIndex k 1 then I t k 1*V t i j else 0) := by
        funext i
        by_cases h:i=fourPairIndex k 1 <;> simp only [Cal,h,ite_true,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    have z t : V t (fourPairIndex k 1)=orthogonalResidual (W t) (hw t) (Z t (B k 1)) := by dsimp [V];rw [idx]
    simpa only [eq,z,T,I] using (P k).rawScaledL 1 j
  have calBound k i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t k i/ref t i)≤M := by
    by_cases h : i=fourPairIndex k 1
    · subst i
      obtain ⟨N,H⟩ := (P k).fine 1 1 (by grind only)
      refine ⟨1,by grind only,N,fun t ht=>?_⟩
      have e := H t ht

      simp only [Cal,ite_true,rf]
      unfold realAbs
      split <;> grind only
    · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
      have n : ref t i≠0 := by have h:=refp t i;grind only
      have h' := div_mul_cancel (a:=(0:R)) n
      have z : (0:R)/ref t i=0 := by grind only
      simp only [Cal,h,ite_false,z]
      unfold realAbs
      split <;> grind only
  obtain ⟨J,θ,θp,θm,rate,probe⟩ := many_centered_group_finished_weights U V s K 0 owner ref refp E T (p 0).val r rp Cal ei
    (fun j=>by simpa only [own0] using macL 0 j) (fun k j=>by simpa only [ownS] using macL k.succ j)
    caL calBound op rawR
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q S G τ ts fr
  have pp t i : dot (Head i) (orthogonalResidual (W (τ t)) (hw (τ t)) (coordinates (fun j=>Z (τ t) (A j)) (θ t)))=0 := by
    rw [weighted_projection_residual_commute]
    exact probe t i
  have done := prepared_single_merge_no_guards_terminalSevenResidual (d:=0) frτ ω v F y A (by decide)
    (fun i=>bg _ _) ai fg (fun i a=>fa i (fourPairBlock a) (fourPairSlot a)) (fun i j=>L _ _ (yl i j))
    Head ei ew ey (by decide) (fun i j=>L _ _ (WL i j)) (fun t=>sp (τ t))
    (fun D h=>L _ _ (iw D h)) (fun D h j=>L _ _ (iv D h j)) θ θp θm rate pp
  rcases done with ⟨⟨a⟩⟩|⟨σ,ss,ed⟩
  · exact Or.inl ⟨⟨fun t=>τ (a.σ t),strict_steps_compose_sequences τ a.σ ts a.ss,a.a,a.A,a.apos,
      a.ag,a.fa,a.θ,a.tp,a.tm,by simpa only [show 1+f-0=f+1 by omega] using a.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,by simpa only [show 1+f-0=f+1 by omega] using ed⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
