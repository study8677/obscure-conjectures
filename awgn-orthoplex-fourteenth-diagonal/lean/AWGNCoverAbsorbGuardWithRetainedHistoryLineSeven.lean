import AWGNCenteredSimplexRatesSampled
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNTwoHistoryCompactAlignment
import AWGNSimplexSingletonReferenceBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem cover_absorb_guard_with_retained_history_line_seven {m n a b h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin h→Fin (n+7)→R} (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (rate : CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v P)
    (apos : 0<a) (ag : ∀ i,A i∈base) (ai : Function.Injective A) (bg : ∀ i,B i∈base) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (r : R) (rp : 0<r) (pz : P.weight=0)
    (opp : P.val=(fun j=> -(r*v D j)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (sz : h+(b+1)=6)
    (ei : CoordinateIndependent E) (ti : CoordinateIndependent (fun i : Fin b=>v (B i.succ)))
    (ew : ∀ i j,dot (W0 i) (E j)=0)
    (et : ∀ i j,dot (E i) (v (B (Fin.succ j)))=0)
    (ed : ∀ i,dot (E i) (v D)=0) (dt : ∀ i : Fin b,dot (v D) (v (B i.succ))=0)
    (ta : ∀ i : Fin b,dot (v (B i.succ)) PA.val=0) (ga : dot (v D) PA.val=0)
    (ey : ∀ i j,dot (E i) (y j)=0)
    (ty : ∀ (i : Fin b) j,dot (v (B i.succ)) (y j)=0) (dy : ∀ j,dot (v D) (y j)=0) :
    let M := appendReservedOwner B D
    let D1 := joinVectors (fun i : Fin b=>v (B i.succ)) (fun _ : Fin 1=>v D)
    (∀ (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr M D1)
       (δ : Nat→Nat) (PB : HistoricalCompactOn R0 W0 ω v δ)
       (_ : StrictSteps δ),∀ i,dot (E i) PB.val=0) →
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  intro M D1 cross
  let good := fun C=>C∈base
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let tr := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h τ ts
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let fr' := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let P' := P.rebase τ ts
  let rate' := rate.sampled τ ts
  let T := fun i : Fin b=>v (B i.succ)
  let J := joinVectors E D1
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm C (cg : C∈base) i : dot (W0 i) (v C)=0 :=
    geom.2.1 _ cg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ cg) i
  have D1i : CoordinateIndependent D1 := AwgnFieldProjection.independent_orthogonal_join _ _ ti (one_row_independent_of_positive _ dp) (fun i _=>(dot_comm _ _).trans (dt i))
  have D1w i j : dot (W0 i) (D1 j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (D1 j)=0)
      (fun j=>by simpa only [D1,joinVectors,Fin.addCases_left] using norm _ (bg j.succ) i)
      (fun _=>by simpa only [D1,joinVectors,Fin.addCases_right] using norm _ dg i) j
  have c' : P'.val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>r) j)) := by
    change P.val=_
    simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero] using opp
  have dj : Function.Injective M := append_reserved_owner_injective B D bi (fun i=>Ne.symm (db i))
  obtain ⟨Rsub⟩ := physical_simplex_first_regular_activation W' W0 geom.1 (fun i j=>tr _ _ (WL i j))
    Z' o good s' K H Q S G fr' K0 (fun t=>sp (τ t)) B (fun _ : Fin 1=>D) bg (fun _=>dg) dj
    v P' pz rate' 0 (fun i : Fin b=>i.succ) (fun _=>r) (fun _=>rp) c'
    D1i D1w (fun _ j=>tr _ _ (iv D dg j)) (fun _=>dz ▸ tr _ _ (iw D dg)) (fun _=>db)
  let Rt : ActivatedSimplexGuards W Z o good s K H Q S G fr M D1 :=
    ⟨fun t=>τ (Rsub.σ t),strict_steps_compose_sequences τ Rsub.σ ts Rsub.ss,Rsub.θ,Rsub.tp,Rsub.tm,
      Rsub.rate,Rsub.probe,Rsub.g,Rsub.gp,Rsub.small,Rsub.sr,Rsub.hist,Rsub.Cal,Rsub.cL,Rsub.cRoom⟩
  let ups := fun t=>σ (Rsub.σ t)
  have upS : StrictSteps ups := strict_steps_compose_sequences σ Rsub.σ ss Rsub.ss
  let Lt := L.along ups upS
  have time t : Rt.σ t=Lt.σ t := rfl
  let R' := Rt.withExactScheduleSix Lt.σ time
  let AP : HistoricalCompactOn Lt W0 ω v id :=
    ⟨PA.weight,PA.val,PA.block.along Rsub.σ Rsub.ss,
      limit_along_strict_steps _ _ PA.limW Rsub.σ Rsub.ss,
      (fun j=>limit_along_strict_steps _ _ (PA.limV j) Rsub.σ Rsub.ss),
      (fun j=>limit_along_strict_steps _ _ (PA.global j) Rsub.σ Rsub.ss),
      PA.mass,PA.orthW,PA.orthE,PA.polar⟩
  have mg i : M i∈base :=
    Fin.addCases (motive:=fun i=>M i∈base) (fun i=>by simpa only [M,append_reserved_owner_left] using bg i)
      (fun _=>by simpa only [M,append_reserved_owner_right] using dg) i
  have sep i j : M i≠A j :=
    Fin.addCases (motive:=fun i=>M i≠A j) (fun i=>by simpa only [M,append_reserved_owner_left] using ba i j)
      (fun _=>by simpa only [M,append_reserved_owner_right] using da j) i
  have mf i j : F i≠M j :=
    Fin.addCases (motive:=fun j=>F i≠M j) (fun j=>by simpa only [M,append_reserved_owner_left] using fb i j)
      (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (df i)) j
  obtain ⟨δ,ds,⟨PB⟩⟩ := R'.compactOn_some WL mg dj sp ω v iw iv
  let PA1 := AP.along δ ds
  have pAeq : PA1.val=PA.val := rfl
  have jI : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ ei D1i (fun i j=>
    Fin.addCases (motive:=fun j=>dot (E i) (D1 j)=0)
      (fun j=>by simpa only [D1,joinVectors,Fin.addCases_left] using et i j)
      (fun _=>by simpa only [D1,joinVectors,Fin.addCases_right] using ed i) j)
  have jw i j : dot (W0 i) (J j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (J j)=0)
      (fun j=>by simpa only [J,joinVectors,Fin.addCases_left] using ew i j)
      (fun j=>by simpa only [J,joinVectors,Fin.addCases_right] using D1w i j) j
  have ja j : dot (J j) PA1.val=0 :=
    Fin.addCases (motive:=fun j=>dot (J j) PA1.val=0)
      (fun j=>by simpa only [J,joinVectors,Fin.addCases_left,pAeq] using PA.orthE j)
      (fun j=>Fin.addCases (motive:=fun j=>dot (J (Fin.natAdd h j)) PA1.val=0)
        (fun j=>by simpa only [J,D1,joinVectors,Fin.addCases_right,Fin.addCases_left,pAeq] using ta j)
        (fun _=>by simpa only [J,D1,joinVectors,Fin.addCases_right,pAeq] using ga) j) j
  have jb j : dot (J j) PB.val=0 :=
    Fin.addCases (motive:=fun j=>dot (J j) PB.val=0)
      (fun j=>by simpa only [J,joinVectors,Fin.addCases_left] using cross R' δ PB ds j)
      (fun j=>by simpa only [J,joinVectors,Fin.addCases_right] using PB.orthE j) j
  have jy j i : dot (J j) (y i)=0 :=
    Fin.addCases (motive:=fun j=>dot (J j) (y i)=0)
      (fun j=>by simpa only [J,joinVectors,Fin.addCases_left] using ey j i)
      (fun j=>Fin.addCases (motive:=fun j=>dot (J (Fin.natAdd h j)) (y i)=0)
        (fun j=>by simpa only [J,D1,joinVectors,Fin.addCases_right,Fin.addCases_left] using ty j i)
        (fun _=>by simpa only [J,D1,joinVectors,Fin.addCases_right] using dy i) j) j
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven Lt Rt time δ ds PA1 PB apos
    (by omega) ag mg ai dj sep F fg fi fa mf y yl sz jI jw ja jb jy WL sp iw iv

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
