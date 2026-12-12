import AWGNHistoricalCompactLastGuardActivationSeven
import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven
import AWGNSimplexSingletonReferenceBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem history_absorb_guard_with_retained_line_seven {m n a b h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin h→Fin (n+7)→R} (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (center : P.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v P))
    (ag : ∀ i,A i∈base) (ai : Function.Injective A) (bg : ∀ i,B i∈base) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (bz : ∀ i,ω (B i)=0) (l : Fin (b+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (r : R) (rp : 0<r) (az : PA.weight=0) (opp : PA.val=(fun j=> -(r*v D j)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (sz : (h+1)+b=6)
    (ei : CoordinateIndependent E) (ti : CoordinateIndependent (fun i : Fin b=>v (B i.succ)))
    (ew : ∀ i j,dot (W0 i) (E j)=0)
    (et : ∀ i j,dot (E i) (v (B (Fin.succ j)))=0)
    (ed : ∀ i,dot (E i) (v D)=0) (dt : ∀ i : Fin b,dot (v D) (v (B i.succ))=0)
    (ep : ∀ i,dot (E i) P.val=0) (tp : ∀ i : Fin b,dot (v (B i.succ)) P.val=0)
    (gd : dot (v D) P.val=0)
    (ey : ∀ i j,dot (E i) (y j)=0)
    (ty : ∀ (i : Fin b) j,dot (v (B i.succ)) (y j)=0)
    (dy : ∀ j,dot (v D) (y j)=0) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  obtain ⟨_,stage,_⟩ := PA.activateRemainingGuardOnSampledBaseSeven ss WL K0 sp ag ai ei ew D dg da dz dp ed r rp az opp iw iv
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let M := appendReservedOwner A D
  let E1 := joinVectors E (fun _ : Fin 1=>v D)
  let T := fun i : Fin b=>v (B i.succ)
  let J := joinVectors E1 T
  let act : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr M E1 :=
    ⟨(fun t=>τ (stage.σ t)),strict_steps_compose_sequences τ stage.σ ts stage.ss,
      stage.θ,stage.tp,stage.tm,stage.rate,stage.probe,stage.g,stage.gp,stage.small,stage.sr,
      stage.hist,stage.Cal,stage.cL,stage.cRoom⟩
  have mg z : M z∈base :=
    Fin.addCases (motive:=fun z=>M z∈base)
      (fun z=>by simpa only [M,append_reserved_owner_left] using ag z)
      (fun _=>by simpa only [M,append_reserved_owner_right] using dg) z
  have mi : Function.Injective M := append_reserved_owner_injective A D ai (fun i=>Ne.symm (da i))
  have mb i z : B i≠M z :=
    Fin.addCases (motive:=fun z=>B i≠M z)
      (fun z=>by simpa only [M,append_reserved_owner_left] using ba i z)
      (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (db i)) z
  have mf i z : F i≠M z :=
    Fin.addCases (motive:=fun z=>F i≠M z)
      (fun z=>by simpa only [M,append_reserved_owner_left] using fa i z)
      (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (df i)) z
  have di : CoordinateIndependent E1 := AwgnFieldProjection.independent_orthogonal_join _ _ ei (one_row_independent_of_positive _ dp) (fun i _=>ed i)
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ di ti (fun i j=>
    Fin.addCases (motive:=fun i=>dot (E1 i) (T j)=0)
      (fun i=>by simpa only [E1,T,joinVectors,Fin.addCases_left] using et i j)
      (fun _=>by simpa only [E1,T,joinVectors,Fin.addCases_right] using dt j) i)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q S G fr
  have norm C (cg : C∈base) i : dot (W0 i) (v C)=0 :=
    geo.2.1 _ cg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ cg) i
  have jw i j : dot (W0 i) (J j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (J j)=0)
      (fun j=>Fin.addCases (motive:=fun j=>dot (W0 i) (J (Fin.castAdd b j))=0)
        (fun j=>by simpa only [J,E1,joinVectors,Fin.addCases_left] using ew i j)
        (fun _=>by simpa only [J,E1,joinVectors,Fin.addCases_left,Fin.addCases_right] using norm _ dg i) j)
      (fun j=>by simpa only [J,T,joinVectors,Fin.addCases_right] using norm _ (bg j.succ) i) j
  have jp j : dot (J j) P.val=0 :=
    Fin.addCases (motive:=fun j=>dot (J j) P.val=0)
      (fun j=>Fin.addCases (motive:=fun j=>dot (J (Fin.castAdd b j)) P.val=0)
        (fun j=>by simpa only [J,E1,joinVectors,Fin.addCases_left] using ep j)
        (fun _=>by simpa only [J,E1,joinVectors,Fin.addCases_left,Fin.addCases_right] using gd) j)
      (fun j=>by simpa only [J,T,joinVectors,Fin.addCases_right] using tp j) j
  have jy i j : dot (J i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (J i) (y j)=0)
      (fun i=>Fin.addCases (motive:=fun i=>dot (J (Fin.castAdd b i)) (y j)=0)
        (fun i=>by simpa only [J,E1,joinVectors,Fin.addCases_left] using ey i j)
        (fun _=>by simpa only [J,E1,joinVectors,Fin.addCases_left,Fin.addCases_right] using dy j) i)
      (fun i=>by simpa only [J,T,joinVectors,Fin.addCases_right] using ty i j) i
  exact history_one_retained_final_line_arbitrary_head_seven W W0 WL Z o s K H Q S G K0 sp fr
    M (by omega) mg mi E1 act B bg bi mb ω v bz l lp lz P center F fg fi mf fb y yl sz ji jw jp jy iw iv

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
