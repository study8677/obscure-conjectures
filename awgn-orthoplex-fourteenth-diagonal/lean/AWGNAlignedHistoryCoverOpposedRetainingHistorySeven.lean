import AWGNHistoricalCenteredGuardFamilyStageSeven
import AWGNActivatedHistoryExactSample
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNHeightEightWitnessUnbase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem aligned_history_cover_opposed_retaining_history_seven {m n a b c e h k f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m} {C : Fin c→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R} {T : Fin k→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (pick : Fin k→Fin c) (pickEq : ∀ i,T i=v (C (pick i)))
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (cg : ∀ i,C i∈base)
    (ai : Function.Injective A) (bi : Function.Injective B) (ci : Function.Injective C)
    (ba : ∀ i j,B i≠A j) (ac : ∀ i j,A i≠C j) (bc : ∀ i j,B i≠C j)
    (i₀ : Fin a) (b₀ : Fin b) (c₀ : Fin c)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ a j,RealConverges (fun t=>Z t (F a) j) (y a j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (rp : 0<r) (az : PA.weight=0) (cz : p.weight=0)
    (opp : PA.val=(fun j=> -(r*p.val j)))
    (dim : (e+k)+h=5)
    (hI : CoordinateIndependent (joinVectors E T)) (dI : CoordinateIndependent D)
    (hW : ∀ i j,dot (W0 i) (joinVectors E T j)=0) (dW : ∀ i j,dot (W0 i) (D j)=0)
    (hP : ∀ j,dot (joinVectors E T j) p.val=0) (dP : ∀ j,dot (D j) p.val=0)
    (hD : ∀ a b,dot (joinVectors E T a) (D b)=0)
    (hB : ∀ j,dot (joinVectors E T j) PB.val=0) (PB0 : dot p.val PB.val=0)
    (Hy : ∀ i j,dot (joinVectors E T i) (y j)=0) (Dy : ∀ i j,dot (D i) (y j)=0)
    (Py : ∀ i,dot p.val (y i)=0) :
    let τ := fun t=>L.σ (σ t)
    let ts := strict_steps_compose_sequences L.σ σ L.ss ss
    let Wp := fun t=>W (τ t)
    let Zp := fun t=>Z (τ t)
    let sp' := fun t=>s (τ t)
    let frp := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q S G τ ts fr
    let P := p.rebase τ ts
    CenteredSimplexPhysicalRates Wp W0 Zp o (fun D=>D∈base) C sp' K H Q S G frp v P →
    (∀ {a' e' : Nat} {A' : Fin a'→CentroidBlock m} {E' : Fin e'→Fin (n+7)→R}
       (L' : ActivatedSimplexGuards Wp Zp o (fun D=>D∈base) sp' K H Q S G frp A' E')
       (δ : Nat→Nat) (_ds : StrictSteps δ) (Y : HistoricalCompactOn L' W0 ω v δ),
       (∀ a b,B a≠A' b) → ∀ j,dot (D j) Y.val=0) →
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  intro τ ts Wp Zp sp' frp P rate cross
  let La := L.exactSample σ ss
  let Ra := (R0.withExactScheduleSix L.σ time).exactSample σ ss
  let Xa := PA.exactSample ss
  let Xb := PB.exactSample ss
  have spp t : 0<sp' t := sp (τ t)
  have WLp i j : RealConverges (fun t=>Wp t i j) (W0 i j) := limit_along_strict_steps _ _ (WL i j) τ ts
  have iwp C g := limit_along_strict_steps _ _ (iw C g) τ ts
  have ivp C g j := limit_along_strict_steps _ _ (iv C g j) τ ts
  have pV : P.val=p.val := rfl
  have xaV : Xa.val=PA.val := rfl
  have xaz : Xa.weight=0 := az
  let D0 : Fin 0→CentroidBlock m := fun i=>Fin.elim0 i
  let w0 : Fin 0→R := fun i=>Fin.elim0 i
  let J0 : Fin ((e+k)+1)→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) P.val (joinVectors E T)
  let J := joinVectors J0 (fun i=>v (D0 i))
  have pp : 0<dot P.val P.val := by
    obtain ⟨i,hi⟩ := physical_covering_val_nonzero_of_weight_zero P cz
    have p := AwgnFieldProjection.dot_self_nonneg P.val
    apply Classical.byContradiction
    intro no
    exact hi (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) i)
  have j0I : CoordinateIndependent J0 :=
    independent_orthogonal_cons P.val (joinVectors E T) pp hI (fun i=>(dot_comm _ _).trans (hP i))
  have jI : CoordinateIndependent J :=
    AwgnFieldProjection.independent_orthogonal_join _ _ j0I (fun _ _ i=>Fin.elim0 i) (fun _ i=>Fin.elim0 i)
  have jW i j : dot (W0 i) (J j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (J j)=0)
      (fun j=>Fin.cases (motive:=fun j=>dot (W0 i) (J (Fin.castAdd 0 j))=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero,pV] using P.Wval i)
        (fun j=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using hW i j) j) (fun i=>Fin.elim0 i) j
  have jy i j : dot (J i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (J i) (y j)=0)
      (fun i=>Fin.cases (motive:=fun i=>dot (J (Fin.castAdd 0 i)) (y j)=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero,pV] using Py j)
        (fun i=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using Hy i j) i) (fun i=>Fin.elim0 i) i
  have pn : ∃ i,Xa.val i≠0 := by
    apply Classical.byContradiction
    intro no
    have z : Xa.val=(fun _=>0) := funext (fun i=>Classical.byContradiction (fun e=>no ⟨i,e⟩))
    have m := Xa.mass
    rw [xaz,z] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  have cancel : Xa.val=(fun j=> -(r*P.val j+coordinates (fun i=>v (D0 i)) w0 j)) := by
    simpa only [coordinates,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,pV,xaV] using opp
  obtain ⟨stage⟩ := historical_centered_head_guard_family_calibrated_stage_seven La id strictStepsIdentity Xa P rate pick pickEq ag cg ai ci ac
    D0 (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
    (fun i=>Fin.elim0 i) i₀ c₀ K0 spp WLp iwp ivp r w0 rp (fun i=>Fin.elim0 i) az cz cancel pn jI jW
  let M := entryJoin3 A C D0
  have mg z : M z∈base := Fin.addCases (motive:=fun z=>M z∈base)
    (fun z=>Fin.addCases (motive:=fun z=>M (Fin.castAdd 0 z)∈base)
      (fun i=>by simpa only [M,entryJoin3_left] using ag i)
      (fun i=>by simpa only [M,entryJoin3_middle] using cg i) z) (fun i=>Fin.elim0 i) z
  have mi : Function.Injective M := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint _ _ ai ci ac) (fun _ j=>Fin.elim0 j) (fun _ j=>Fin.elim0 j)
  have fm i j : F i≠M j := Fin.addCases (motive:=fun j=>F i≠M j)
    (fun j=>Fin.addCases (motive:=fun j=>F i≠M (Fin.castAdd 0 j))
      (fun a=>by simpa only [M,entryJoin3_left] using fa i a)
      (fun a=>by simpa only [M,entryJoin3_middle] using fc i a) j) (fun j=>Fin.elim0 j) j
  have bm i j : B i≠M j := Fin.addCases (motive:=fun j=>B i≠M j)
    (fun j=>Fin.addCases (motive:=fun j=>B i≠M (Fin.castAdd 0 j))
      (fun a=>by simpa only [M,entryJoin3_left] using ba i a)
      (fun a=>by simpa only [M,entryJoin3_middle] using bc i a) j) (fun j=>Fin.elim0 j) j
  let Rt := Ra.along stage.σ stage.ss
  have tm t : Rt.σ t=stage.σ t := rfl
  obtain ⟨δ,ds,⟨Y⟩⟩ := stage.compactOn_some WLp mg mi spp ω v iwp ivp
  let η := fun t=>stage.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences stage.σ δ stage.ss ds
  let YY := Xb.along η es
  let XX : HistoricalCompactOn (Rt.withExactScheduleSix stage.σ tm) W0 ω v δ :=
    ⟨YY.weight,YY.val,YY.block,YY.limW,YY.limV,YY.global,YY.mass,YY.orthW,YY.orthE,YY.polar⟩
  have xxV : XX.val=PB.val := rfl
  have jd a b : dot (J a) (D b)=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) (D b)=0)
      (fun a=>Fin.cases (motive:=fun a=>dot (J (Fin.castAdd 0 a)) (D b)=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero,pV] using (dot_comm _ _).trans (dP b))
        (fun a=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using hD a b) a)
      (fun zz=>Fin.elim0 zz) a
  have jx a : dot (J a) XX.val=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) XX.val=0)
      (fun a=>Fin.cases (motive:=fun a=>dot (J (Fin.castAdd 0 a)) XX.val=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero,pV,xxV] using PB0)
        (fun a=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ,xxV] using hB a) a)
      (fun zz=>Fin.elim0 zz) a
  let V := joinVectors J D
  have vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ jI dI jd
  have vw a b : dot (W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using jW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using dW a b) b
  have vy a b : dot (V a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (V a) (y b)=0)
    (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jy a b)
    (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using Dy a b) a
  have va a : dot (V a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (V a) Y.val=0)
    (fun a=>by
      have h := Y.orthE a
      change dot (J a) Y.val=0 at h
      simpa only [V,joinVectors,Fin.addCases_left] using h)
    (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using cross stage δ ds Y bm a) a
  have vb a : dot (V a) XX.val=0 := Fin.addCases (motive:=fun a=>dot (V a) XX.val=0)
    (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
    (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using XX.orthE a) a
  have win := aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven stage Rt tm δ ds Y XX
    (by have h:=i₀.isLt;omega) (by have h:=b₀.isLt;omega) mg bg mi bi bm
    F fg fi fm fb y (fun a b=>limit_along_strict_steps _ _ (yl a b) τ ts) (by omega) vi vw va vb vy WLp spp iwp ivp
  cases win with
  | inl w =>
    obtain ⟨w⟩ := w
    exact Or.inl ⟨w.unbase τ ts⟩
  | inr w => exact Or.inr (w.unbase ts)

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
