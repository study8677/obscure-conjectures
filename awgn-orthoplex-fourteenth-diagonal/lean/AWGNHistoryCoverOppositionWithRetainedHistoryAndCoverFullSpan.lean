import AWGNAlignedTwoHistoryCoverFullSpanSeven
import AWGNHistoryRetainedOpposedCalibratedStageExactSeven
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem history_cover_opposition_with_retained_history_and_cover_full_span {m n f a b c e h u l : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L W0 ω v σ)
    (Y : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (C : Fin (c+1)→CentroidBlock m)
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (rates : CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) C s K H Q S G fr v p)
    (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (bg : ∀ i,B i∈base) (_bi : Function.Injective B)
    (cg : ∀ i,C i∈base) (ci : Function.Injective C)
    (ba : ∀ i j,B i≠A j) (bc : ∀ i j,B i≠C j) (ac : ∀ i j,A i≠C j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (rp : 0<r) (xz : X.weight=0) (pz : p.weight=0)
    (opp : X.val=(fun j=> -(r*p.val j)))
    (dim : (((e+c)+1)+h)+u=7)
    (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0) (Ey : ∀ i j,dot (E i) (y j)=0)
    (TI : CoordinateIndependent (fun j : Fin c=>v (C j.succ)))
    (TW : ∀ i (j : Fin c),dot (W0 i) (v (C j.succ))=0)
    (Ty : ∀ (i : Fin c) j,dot (v (C i.succ)) (y j)=0)
    (ET : ∀ i (j : Fin c),dot (E i) (v (C j.succ))=0)
    (EP : ∀ i,dot (E i) p.val=0) (TP : ∀ i : Fin c,dot (v (C i.succ)) p.val=0)
    (Py : ∀ i,dot p.val (y i)=0)
    (ED : ∀ i j,dot (E i) (D j)=0)
    (TD : ∀ (i : Fin c) j,dot (v (C i.succ)) (D j)=0)
    (PD : ∀ j,dot p.val (D j)=0)
    (DI : CoordinateIndependent D) (DW : ∀ i j,dot (W0 i) (D j)=0) (Dy : ∀ i j,dot (D i) (y j)=0)
    (EY : ∀ i,dot (E i) Y.val=0) (TY : ∀ i : Fin c,dot (v (C i.succ)) Y.val=0) (PY : dot p.val Y.val=0)
    (cross : ∀ L' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
      (entryJoin3 A C (fun i : Fin 0=>Fin.elim0 i))
      (joinVectors (Fin.cases p.val (joinVectors E (fun i : Fin c=>v (C i.succ)))) (fun i : Fin 0=>v (Fin.elim0 i))),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ X' : HistoricalCompactOn L' W0 ω v δ,
        ∀ a,dot (D a) X'.val=0)
    (V : Fin (l+1)→CentroidBlock m) (vg : ∀ a,V a∈base)
    (va : ∀ i j,V i≠A j) (vb : ∀ i j,V i≠B j) (vc : ∀ i j,V i≠C j) (fv : ∀ i j,F i≠V j)
    (PV : SimplexCompactCovering W W0 Z o (fun D=>D∈base) V s K S v id)
    (Q' : Fin u→Fin (n+7)→R) (pick : Fin u→Fin (l+1)) (pickEq : ∀ b,Q' b=v (V (pick b)))
    (vz : ∀ a,ω (V a)=0) (vl : Fin (l+1)→R) (vlp : ∀ a,0<vl a)
    (vlz : coordinates (fun a=>v (V a)) vl=(fun _=>0))
    (qi : CoordinateIndependent Q') (qw : ∀ a b,dot (W0 a) (Q' b)=0)
    (qy : ∀ a b,dot (Q' a) (y b)=0) (qp : ∀ a,dot (Q' a) PV.val=0)
    (EQ : ∀ a b,dot (E a) (Q' b)=0) (DQ : ∀ a b,dot (D a) (Q' b)=0)
    (TQ : ∀ (a : Fin c) b,dot (v (C a.succ)) (Q' b)=0) (PQ : ∀ a,dot p.val (Q' a)=0)
    (eP : ∀ a,dot (E a) PV.val=0) (dP : ∀ a,dot (D a) PV.val=0)
    (tP : ∀ a : Fin c,dot (v (C a.succ)) PV.val=0) (pP : dot p.val PV.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (3+f)) := by
  let T := fun a : Fin c=>v (C a.succ)
  let U := joinVectors E T
  have UI := AwgnFieldProjection.independent_orthogonal_join E T EI TI ET
  have UW i j : dot (W0 i) (U j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (U j)=0)
    (fun a=>by simpa only [U,joinVectors,Fin.addCases_left] using EW i a)
    (fun a=>by simpa only [U,T,joinVectors,Fin.addCases_right] using TW i a) j
  have mix (x : Fin (n+7)→R) (e : ∀ i,dot (E i) x=0) (t : ∀ i,dot (T i) x=0) j : dot (U j) x=0 :=
    Fin.addCases (motive:=fun j=>dot (U j) x=0)
      (fun a=>by simpa only [U,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [U,joinVectors,Fin.addCases_right] using t a) j
  obtain ⟨ji,jw,jy,lift,mg,mi,sep,τ,ts,L',te⟩ :=
    history_retained_opposed_calibrated_stage_exact_seven L σ ss X p rates Fin.succ (fun _=>rfl)
      ag cg ai ci ac 0 0 K0 sp WL iw iv r rp xz pz opp UI UW (mix _ EP TP) y Py (fun a b=>mix _ (Ey · b) (Ty · b) a)
  let χ := fun t=>σ (τ t)
  have cs := strict_steps_compose_sequences σ τ ss ts
  let R' := R0.withExactScheduleSix L.σ time
  let Ra := R'.alongSixResidual χ cs
  have time' t : Ra.σ t=L'.σ t := (te t).symm
  let Ra' := Ra.withExactScheduleSix L'.σ time'
  obtain ⟨δ,ds,⟨X'⟩⟩ := L'.compactOn_some WL mg mi sp ω v iw iv
  have es := strict_steps_compose_sequences τ δ ts ds
  let Y0 := Y.along (fun t=>τ (δ t)) es
  let M := entryJoin3 A C (fun i : Fin 0=>Fin.elim0 i)
  let J := joinVectors (Fin.cases p.val U) (fun i : Fin 0=>v (Fin.elim0 i))
  have clocks : (fun t=>L.σ (σ (τ (δ t))))=(fun t=>L'.σ (δ t)) :=
    funext (fun t=>(te (δ t)).symm)
  -- Transport the exact sample of the retained history onto the new schedule.
  let β := fun t=>Ra'.θ (δ t)
  let packet (seq : Nat→Nat) :=
    ∃ block : PreparedBlockCrossBudget (fun t=>W (seq t)) (fun t=>Z (seq t)) o (fun D=>D∈base)
      (fun t=>s (seq t)) K S B β,
    let U := fun t=>coordinates (fun a=>Z (seq t) (B a)) (β t)
    let res := fun t=>orthogonalResidual (fun i=>W (seq t) (block.p i)) (block.hp t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0
    RealConverges w Y.weight ∧
    (∀ i,RealConverges (fun t=>w t*res t i) (Y.val i)) ∧
    (∀ i,RealConverges (fun t=>w t*orthogonalResidual (W (seq t)) (fr.2.2.2.2.2.2.2.1 (seq t)) (U t) i) (Y.val i))
  have packet0 : packet (fun t=>L.σ (σ (τ (δ t)))) := ⟨Y0.block,Y0.limW,Y0.limV,Y0.global⟩
  obtain ⟨block,lw,lv,gl⟩ : packet (fun t=>L'.σ (δ t)) := clocks ▸ packet0
  let Y' : HistoricalCompactOn Ra' W0 ω v δ := ⟨Y.weight,Y.val,block,lw,lv,gl,Y.mass,Y.orthW,Y.orthE,Y.polar⟩
  let N := joinVectors J D
  have JD a b : dot (J a) (D b)=0 := lift _ (PD b) (mix _ (ED · b) (TD · b)) a
  have ni := AwgnFieldProjection.independent_orthogonal_join J D ji DI JD
  have nw a b : dot (W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (N b)=0)
    (fun b=>by simp only [N,joinVectors,Fin.addCases_left]; exact jw a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using DW a b) b
  have mix2 x (j : ∀ a,dot (J a) x=0) (d : ∀ a,dot (D a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using j a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using d a) a
  let N' := joinVectors N Q'
  have nri : CoordinateIndependent N' := AwgnFieldProjection.independent_orthogonal_join _ _ ni qi
    (fun a b=>mix2 _ (lift _ (PQ b) (mix _ (EQ · b) (TQ · b))) (DQ · b) a)
  have nrw a b : dot (W0 a) (N' b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (N' b)=0)
    (fun a'=>by simpa only [N',joinVectors,Fin.addCases_left] using nw a a')
    (fun a'=>by simpa only [N',joinVectors,Fin.addCases_right] using qw a a') b
  have join z (nn : ∀ a,dot (N a) z=0) (qq : ∀ a,dot (Q' a) z=0) a : dot (N' a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (N' a) z=0)
      (fun a=>by simpa only [N',joinVectors,Fin.addCases_left] using nn a)
      (fun a=>by simpa only [N',joinVectors,Fin.addCases_right] using qq a) a
  have vs i := sep _ (va i) (vc i)
  have xq a : dot (Q' a) X'.val=0 := by rw [pickEq];exact X'.orthogonalPositiveCore V vg vz vs vl vlp vlz (pick a)
  have yq a : dot (Q' a) Y'.val=0 := by rw [pickEq];exact Y'.orthogonalPositiveCore V vg vz vb vl vlp vlz (pick a)
  exact aligned_two_history_cover_full_span_terminal_seven L' Ra time' δ ds X' Y'
    mg bg (fun i=>sep _ (ba i) (bc i)) V vg vs vb PV F fg fi (fun i=>sep _ (fa i) (fc i)) fb fv y yl
    Q' (by omega) nri nrw (join _ (mix2 _ X'.orthE (cross L' δ ds X')) xq)
    (join _ (mix2 _ (lift _ PY (mix _ EY TY)) Y'.orthE) yq)
    (join _ (mix2 _ (lift _ pP (mix _ eP tP)) dP) qp)
    (fun a b=>join _ (mix2 _ (jy · b) (Dy · b)) (qy · b) a) WL sp

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
