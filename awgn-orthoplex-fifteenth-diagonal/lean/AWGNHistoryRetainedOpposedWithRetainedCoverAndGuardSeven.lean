import AWGNHistoricalCenteredGuardFamilyStageSeven
import AWGNIndependentOrthogonalCons
import AWGNHistoryRetainedGuardPlaneClosedOfCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem history_retained_opposed_with_retained_cover_and_guard_seven {m n a b h k l f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin h→Fin (n+7)→R} {T : Fin k→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (rate : CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v P)
    (pick : Fin k→Fin b) (pickEq : ∀ i,T i=v (B (pick i)))
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ab : ∀ i j,A i≠B j) (i₀ : Fin a) (j₀ : Fin b)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (rp : 0<r) (az : PA.weight=0) (bz : P.weight=0)
    (opp : PA.val=(fun j=> -(r*P.val j)))
    (hI : CoordinateIndependent (joinVectors E T))
    (hW : ∀ i j,dot (W0 i) (joinVectors E T j)=0) (hP : ∀ j,dot (joinVectors E T j) P.val=0)
    (C : Fin (l+1)→CentroidBlock m) (cg : ∀ a,C a∈base) (ci : Function.Injective C)
    (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (cz : ∀ a,ω (C a)=0) (lc : Fin (l+1)→R) (lp : ∀ a,0<lc a)
    (lz : coordinates (fun i=>v (C i)) lc=(fun _=>0))
    (Jp : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (center : Jp.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) C s K H Q S G fr v Jp))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (dc : ∀ i,D≠C i) (dn : ∃ j,v D j≠0)
    (PD : dot P.val (v D)=0) (HD : ∀ i,dot (joinVectors E T i) (v D)=0)
    (TD : ∀ j : Fin l,dot (v (C j.succ)) (v D)=0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (df : ∀ i,D≠F i) (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Py : ∀ j,dot P.val (y j)=0) (Hy : ∀ i j,dot (joinVectors E T i) (y j)=0)
    (kk : ((h+k)+1)+l=5)
    (TI : CoordinateIndependent (fun j : Fin l=>v (C j.succ)))
    (TW : ∀ i (j : Fin l),dot (W0 i) (v (C j.succ))=0)
    (TP : ∀ j : Fin l,dot P.val (v (C j.succ))=0)
    (TH : ∀ i (j : Fin l),dot (joinVectors E T i) (v (C j.succ))=0)
    (PJ : dot P.val Jp.val=0) (HJ : ∀ i,dot (joinVectors E T i) Jp.val=0)
    (TJ : ∀ j : Fin l,dot (v (C j.succ)) Jp.val=0) (TY : ∀ (j : Fin l) i,dot (v (C j.succ)) (y i)=0)
    (cross : ∀ (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
        (appendReservedOwner C D) (joinVectors (fun i : Fin l=>v (C i.succ)) (fun _ : Fin 1=>v D)))
       (δ : Nat→Nat) (PB : HistoricalCompactOn R0 W0 ω v δ) (_ : StrictSteps δ),
       dot P.val PB.val=0 ∧ ∀ i,dot (joinVectors E T i) PB.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  let good := fun C=>C∈base
  let D0 : Fin 0→CentroidBlock m := fun i=>Fin.elim0 i
  let w0 : Fin 0→R := fun i=>Fin.elim0 i
  let J0 : Fin ((h+k)+1)→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) P.val (joinVectors E T)
  let J := joinVectors J0 (fun i=>v (D0 i))
  have pp : 0<dot P.val P.val := by
    obtain ⟨i,hi⟩ := physical_covering_val_nonzero_of_weight_zero P bz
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
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero] using P.Wval i)
        (fun j=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using hW i j) j) (fun i=>Fin.elim0 i) j
  have jy i j : dot (J i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (J i) (y j)=0)
      (fun i=>Fin.cases (motive:=fun i=>dot (J (Fin.castAdd 0 i)) (y j)=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero] using Py j)
        (fun i=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using Hy i j) i) (fun i=>Fin.elim0 i) i
  have pn : ∃ i,PA.val i≠0 := by
    apply Classical.byContradiction
    intro no
    have z : PA.val=(fun _=>0) := funext (fun i=>Classical.byContradiction (fun e=>no ⟨i,e⟩))
    have m := PA.mass
    rw [az,z] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  have cancel : PA.val=(fun j=> -(r*P.val j+coordinates (fun i=>v (D0 i)) w0 j)) := by
    simpa only [coordinates,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using opp
  obtain ⟨stage⟩ := historical_centered_head_guard_family_calibrated_stage_seven L σ ss PA P rate pick pickEq ag bg ai bi ab
    D0 (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
    (fun i=>Fin.elim0 i) i₀ j₀ K0 sp WL iw iv r w0 rp (fun i=>Fin.elim0 i) az bz cancel pn jI jW
  let M := entryJoin3 A B D0
  have Mmem z : M z∈base := Fin.addCases (motive:=fun z=>M z∈base)
    (fun z=>Fin.addCases (motive:=fun z=>M (Fin.castAdd 0 z)∈base)
      (fun i=>by simpa only [M,entryJoin3_left] using ag i)
      (fun i=>by simpa only [M,entryJoin3_middle] using bg i) z) (fun i=>Fin.elim0 i) z
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint _ _ ai bi ab) (fun _ j=>Fin.elim0 j) (fun _ j=>Fin.elim0 j)
  have Mf i j : F i≠M j := Fin.addCases (motive:=fun j=>F i≠M j)
    (fun j=>Fin.addCases (motive:=fun j=>F i≠M (Fin.castAdd 0 j))
      (fun j=>by simpa only [M,entryJoin3_left] using fa i j)
      (fun j=>by simpa only [M,entryJoin3_middle] using fb i j) j) (fun j=>Fin.elim0 j) j
  have MC u j : C u≠M j := Fin.addCases (motive:=fun j=>C u≠M j)
    (fun j=>Fin.addCases (motive:=fun j=>C u≠M (Fin.castAdd 0 j))
      (fun j=>by simpa only [M,entryJoin3_left] using ca u j)
      (fun j=>by simpa only [M,entryJoin3_middle] using cb u j) j) (fun j=>Fin.elim0 j) j
  let R' := fun j : Fin l=>v (C j.succ)
  have JT i j : dot (J i) (R' j)=0 :=
    Fin.addCases (motive:=fun i=>dot (J i) (R' j)=0)
      (fun i=>Fin.cases (motive:=fun i=>dot (J (Fin.castAdd 0 i)) (R' j)=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero,R'] using TP j)
        (fun i=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ,R'] using TH i j) i)
      (fun i=>Fin.elim0 i) i
  have JJ i : dot (J i) Jp.val=0 :=
    Fin.addCases (motive:=fun i=>dot (J i) Jp.val=0)
      (fun i=>Fin.cases (motive:=fun i=>dot (J (Fin.castAdd 0 i)) Jp.val=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero] using PJ)
        (fun i=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using HJ i) i)
      (fun i=>Fin.elim0 i) i
  have JD j : dot (J j) (v D)=0 :=
    Fin.addCases (motive:=fun j=>dot (J j) (v D)=0)
      (fun j=>Fin.cases (motive:=fun j=>dot (J (Fin.castAdd 0 j)) (v D)=0)
        (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero] using PD)
        (fun j=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using HD j) j)
      (fun i=>Fin.elim0 i) j
  have MD j : D≠M j := Fin.addCases (motive:=fun j=>D≠M j)
    (fun j=>Fin.addCases (motive:=fun j=>D≠M (Fin.castAdd 0 j))
      (fun i=>by simpa only [M,entryJoin3_left] using da i)
      (fun i=>by simpa only [M,entryJoin3_middle] using db i) j) (fun i=>Fin.elim0 i) j
  cases b with
  | zero => exact Fin.elim0 j₀
  | succ b =>
    exact history_retained_guard_plane_closed_of_cross stage Jp center Mmem Mi cg ci MC cz lc lp lz
      D dg dz MD dc dn F fg fi Mf fc df y yl kk K0 sp WL iw iv jI TI jW TW JT JJ TJ JD TD jy TY
      (fun R0 δ PB ds j=>by
        obtain ⟨p,e⟩ := cross R0 δ PB ds
        exact Fin.addCases (motive:=fun j=>dot (J j) PB.val=0)
          (fun j=>Fin.cases (motive:=fun j=>dot (J (Fin.castAdd 0 j)) PB.val=0)
            (by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_zero] using p)
            (fun j=>by simpa only [J,J0,joinVectors,Fin.addCases_left,Fin.cases_succ] using e j) j)
          (fun i=>Fin.elim0 i) j)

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
