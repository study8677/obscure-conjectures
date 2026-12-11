import AWGNTwelfthTwoMacroTwoGuardOnlyMixedPending
import AWGNTwelfthTwoMacroAfterOneGuardDispatch
import AWGNTwelfthTwoMacroDisjointGuardsThreeTail
import AWGNTwelfthSecondaryRetainedPairSpare
import AWGNTwelfthSecondaryRetainedPairTriple

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 19000000 in
theorem TenthLowFamilyLabelsSixResidual.two_macro_two_guards_only_retained_triangle_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    ∃ (i j : Fin B.q) (l d : Fin B.b) (r : R), i≠j ∧ l≠d ∧
      B.k i=1 ∧ B.k j=2 ∧ 0<r ∧ (P.cov i).pk.weight=0 ∧ (∀ a,(P.cov i).pk.val a+r*v (B.D l) a=0) ∧
      ∃ H : LowOneGuardInitialActivationSixResidual B i j l P y,
        H.secondOpposedMacros ∨ H.secondPositiveTriple d := by
  classical
  rcases B.two_macro_two_guards_only_mixed_pending hq hb hh P dep K0 sp y yl with one|two|mixed
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  obtain ⟨i,j,l,d,r,ij,ld,iz,rp,op⟩ := mixed
  have ht := B.height_count
  have a : B.a=3 := by omega
  have rank : B.k i+B.k j=3 := (B.two_tail_count hq i j ij).trans a
  have ip := B.kpos i
  have jp := B.kpos j
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i j ij l P iz r rp op K0 sp y yl
  rcases H.three_tail_spare_guard_until_two_pairs_and_triple rank d (Ne.symm ld) r rp iz op K0 sp yl with three|two|one|⟨σ,ss,C,branch⟩
  · exact Or.inr (Or.inr (Or.inl three))
  · exact Or.inr (Or.inl two)
  · exact Or.inl one
  let p := (P.cov j).pk
  let V := Fin.lastCases (motive:=fun _=>Fin (n+6)→R) (v (B.D d)) (Fin.cases C.val (fun _ : Fin 1=>p.val))
  have z0 : V 0=C.val := rfl
  have z1 : V 1=p.val := rfl
  have z2 : V 2=v (B.D d) := rfl
  rcases branch with (⟨wz,kz,cancel,_ort,_yo⟩|⟨kz,_wz,cancel,_ort,_yo⟩)|⟨wz,kz,_yz,tri,ind⟩
  · have t : PositivePairCancellation (V 0) (V 1) := cancel
    rw [z0,z1] at t
    obtain ⟨c,cp,re⟩ := positive_pair_ratio t
    have tail (b : Fin (B.k j)) : dot (v (B.A j b.succ)) C.val=0 :=
      C.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) H.jdis (B.l j) (B.lp j) (B.lz j) b.succ
    have pack : H.secondOpposedMacros := ⟨σ,ss,C.weight,C.val,C.block,C.mass,C.limW,C.limV,C.global,
      C.orthW,C.orthE,tail,C.polar,wz,kz,c,cp,re⟩
    by_cases pair : B.k j=1
    · exact Or.inl (H.three_tail_secondary_with_retained_pair_and_spare_terminal rank pair d ld r rp op pack K0 sp yl)
    · exact Or.inr (Or.inr (Or.inr ⟨i,j,l,d,r,ij,ld,by omega,by omega,rp,iz,op,H,Or.inl pack⟩))
  · have t : PositivePairCancellation (V 1) (V 2) := cancel
    rw [z1,z2] at t
    obtain ⟨c,cp,re⟩ := positive_pair_ratio t
    rcases H.three_tail_disjoint_activation_terminal d ij ld rank r c rp cp iz kz op re K0 sp yl with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inl one
  · obtain ⟨a,b,c,ap,bp,cp,re⟩ := tri
    have rb : 0<b/a := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
    have rc : 0<c/a := (dual_positive_quantities_nonzero _ _ cp ap).2.2.2
    have rel u : C.val u+(b/a)*p.val u+(c/a)*v (B.D d) u=0 := by
      have rr := awgn_normalize_quad a b c 0 (C.val u) (p.val u) (v (B.D d) u) 0 ap
        (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using re u)
      simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rr
    have mass : coordSize C.val=1 := by have m:=C.mass; rwa [wz,AwgnFieldToolkit.zero_add] at m
    have pack : H.secondPositiveTriple d := ⟨σ,ss,C.val,C.block,kz,mass,wz ▸ C.limW,C.limV,C.global,b/a,c/a,rb,rc,rel,ind⟩
    by_cases pair : B.k j=1
    · exact Or.inl (H.three_tail_secondary_positive_with_retained_pair_terminal rank pair d ld r rp op pack K0 sp yl)
    · exact Or.inr (Or.inr (Or.inr ⟨i,j,l,d,r,ij,ld,by omega,by omega,rp,iz,op,H,Or.inr pack⟩))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
