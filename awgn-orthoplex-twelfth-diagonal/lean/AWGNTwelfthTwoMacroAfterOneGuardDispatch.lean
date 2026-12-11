import AWGNTwelfthTwoMacroSpentOneGuardPlane
import AWGNTwelfthTwoGuardHistoryThreeTailLine
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem LowOneGuardInitialActivationSixResidual.three_tail_spare_guard_until_two_pairs_and_triple {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {l : Fin B.b} (H : LowOneGuardInitialActivationSixResidual B i j l P y)
    (rank : B.k i+B.k j=3) (d : Fin B.b) (dl : d≠l)
    (r : R) (rp : 0<r) (iz : (P.cov i).pk.weight=0)
    (op : ∀ a,(P.cov i).pk.val a+r*v (B.D l) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSixResidual base Z B.F (f+1) ∨
    ∃ σ : Nat→Nat,StrictSteps σ ∧
    ∃ C : HistoricalCompactOn H.stage P.W0 ω v σ,
    let p := (P.cov j).pk
    let V := Fin.lastCases (motive:=fun _=>Fin (n+6)→R) (v (B.D d))
      (Fin.cases C.val (fun _ : Fin 1=>p.val))
    let g := Fin.lastCases (motive:=fun _=>R) 0 (Fin.cases C.weight (fun _ : Fin 1=>p.weight))
    (PlanePairSupport V g y 0 1 ∨ PlanePairSupport V g y 1 2) ∨
    (C.weight=0 ∧ p.weight=0 ∧ (∀ u,y u=(fun _=>0)) ∧
      PositiveTripleCancellation C.val p.val (v (B.D d)) ∧
      CoordinateIndependent (Fin.cases (motive:=fun _=>Fin (n+6)→R) p.val (fun _ : Fin 1=>v (B.D d)))) := by
  classical
  let pk := (P.cov i).pk
  let U := fun t=>coordinates (fun a=>Z t (B.A i a)) (pk.α t)
  let P0 := fun t=>orthogonalResidual (fun a=>P.W t (pk.p a)) (pk.h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P0 t) 0
  let dw := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D d)) 0
  have pol : dot pk.val (v (B.D d))≤0 :=
    normalized_relative_pair_score_nonpositive _ P0 (fun t=>Z t (B.D d)) w dw K 0 0 pk.val (v (B.D d))
      (covering_simplex_external_relative pk _ (B.dm d) (B.da d i))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (iz ▸ pk.weightL) (B.dz d ▸ P.iw _ (B.dm d)) (by rw [AwgnFieldToolkit.zero_mul]) pk.valL (P.iv _ (B.dm d))
  have cross : dot (v (B.D l)) (v (B.D d))=0 := by
    have eq : pk.val=(fun a=>(-r)*v (B.D l) a) := funext (fun a=>by have q:=op a;grind only)
    rw [eq,dot_scale_left_real] at pol
    have hh : r*(-dot (v (B.D l)) (v (B.D d)))≤r*0 := by
      rw [AwgnFieldToolkit.mul_zero,show r*(-dot (v (B.D l)) (v (B.D d)))=(-r)*dot (v (B.D l)) (v (B.D d)) by grind only]
      exact pol
    have lhs := positive_scale_le_cancel rp hh
    have rhs := B.doff l d (Ne.symm dl)
    grind only
  obtain ⟨σ,ss,C,out⟩ := H.three_tail_spare_guard_plane rank d dl cross sp yl
  rcases out with ok|⟨_rel,a,I,c,lo,hi,Ii,I0,cp,cz,bas,other,full⟩
  · exact Or.inl ok
  let p := (P.cov j).pk
  let V := Fin.lastCases (motive:=fun _=>Fin (n+6)→R) (v (B.D d))
    (Fin.cases C.val (fun _ : Fin 1=>p.val))
  let g := Fin.lastCases (motive:=fun _=>R) 0 (Fin.cases C.weight (fun _ : Fin 1=>p.weight))
  have z0 : V 0=C.val := rfl
  have z1 : V 1=p.val := rfl
  have z2 : V 2=v (B.D d) := rfl
  have cs := three_ray_plane_circuit (Fin.cases C.weight (fun _ : Fin 1=>p.weight))
    (Fin.cases (motive:=fun _=>Fin (n+6)→R) C.val (fun _ : Fin 1=>p.val)) (v (B.D d)) y _ I c lo hi Ii cp I0 cz bas other full
  rcases cs with ⟨b,e,ne,support⟩|⟨gz,fz,tri,bi⟩
  · rcases plane_pair_support_explicit V g y b e ne support with keep|⟨hz,_dz,cancel,_orth,_yo⟩|keep
    · exact Or.inr (Or.inr (Or.inr ⟨σ,ss,C,Or.inl (Or.inl keep)⟩))
    · have t : PositivePairCancellation (V 0) (V 2) := cancel
      rw [z0,z2] at t
      obtain ⟨c,cp,op'⟩ := positive_pair_ratio t
      have wz : C.weight=0 := hz
      have mass : coordSize C.val=1 := by have m:=C.mass; rwa [wz,AwgnFieldToolkit.zero_add] at m
      obtain ⟨H'⟩ := H.old_absorbs_spare d (Ne.symm dl) r rp op σ ss C.val C.block c cp op' mass K0 sp yl
        (wz ▸ C.limW) C.limV C.global
      rcases H'.three_tail_final_line rank K0 sp yl with two|one
      · exact Or.inr (Or.inl two)
      · exact Or.inr (Or.inr (Or.inl one))
    · exact Or.inr (Or.inr (Or.inr ⟨σ,ss,C,Or.inl (Or.inr keep)⟩))
  · have e : (fun a : Fin 2=>V a.succ)=
        Fin.cases (motive:=fun _=>Fin (n+6)→R) p.val (fun _ : Fin 1=>v (B.D d)) := by
      have all : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
      funext a
      rcases all a with rfl|rfl
      · exact z1
      · exact z2
    have t : PositiveTripleCancellation (V 0) (V 1) (V 2) := tri
    rw [z0,z1,z2] at t
    exact Or.inr (Or.inr (Or.inr ⟨σ,ss,C,Or.inr ⟨gz 0,gz 1,fun j=>(fz j).1,t,e ▸ bi⟩⟩))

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
