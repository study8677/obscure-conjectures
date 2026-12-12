import AWGNThreePlaneOpposedPairOrientation
import AWGNHistoryRetainedOpposedWithSpareGuardSeven
import AWGNHistoryAbsorbGuardWithRetainedLineSeven
import AWGNCoverAbsorbGuardWithRetainedHistoryLineSeven
import AWGNFourteenthGuardTriangleHistoricalCross
import AWGNHistoryRetainedGuardPlaneFullOrPair
import AWGNFourteenthRankThreeGuardTriangleExterior
import AWGNFourteenthRankThreeGuardTripleCalibrated

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem history_retained_guard_plane_closed_of_cross {m n a b e f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (act : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {B : Fin (b+1)→CentroidBlock m}
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (need : p.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v p))
    (Ag : ∀ a,A a∈base) (Ai : Function.Injective A)
    (Bg : ∀ b,B b∈base) (Bi : Function.Injective B)
    (ba : ∀ b a,B b≠A a) (bz : ∀ b,ω (B b)=0) (l : Fin (b+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun b=>v (B b)) l=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (dn : ∃ j,v D j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ f,F f∈base) (fi : Function.Injective F)
    (fa : ∀ f a,F f≠A a) (fb : ∀ f b,F f≠B b) (df : ∀ f,D≠F f)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+b=5) (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (eI : CoordinateIndependent E) (tI : CoordinateIndependent (fun j : Fin b=>v (B j.succ)))
    (eW : ∀ i j,dot (W0 i) (E j)=0) (tW : ∀ i (j : Fin b),dot (W0 i) (v (B j.succ))=0)
    (eT : ∀ i (j : Fin b),dot (E i) (v (B j.succ))=0)
    (eP : ∀ i,dot (E i) p.val=0) (tP : ∀ j : Fin b,dot (v (B j.succ)) p.val=0)
    (ed : ∀ i,dot (E i) (v D)=0) (td : ∀ j : Fin b,dot (v (B j.succ)) (v D)=0)
    (ey : ∀ i j,dot (E i) (y j)=0) (ty : ∀ (i : Fin b) j,dot (v (B i.succ)) (y j)=0)
    (cross : ∀ (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
        (appendReservedOwner B D) (joinVectors (fun i : Fin b=>v (B i.succ)) (fun _ : Fin 1=>v D)))
       (δ : Nat→Nat) (PB : HistoricalCompactOn R0 W0 ω v δ) (_ : StrictSteps δ),∀ i,dot (E i) PB.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  let T := fun j : Fin b=>v (B j.succ)
  let U := joinVectors E T
  have ui : CoordinateIndependent U := AwgnFieldProjection.independent_orthogonal_join _ _ eI tI eT
  have uw i j : dot (W0 i) (U j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (U j)=0)
    (fun j=>by simpa only [U,joinVectors,Fin.addCases_left] using eW i j)
    (fun j=>by simpa only [U,joinVectors,Fin.addCases_right,T] using tW i j) j
  have pu j : dot (U j) p.val=0 := Fin.addCases (motive:=fun j=>dot (U j) p.val=0)
    (fun j=>by simpa only [U,joinVectors,Fin.addCases_left] using eP j)
    (fun j=>by simpa only [U,joinVectors,Fin.addCases_right,T] using tP j) j
  have du j : dot (U j) (v D)=0 := Fin.addCases (motive:=fun j=>dot (U j) (v D)=0)
    (fun j=>by simpa only [U,joinVectors,Fin.addCases_left] using ed j)
    (fun j=>by simpa only [U,joinVectors,Fin.addCases_right,T] using td j) j
  have yu i j : dot (U i) (y j)=0 := Fin.addCases (motive:=fun i=>dot (U i) (y j)=0)
    (fun i=>by simpa only [U,joinVectors,Fin.addCases_left] using ey i j)
    (fun i=>by simpa only [U,joinVectors,Fin.addCases_right,T] using ty i j) i
  rcases history_retained_guard_plane_full_or_pair act p need T Fin.succ
    (fun _=>rfl) dim Ag Ai Bg Bi (fun i j=>Ne.symm (ba j i)) bz l lp lz D dg da db dz dn
    F fg fi fa fb df y yl K0 sp WL iw iv ui uw pu du yu with win|win|⟨σ,ss,PA,pair⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr win)
  · let V : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases p.val (fun _ : Fin 1=>v D))
    let g : Fin 3→R := Fin.cases PA.weight (Fin.cases p.weight (fun _ : Fin 1=>(0:R)))
    have pair' : ∃ a b : Fin 3,a≠b ∧ CompactPlaneOpposedExterior V g y a b := pair
    have dp : 0<dot (v D) (v D) := by
      obtain ⟨j,jn⟩ := dn
      have nn := AwgnFieldProjection.dot_self_nonneg (v D)
      apply Classical.byContradiction
      intro no
      exact jn (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
    rcases three_plane_opposed_exterior_orient pair' with h|h|h
    · obtain ⟨hz,pz,r,rp,re,orth,fin⟩ := h
      obtain ⟨rate⟩ := need pz
      have ort : dot p.val (v D)=0 := (orth 2 (by decide) (by decide)).2
      have py u : dot p.val (y u)=0 := (fin u).2
      have opp : PA.val=(fun j=> -(r*p.val j)) := funext (fun j=>awgn_add_eq_zero_negative _ _ (re j))
      exact Or.inr (Or.inr (history_retained_opposed_with_spare_guard_seven act σ ss PA p rate Fin.succ
        (fun _=>rfl) Ag Bg Ai Bi (fun i j=>Ne.symm (ba j i)) 0 0 K0 sp WL iw iv
        r rp hz pz opp ui uw pu dim D dg dz da db dn ort du F fg fa fb df y yl py yu))
    · obtain ⟨hz,_,r,rp,re,orth,fin⟩ := h
      have op : PA.val=(fun j=> -(r*v D j)) := funext (fun j=>awgn_add_eq_zero_negative _ _ (re j))
      have gp : dot (v D) p.val=0 := (orth 1 (by decide) (by decide)).2
      have gy u : dot (v D) (y u)=0 := (fin u).2
      exact Or.inr (history_absorb_guard_with_retained_line_seven act σ ss PA p need
        Ag Ai Bg Bi ba bz l lp lz D dg da db dz dp r rp hz op K0 sp WL iw iv F fg fi fa fb df y yl (by omega)
        eI tI eW eT ed (fun i=>(dot_comm _ _).trans (td i)) eP tP gp ey ty gy)
    · obtain ⟨pz,_,r,rp,re,orth,fin⟩ := h
      obtain ⟨rate⟩ := need pz
      have ga : dot (v D) PA.val=0 := (orth 0 (by decide) (by decide)).2
      have gy u : dot (v D) (y u)=0 := (fin u).2
      have op : p.val=(fun j=> -(r*v D j)) := funext (fun j=>awgn_add_eq_zero_negative _ _ (re j))
      have ta a : dot (T a) PA.val=0 := PA.orthogonalPositiveCore B Bg bz ba l lp lz a.succ
      exact Or.inr (cover_absorb_guard_with_retained_history_line_seven act σ ss PA p rate (by omega)
        Ag Ai Bg Bi ba D dg da db dz dp r rp pz op K0 sp WL iw iv F fg fi fa fb df y yl (by omega)
        eI tI eW eT ed (fun i=>(dot_comm _ _).trans (td i)) ta ga ey ty gy cross)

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
