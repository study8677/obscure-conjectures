import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNFourteenthRankFourLoneGuardInitialUntilMixedPair
import AWGNFourteenthSuccessiveGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_after_mixed_pair_plane {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d : Fin B.b) (rank : (B.k i+B.k j)+B.k k=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (r : R) (rp : 0<r) (iz : (P.cov i).pk.weight=0)
    (opp : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) :
    let E := B.activatesOneProbes i d
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let Q := joinVectors E (joinVectors T U)
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    ∃ (L : LowOneGuardInitialActivationSevenResidual B i j d P y) (σ : Nat→Nat) (_ss : StrictSteps σ)
      (X : HistoricalCompactOn L.stage P.W0 ω v σ),
      (∀ a b,B.A k a≠B.activatesOneSites i d b) ∧ CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ a b,dot (Q a) (y b)=0) ∧
      (∀ a,dot (Q a) (P.cov j).pk.val=0) ∧ (∀ a,dot (Q a) (P.cov k).pk.val=0) ∧
      ThreeGuardPlaneCircuit (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
        (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))) y := by
  intro E T U Q
  obtain ⟨L⟩ := B.low_one_guard_initial_activation i j ij d P iz r rp opp K0 sp y yl
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k ik d P iz r rp opp K0 sp y yl
  have ti : CoordinateIndependent (joinVectors T U) :=
    AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent j) (B.tail_independent k)
      (fun a b=>B.ao j k jk a.succ b.succ)
  have qi : CoordinateIndependent Q :=
    AwgnFieldProjection.independent_orthogonal_join _ _ L.pInd ti
      (fun a b=>Fin.addCases (motive:=fun b=>dot (E a) (joinVectors T U b)=0)
        (fun b=>by simpa only [T,joinVectors,Fin.addCases_left] using L.pTail a b.succ)
        (fun b=>by simpa only [U,joinVectors,Fin.addCases_right] using Kp.pTail a b.succ) b)
  let sel : Fin (B.k j+B.k k)→Sigma (fun a : Fin B.q=>Fin (B.k a+1)) :=
    Fin.addCases (motive:=fun _=>Sigma (fun a : Fin B.q=>Fin (B.k a+1))) (fun a=>⟨j,a.succ⟩) (fun a=>⟨k,a.succ⟩)
  have vals a : joinVectors T U a=v (B.A (sel a).1 (sel a).2) :=
    Fin.addCases (motive:=fun a=>joinVectors T U a=v (B.A (sel a).1 (sel a).2))
      (fun a=>by
        have h : sel (Fin.castAdd (B.k k) a)=⟨j,a.succ⟩ := Fin.addCases_left a
        rw [h]
        simp only [T,joinVectors,Fin.addCases_left])
      (fun a=>by
        have h : sel (Fin.natAdd (B.k j) a)=⟨k,a.succ⟩ := Fin.addCases_right a
        rw [h]
        simp only [U,joinVectors,Fin.addCases_right]) a
  have g := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    sel id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have mp a b : dot (joinVectors T U a) (P.cov b).pk.val=0 := by
    rw [vals]
    simpa only [Fin.addCases_left] using g.2.1 a (Fin.castAdd f b)
  have my a b : dot (joinVectors T U a) (y b)=0 := by
    rw [vals]
    simpa only [Fin.addCases_right] using g.2.1 a (Fin.natAdd B.q b)
  have mw a b : dot (P.W0 a) (joinVectors T U b)=0 := by
    rw [vals]
    have m := B.am (sel b).1 (sel b).2
    exact (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      s K P.H P.Q P.S P.G P.frame).2.1 _ m _ _
      (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using L.pW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using mw a b) b
  have qy a b : dot (Q a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y b)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using L.pY a b)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using my a b) a
  have qj a : dot (Q a) (P.cov j).pk.val=0 := Fin.addCases (motive:=fun a=>dot (Q a) (P.cov j).pk.val=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using L.pJ a)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using mp a j) a
  have qk a : dot (Q a) (P.cov k).pk.val=0 := Fin.addCases (motive:=fun a=>dot (Q a) (P.cov k).pk.val=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using Kp.pJ a)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using mp a k) a
  rcases B.successive_guards_secondary_plane j k jk P sp y yl (by omega) L.stage L.mem L.inj L.jdis Kp.jdis L.fdis
    qi qw qy qj qk with done|⟨σ,ss,X,plane⟩
  · exact Or.inl done
  · exact Or.inr ⟨L,σ,ss,X,Kp.jdis,qi,qw,qy,qj,qk,plane⟩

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
