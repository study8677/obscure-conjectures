import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNFourteenthRankFourLoneGuardAfterMixedPairUntilTriangle
import AWGNOneHistoryTwoArbitraryCoverTriangleSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_after_mixed_pair_complete {m n f h : Nat}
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
    let _Q := joinVectors E (joinVectors T U)
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro E T U Q
  rcases B.rank_four_lone_guard_after_mixed_pair_until_triangle i j k ij ik jk d rank P K0 sp y yl r rp iz opp with
    done|⟨L,σ,ss,X,kd,qi,qw,qy,qj,qk,wz,⟨a,ap,bal,ind⟩,fy⟩
  · exact done
  let C : Fin 2→Fin (n+7)→R := Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)
  let J := joinVectors C Q
  have zi : CoordinateIndependent C := ind
  have cw a b : dot (P.W0 a) (C b)=0 :=
    Fin.cases (motive:=fun b=>dot (P.W0 a) (C b)=0) ((P.cov j).pk.Wval a) (fun _=>(P.cov k).pk.Wval a) b
  have cy a b : dot (C a) (y b)=0 := fy a.succ b
  have vc a b : dot (Q a) (C b)=0 :=
    Fin.cases (motive:=fun b=>dot (Q a) (C b)=0) (qj a) (fun _=>qk a) b
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ zi qi
    (fun a b=>(dot_comm _ _).trans (vc b a))
  have jw a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using cw a b)
    (fun b=>by
      have h := qw a b
      change dot (P.W0 a) (Q b)=0 at h
      simpa only [J,joinVectors,Fin.addCases_right] using h) b
  have jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using cy a b)
    (fun a=>by
      have h := qy a b
      change dot (Q a) (y b)=0 at h
      simpa only [J,joinVectors,Fin.addCases_right] using h) a
  let c : Fin 2→R := fun i=>a i.succ/a 0
  have cp i : 0<c i := (dual_positive_quantities_nonzero _ _ (ap i.succ) (ap 0)).2.2.2
  have dep : coordinates C c=(fun b=> -(X.val b)) := by
    funext b
    have H := congrFun bal b
    rw [awgn_coordinates_three] at H
    change a 0*X.val b+a 1*C 0 b+a 2*C 1 b=0 at H
    have hn := awgn_normalize_quad (a 0) (a 1) (a 2) 0 (X.val b) (C 0 b) (C 1 b) 0 (ap 0)
      (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using H)
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (a 1/a 0)*C 0 b+(a 2/a 0)*C 1 b= -(X.val b)
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at hn
    grind only
  let τ := fun t=>L.stage.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let ps := P.rebase τ ts
  have jz : (ps.cov j).pk.weight=0 := wz 1
  have kz : (ps.cov k).pk.weight=0 := wz 2
  obtain ⟨ratesJ⟩ := (ps.cov j).centered ps.WL ps.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j)
    (fun a b=>ps.iv _ (B.am j a) b)
  obtain ⟨ratesK⟩ := (ps.cov k).centered ps.WL ps.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a b=>ps.iv _ (B.am k a) b)
  let Q' := joinVectors (joinVectors E T) U
  have len : ((B.k i+1)+B.k j)+B.k k=(B.k i+1)+(B.k j+B.k k) := Nat.add_assoc _ _ _
  have row b : Q' b=Q (Fin.cast len b) := by
    refine Fin.addCases (motive:=fun b=>Q' b=Q (Fin.cast len b)) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>Q' (Fin.castAdd (B.k k) b)=Q (Fin.cast len (Fin.castAdd (B.k k) b))) ?_ ?_ b
      · intro b
        rw [show Fin.cast len (Fin.castAdd (B.k k) (Fin.castAdd (B.k j) b))=Fin.castAdd (B.k j+B.k k) b from Fin.ext rfl]
        simp only [Q,Q',joinVectors,Fin.addCases_left]
      · intro b
        rw [show Fin.cast len (Fin.castAdd (B.k k) (Fin.natAdd (B.k i+1) b))=
          Fin.natAdd (B.k i+1) (Fin.castAdd (B.k k) b) from Fin.ext rfl]
        simp only [Q,Q',joinVectors,Fin.addCases_left,Fin.addCases_right]
    · intro b
      rw [show Fin.cast len (Fin.natAdd ((B.k i+1)+B.k j) b)=
        Fin.natAdd (B.k i+1) (Fin.natAdd (B.k j) b) from Fin.ext (Nat.add_assoc _ _ _)]
      simp only [Q,Q',joinVectors,Fin.addCases_right]
  let J' := joinVectors C Q'
  have len' := congrArg (2+·) len
  have rowJ b : J' b=J (Fin.cast len' b) :=
    Fin.addCases (motive:=fun b=>J' b=J (Fin.cast len' b))
      (fun b=>by
        rw [show Fin.cast len' (Fin.castAdd (((B.k i+1)+B.k j)+B.k k) b)=
          Fin.castAdd ((B.k i+1)+(B.k j+B.k k)) b from Fin.ext rfl]
        simp only [J,J',joinVectors,Fin.addCases_left])
      (fun b=>by
        rw [show Fin.cast len' (Fin.natAdd 2 b)=Fin.natAdd 2 (Fin.cast len b) from Fin.ext rfl]
        simpa only [J,J',joinVectors,Fin.addCases_right] using row b) b
  have ji' : CoordinateIndependent J' := by rw [funext rowJ];exact independent_rows_cast len' J ji
  have jw' a b : dot (P.W0 a) (J' b)=0 := (congrArg (dot (P.W0 a)) (rowJ b)).trans (jw a _)
  have jy' a b : dot (J' a) (y b)=0 := (congrArg (fun x=>dot x (y b)) (rowJ a)).trans (jy _ b)
  exact Or.inr (Or.inr (one_history_two_arbitrary_cover_triangle_terminal_seven L.stage σ ss X
    (P.cov j).pk (P.cov k).pk (wz 0) (wz 1) (wz 2) L.mem (B.am j) (B.am k) L.inj (B.ai j) (B.ai k)
    (fun a b=>Ne.symm (L.jdis b a)) (fun a b=>Ne.symm (kd b a)) (B.dis j k jk) c cp dep B.F B.fm
    L.fdis (fun a b=>B.fa a j b) (fun a b=>B.fa a k b) y yl K0 sp P.WL P.iw P.iv (by omega)
    ji' jw' jy' ratesJ ratesK))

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
