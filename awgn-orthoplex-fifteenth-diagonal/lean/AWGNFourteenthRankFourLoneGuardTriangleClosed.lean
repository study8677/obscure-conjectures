import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven
import AWGNFourteenthRankThreeGuardTriangleExterior
import AWGNFourteenthRankThreeGuardTripleCalibrated

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_triangle_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rk : (B.k i+B.k j)+B.k k=4) (d : Fin B.b)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let good := fun D=>D∈base
  let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
  let Tail := joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))
  let E : Fin (((B.k i+B.k j)+1)+1)→Fin (n+7)→R :=
    Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) Tail)
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors E T
  obtain ⟨WQ,QI,Mg,Mi,⟨act⟩⟩ := B.rank_three_guard_triple_first_calibrated P i j k ij ik jk d iz jz tri ind K0 sp y yl
  obtain ⟨Ek,Ey⟩ := B.rank_three_guard_triangle_exterior P i j k ik jk d iz jz tri y yl
  let p := (P.cov k).pk
  let gg := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have pT a : dot (T a) p.val=0 := by simpa only [T,p,Fin.addCases_left] using gg.2.1 a (Fin.castAdd f k)
  have yT a j : dot (T a) (y j)=0 := by simpa only [T,Fin.addCases_right] using gg.2.1 a (Fin.natAdd B.q j)
  have pQ a : dot (Q a) p.val=0 := Fin.addCases (motive:=fun a=>dot (Q a) p.val=0)
    (fun a=>by simp only [Q,joinVectors,Fin.addCases_left];exact Ek a)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using pT a) a
  have yQ a j : dot (Q a) (y j)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y j)=0)
    (fun a=>by simp only [Q,joinVectors,Fin.addCases_left];exact Ey a j)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using yT a j) a
  have Msep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) (xd : X≠B.D d) a : X≠M a := by
    refine Fin.addCases (motive:=fun a=>X≠M a) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>X≠M (Fin.castAdd 1 a)) ?_ ?_ a
      · intro a;simpa only [M,entryJoin3_left] using xi a
      · intro a;simpa only [M,entryJoin3_middle] using xj a
    · intro a;simpa only [M,entryJoin3_right] using xd
  have cm a : ∀ b,B.A k a≠M b := Msep _ (B.dis k i (Ne.symm ik) a) (B.dis k j (Ne.symm jk) a) (Ne.symm (B.da d k a))
  have fm a : ∀ b,B.F a≠M b := Msep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have need (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (B.A k) s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  exact history_one_retained_final_line_arbitrary_head_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame M (by omega) Mg Mi E act
    (B.A k) (B.am k) (B.ai k) cm ω v (B.az k) (B.l k) (B.lp k) (B.lz k) p need
    B.F B.fm B.fi fm (fun a=>B.fa a k) y yl (by omega) QI WQ pQ yQ P.iw P.iv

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
