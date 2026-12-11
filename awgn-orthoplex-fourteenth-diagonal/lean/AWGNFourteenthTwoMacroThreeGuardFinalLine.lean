import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven
import AWGNFourteenthLowAllGuardsInitialActivationSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 17000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_macro_four_tail_all_guards_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j) (size : B.k i+B.b+B.k j=6)
    (iz : (P.cov i).pk.weight=0) (r : Fin B.b→R) (rp : ∀ d,0<r d)
    (anti : (P.cov i).pk.val=(fun a=> -(coordinates (fun d=>v (B.D d)) r a)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨H⟩ := B.low_all_guards_initial_activation i j ij P iz r rp anti K0 sp y yl
  let good := fun D=>D∈base
  let M := B.activatesAllSites i
  let E := B.activatesAllProbes i
  let C := B.A j
  let p := (P.cov j).pk
  let T := fun a : Fin (B.k j)=>v (C a.succ)
  let N := joinVectors E T
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join E T H.pInd
    (B.tail_independent j) (fun a b=>H.pTail a b.succ)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have nw a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by
      simp only [N,joinVectors,Fin.addCases_right,T,C]
      exact geom.2.1 _ (B.am j b.succ) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j b.succ)) a) b
  have np a : dot (N a) p.val=0 := Fin.addCases (motive:=fun a=>dot (N a) p.val=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pJ a)
    (fun a=>by simpa only [N,T,C,joinVectors,Fin.addCases_right] using p.Aval a.succ) a
  let geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k j)=>⟨j,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ny a l : dot (N a) (y l)=0 := Fin.addCases (motive:=fun a=>dot (N a) (y l)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pY a l)
    (fun a=>by simpa only [N,T,C,joinVectors,Fin.addCases_right] using geo.2.1 a (Fin.natAdd B.q l)) a
  have need (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good C s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov j).centered P.WL P.frame (B.am j) z (B.lp j) (B.lm j) (B.lz j) (fun a=>P.iv _ (B.am j a))
  exact history_one_retained_final_line_arbitrary_head_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame
    M (by omega) H.mem H.inj E H.stage C (B.am j) (B.ai j) H.jdis ω v (B.az j) (B.l j) (B.lp j) (B.lz j) p need
    B.F B.fm B.fi H.fdis (fun i=>B.fa i j) y yl size Ni nw np ny P.iw P.iv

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
