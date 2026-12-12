import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthGuardTriangleHistoricalCross
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)


set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_triangle_one_retained_one_guard_rank_four_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j l : Fin B.q) (ij : i≠j) (li : l≠i) (lj : l≠j)
    (d g : Fin B.b) (gd : g≠d) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (rank : (B.k i+B.k j)+B.k l=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (ql : dot (P.cov j).pk.val (P.cov l).pk.val=0)
    (dl : dot (v (B.D d)) (P.cov l).pk.val=0)
    (qg : dot (P.cov j).pk.val (v (B.D g))=0)
    (dg : dot (v (B.D d)) (v (B.D g))=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨EI,EW,ext,ag,ai,sep,⟨L⟩⟩ :=
    B.rank_guard_triple_general_stage P i j ij d iz jz tri ind K0 sp y yl
  let E : Fin ((B.k i+B.k j)+1+1)→Fin (n+7)→R := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
    (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
  let G := fun (z : Fin B.q) (N : Nat) (picker : Fin N→Fin (B.k z+1))=>
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun a=>⟨z,picker a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (G z 1 (fun _=>a)).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (G z 1 (fun _=>a)).2.1 0 (Fin.natAdd B.q b)
  have er a b : dot (E a) (v (B.A l b))=0 := ext _
    ((dot_comm _ _).trans (MC l b j)) ((dot_comm _ _).trans (B.ed l b d))
    (fun u=>B.ao i l (Ne.symm li) u.succ b) (fun u=>B.ao j l (Ne.symm lj) u.succ b) a
  have ey a b : dot (E a) (y b)=0 := ext _ (qy b) (dy b)
    (fun u=>MY i u.succ b) (fun u=>MY j u.succ b) a
  have ep a : dot (E a) (P.cov l).pk.val=0 := ext _ ql dl
    (fun u=>MC i u.succ l) (fun u=>MC j u.succ l) a
  have eg a : dot (E a) (v (B.D g))=0 := ext _ qg dg (fun u=>B.ed i u.succ g) (fun u=>B.ed j u.succ g) a
  exact B.history_one_cover_guard_line_closes_with_lineage l i li g P K0 sp y yl (by omega) L ag ai
    (fun a=>sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a)))
    (fun a=>sep _ (B.dis l i li a) (B.dis l j lj a) (Ne.symm (B.da d l a)))
    (sep _ (B.da g i) (B.da g j) (fun h=>gd (B.di h))) EI EW ey er ep eg (by
      intro L0 δ ds Y _φ _fs _clk a
      let M := B.activatesOneSites l g
      have apart z (zl : z≠l) b c : B.A z b≠M c :=
        Fin.addCases (motive:=fun c=>B.A z b≠M c)
          (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis z l zl b c)
          (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da g z b)) c
      have da c : B.D d≠M c := Fin.addCases (motive:=fun c=>B.D d≠M c)
        (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da d l c)
        (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun h=>gd (B.di h.symm)) c
      exact B.guard_triangle_historical_cross P i j d iz jz tri L0 δ ds Y (apart i (Ne.symm li))
        (apart j (Ne.symm lj)) da sp a)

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
