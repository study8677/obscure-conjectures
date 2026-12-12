import AWGNFourteenthThreeTailNormalFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_tail_full_circuit_probe {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=3) (hs : B.q+B.b=5)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let le : 5≤B.q+(B.b+f) := by omega
    let E : Fin 4→Fin (n+7)→R := fun i=>V (Fin.castLE le i.succ)
    let T : Fin 3→Fin (n+7)→R := fun i=>v (B.A (B.pick (Fin.cast ha.symm i)).1 (B.pick (Fin.cast ha.symm i)).2)
    let H := joinVectors E T
    CoordinateIndependent E →
    (∀ i j,dot (E i) (y j)=0) →
    CoordinateIndependent H ∧ (∀ i j,dot (P.W0 i) (H j)=0) ∧ (∀ i j,dot (H i) (y j)=0) := by
  intro V le E T H ei ey
  let good := fun D=>D∈base
  let pick (i : Fin 3) := B.pick (Fin.cast ha.symm i)
  have ti : CoordinateIndependent T :=
    independent_rows_cast ha.symm (fun i=>v (B.A (B.pick i).1 (B.pick i).2)) B.ei
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    pick id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
  have tm i u : dot (T i) (P.cov u).pk.val=0 := by
    simpa only [T,pick,Fin.addCases_left] using geom.2.1 i (Fin.castAdd f u)
  have td i d : dot (T i) (v (B.D d))=0 := B.ed (pick i).1 (pick i).2 d
  have ty i u : dot (T i) (y u)=0 := by
    simpa only [T,pick,Fin.addCases_right] using geom.2.1 i (Fin.natAdd B.q u)
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wl D (m : good D) i : dot (P.W0 i) (v D)=0 :=
    phy.2.1 _ m _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) i
  have tv i u : dot (T i) (V u)=0 :=
    Fin.addCases (motive:=fun u=>dot (T i) (V u)=0)
      (fun u=>by simpa only [V,Fin.addCases_left] using tm i u)
      (fun u=>Fin.addCases (motive:=fun u=>dot (T i) (V (Fin.natAdd B.q u))=0)
        (fun u=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using td i u)
        (fun u=>by simpa only [V,Fin.addCases_right] using ty i u) u) u
  have wv i u : dot (P.W0 i) (V u)=0 :=
    Fin.addCases (motive:=fun u=>dot (P.W0 i) (V u)=0)
      (fun u=>by simpa only [V,Fin.addCases_left] using (P.cov u).pk.Wval i)
      (fun u=>Fin.addCases (motive:=fun u=>dot (P.W0 i) (V (Fin.natAdd B.q u))=0)
        (fun u=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using wl _ (B.dm u) i)
        (fun u=>by simpa only [V,Fin.addCases_right] using phy.2.2 _ (B.fm u) _ (yl u) i) u) u
  have wt i u : dot (P.W0 i) (T u)=0 := wl _ (B.am (pick u).1 (pick u).2) i
  refine ⟨AwgnFieldProjection.independent_orthogonal_join _ _ ei ti (fun i j=>(dot_comm _ _).trans (tv j _)),?_,?_⟩
  · intro i j
    exact Fin.addCases (motive:=fun j=>dot (P.W0 i) (H j)=0)
      (fun j=>by simpa only [H,joinVectors,Fin.addCases_left] using wv i (Fin.castLE le j.succ))
      (fun j=>by simpa only [H,joinVectors,Fin.addCases_right] using wt i j) j
  · intro i j
    exact Fin.addCases (motive:=fun i=>dot (H i) (y j)=0)
      (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using ey i j)
      (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using ty i j) i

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
