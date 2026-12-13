import AWGNEighteenthThreeHistorySelectedTerminal
import AWGNEighteenthThirdSupportCounts

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+9)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=9) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+9)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=9) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+9)→R}

set_option maxHeartbeats 22000000 in
theorem ThreeHistoryGuardState_d18.pair_active_terminal_d18
    {g budget : Nat} {K0 : 0≤K} {sp : ∀ t,0<s t}
    {yl : ∀ i t,RealConverges (fun k=>Z k (B.F i) t) (y i t)}
    (S : ThreeHistoryGuardState_d18 (P.guardContext_d18 y K0 sp yl) g budget)
    (marker : Fin B.q) (mz : (P.cov marker).pk.weight=0)
    {σ : Nat→Nat} (ss : StrictSteps σ)
    (X : ∀ i,HistoricalCompactOn ((S.L i).withExactScheduleSix (S.L 0).σ (S.time i)) P.W0 ω v σ)
    (w : InitialCircuitWeightPartition_d18 (fun i=>(X i).val) (fun k=>v (S.D k)) y (fun i=>(X i).weight))
    (i j k : Fin 3) (ij : i≠j) (ip : 0<w.a i) (jp : 0<w.a j) (kz : w.a k=0) :
    TwoHistoryGuardOutcome_d18 (P.guardContext_d18 y K0 sp yl) (budget-1) := by
  obtain ⟨a,b,c,e,M,N,Take,Keep,cq,cg,Mi,Ni,Ti,Ki,MN,TK,Mp,Nz,Tp,Kz,bal⟩ := w.positive_selection
  obtain ⟨one,off,zero⟩ := w.selected_pair_card i j k ij ip jp kz M N Mi Ni MN cq Mp Nz
  subst a
  obtain ⟨T⟩ := S.fuse_selected_d18 marker mz ss X w M Take Keep Mi Ti TK Mp Tp Kz zero bal
  have sz : flatFamilySize (1+1) (fun i=>S.e (M i))+S.e k=flatFamilySize 3 S.e := by
    calc
      _ = S.e 0+S.e 1+S.e 2 := flat_family_size_three_proper_pair_d18 S.e M Mi off
      _ = _ := by change S.e 0+S.e 1+S.e 2=S.e 0+(S.e 1+(S.e 2+0)); omega
  have sum : T.N+S.e k+e=flatFamilySize 3 S.e+g+1 := by
    rw [T.countN];omega
  let D t := v (S.D (Keep t))
  let E := joinVectors T.E (S.E k)
  let All := joinVectors E D
  let geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    s K P.H P.Q P.S P.G P.frame
  have EI := AwgnFieldProjection.independent_orthogonal_join T.E (S.E k) T.EI (S.EI k)
    (fun i j=>(dot_comm _ _).trans (T.inactiveProbes k off j i))
  have DI : CoordinateIndependent D := independent_injective_owner_subframe _ S.DI Keep (fun _ _ h=>Ki h)
  have AI : CoordinateIndependent All := AwgnFieldProjection.independent_orthogonal_join E D EI DI
    (fun i j=>Fin.addCases (motive:=fun i=>dot (E i) (D j)=0)
      (fun k=>by simpa only [E,joinVectors,Fin.addCases_left] using T.ED k j)
      (fun l=>by simpa only [E,joinVectors,Fin.addCases_right] using S.ED k l (Keep j)) i)
  have DW i j : dot (P.W0 i) (D j)=0 := geo.2.1 _ (S.dg (Keep j)) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (S.dg (Keep j))) i
  have AW i j : dot (P.W0 i) (All j)=0 :=
    Fin.addCases (motive:=fun j=>dot (P.W0 i) (All j)=0)
      (fun j=>Fin.addCases (motive:=fun j=>dot (P.W0 i) (All (Fin.castAdd e j))=0)
        (fun j=>by simpa only [All,E,joinVectors,Fin.addCases_left] using T.EW i j)
        (fun j=>by simpa only [All,E,joinVectors,Fin.addCases_left,Fin.addCases_right] using S.EW i k j) j)
      (fun j=>by simpa only [All,joinVectors,Fin.addCases_right] using DW i j) j
  have cap : n+((T.N+S.e k)+e)≤n+9 := AwgnFieldProjection.ambient_dimension_bound _
    (AwgnFieldProjection.independent_orthogonal_join P.W0 All geo.1 AI AW)
  have d:=S.dim
  have bp : 0<budget := by omega
  exact T.terminal_two ss k off (room:=budget-1) (by omega) Ki

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError m!"unexpected axiom {a}"
      n := n+1
  logInfo m!"audited {n} local declarations"
