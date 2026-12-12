import AWGNCompactNormalDimensionNoGuards
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNEighthRegularSpanningSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 12000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_tail_normal_frame {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ G : Fin (n+3)→Fin (n+7)→R, CoordinateIndependent G ∧
      (∀ a i,dot (G a) (P.cov i).pk.val=0) ∧
      (∀ a d,dot (G a) (v (B.D d))=0) ∧
      ∀ a i,dot (G a) (y i)=0 := by
  let good := fun D=>D∈base
  let T := fun i : Fin B.a=>v (B.A (B.pick i).1 (B.pick i).2)
  let frame := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    B.pick id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
  have tw a i : dot (P.W0 a) (T i)=0 := frame.2.1 _ (B.am (B.pick i).1 (B.pick i).2) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _)
    (P.iv _ (B.am (B.pick i).1 (B.pick i).2)) a
  let J := joinVectors P.W0 T
  let he : n+3=n+B.a := congrArg (fun k=>n+k) ha.symm
  let G := fun a : Fin (n+3)=>J (Fin.cast he a)
  have Gi : CoordinateIndependent G := independent_rows_cast he _
    (AwgnFieldProjection.independent_orthogonal_join _ _ frame.1 B.ei tw)
  have nz x (xw : ∀ a,dot (P.W0 a) x=0) (xt : ∀ a,dot (T a) x=0) a : dot (G a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using xw a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using xt a) (Fin.cast he a)
  refine ⟨G,Gi,?_,?_,?_⟩
  · intro a i
    exact nz _ (P.cov i).pk.Wval
      (fun u=>by simpa only [T,Fin.addCases_left] using geom.2.1 u (Fin.castAdd f i)) a
  · intro a d
    exact nz _ (fun b=>frame.2.1 _ (B.dm d) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) b) (fun b=>B.ed _ _ d) a
  · intro a i
    exact nz _ (fun b=>frame.2.2 _ (B.fm i) _ (yl i) b)
      (fun b=>by simpa only [T,Fin.addCases_right] using geom.2.1 b (Fin.natAdd B.q i)) a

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
