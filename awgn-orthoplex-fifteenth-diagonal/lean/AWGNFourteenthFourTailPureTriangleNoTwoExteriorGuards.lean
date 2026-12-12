import AWGNFourteenthFourTailNormalFrame
import AWGNAnyOrthogonalThreeFamilyFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_tail_pure_triangle_no_two_exterior_guards {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=4) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin 2→Fin B.q) (Ii : CoordinateIndependent (fun a=>(P.cov (I a)).pk.val))
    (dO : ∀ a d,dot (P.cov (I a)).pk.val (v (B.D d))=0) :
    False := by
  obtain ⟨N,Ni,Nc,Ng,_⟩ := B.four_tail_normal_frame ha P y yl
  let T := fun a : Fin 2=>(P.cov (I a)).pk.val
  let J := AwgnFieldProjection.joinVectors N T
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ Ni Ii (fun a b=>Nc a (I b))
  have jO a d : dot (J a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (B.D d))=0)
    (fun a=>by simpa only [J,AwgnFieldProjection.joinVectors,Fin.addCases_left] using Ng a d)
    (fun a=>by simpa only [J,T,AwgnFieldProjection.joinVectors,Fin.addCases_right] using dO a d) a
  have dim := AwgnFieldProjection.ambient_dimension_bound _ (AwgnFieldProjection.independent_orthogonal_join
    J (fun d=>v (B.D d)) Ji B.dd jO)
  omega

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
