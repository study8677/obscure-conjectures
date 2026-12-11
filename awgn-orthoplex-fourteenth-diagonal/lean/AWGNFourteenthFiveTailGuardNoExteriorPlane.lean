import AWGNFourteenthFiveTailNormalFrame
import AWGNAnyOrthogonalThreeFamilyFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.five_tail_guard_no_exterior_plane {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=5)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin 2→Fin B.q) (Ii : CoordinateIndependent (fun a=>(P.cov (I a)).pk.val))
    (d : Fin B.b) (dO : ∀ a,dot (P.cov (I a)).pk.val (v (B.D d))=0) :
    False := by
  obtain ⟨N,Ni,Nc,Ng,_⟩ := B.five_tail_normal_frame ha P y yl
  let T := fun a : Fin 2=>(P.cov (I a)).pk.val
  let J := AwgnFieldProjection.joinVectors N T
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ Ni Ii (fun a b=>Nc a (I b))
  have jO a : dot (J a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (B.D d))=0)
    (fun a=>by simpa only [J,AwgnFieldProjection.joinVectors,Fin.addCases_left] using Ng a d)
    (fun a=>by simpa only [J,T,AwgnFieldProjection.joinVectors,Fin.addCases_right] using dO a) a
  let x := v (B.D d)
  obtain ⟨c,eq⟩ := AwgnFieldProjection.basis_spans J Ji x
  have pol := congrArg (dot x) eq
  rw [AwgnFieldProjection.dot_coordinates] at pol
  have z : (fun a=>c a*dot x (J a))=(fun _=>0) := by
    funext a
    rw [dot_comm x, jO a,AwgnFieldToolkit.mul_zero]
  rw [z,AwgnFieldProjection.finSum_zero] at pol
  have xz := AwgnFieldProjection.dot_self_eq_zero x pol.symm
  have di : CoordinateIndependent (fun _ : Fin 1=>v (B.D d)) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have e := di (fun _=>1) (fun a=>by
    have nz : v (B.D d) a=0 := xz a
    change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v (B.D d) a)=0
    simp only [nz,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
  grind only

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
