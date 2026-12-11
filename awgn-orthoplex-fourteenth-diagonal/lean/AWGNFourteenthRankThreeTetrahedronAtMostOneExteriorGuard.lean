import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankThreeThreeCoversThreeGuardsInitialSupports
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_tetrahedron_at_most_one_exterior_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin 4→Fin (B.q+(B.b+f))) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    (CoordinateIndependent (fun i=>V (I (omitFamilyIndex 0 i)))) →
    (∀ j,(∀ a,I a≠j)→∀ a,dot (V (I a)) (V j)=0) →
    ∀ d e : Fin B.b,
      (∀ a,I a≠Fin.natAdd B.q (Fin.castAdd f d)) →
      (∀ a,I a≠Fin.natAdd B.q (Fin.castAdd f e)) →
      d=e := by
  intro V vi ort d e od oe
  classical
  by_cases de : d=e
  · exact de
  exfalso
  obtain ⟨N,Ni,Nc,Ng,Ny⟩ := B.three_tail_normal_frame ha P y yl
  let T := fun a=>V (I (omitFamilyIndex 0 a))
  have nv u a : dot (N u) (V a)=0 :=
    Fin.addCases (motive:=fun a=>dot (N u) (V a)=0)
      (fun a=>by simpa only [V,Fin.addCases_left] using Nc u a)
      (fun a=>Fin.addCases (motive:=fun a=>dot (N u) (V (Fin.natAdd B.q a))=0)
        (fun a=>by simpa only [V,Fin.addCases_right,Fin.addCases_left] using Ng u a)
        (fun a=>by simpa only [V,Fin.addCases_right] using Ny u a) a) a
  let J := joinVectors N T
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ Ni vi (fun a b=>nv a _)
  let G : Fin 2→Fin B.b := Fin.cases d (fun _=>e)
  have Gi : Function.Injective G := twoRetainedOwners_injective de
  have gO u a : dot (T u) (v (B.D (G a)))=0 :=
    Fin.cases (motive:=fun a=>dot (T u) (v (B.D (G a)))=0)
      (by simpa only [T,G,V,Fin.cases_zero,Fin.addCases_right,Fin.addCases_left] using ort _ od (omitFamilyIndex 0 u))
      (fun a=>by simpa only [T,G,V,Fin.cases_succ,Fin.addCases_right,Fin.addCases_left] using ort _ oe (omitFamilyIndex 0 u)) a
  have Jo u a : dot (J u) (v (B.D (G a)))=0 :=
    Fin.addCases (motive:=fun u=>dot (J u) (v (B.D (G a)))=0)
      (fun u=>by simpa only [J,joinVectors,Fin.addCases_left] using Ng u (G a))
      (fun u=>by simpa only [J,joinVectors,Fin.addCases_right] using gO u a) u
  have gi := independent_injective_owner_subframe (fun a=>v (B.D a)) B.dd G Gi
  have dim := AwgnFieldProjection.ambient_dimension_bound _
    (AwgnFieldProjection.independent_orthogonal_join J (fun a=>v (B.D (G a))) Ji gi Jo)
  omega
end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
