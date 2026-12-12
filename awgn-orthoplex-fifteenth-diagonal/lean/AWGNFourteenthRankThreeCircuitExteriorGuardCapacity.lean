import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankThreeThreeCoversThreeGuardsInitialSupports
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_circuit_exterior_guard_capacity {m n f h a b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (B.q+(B.b+f))) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    (CoordinateIndependent (fun i=>V (I (omitFamilyIndex 0 i)))) →
    (∀ j,(∀ a,I a≠j)→∀ a,dot (V (I a)) (V j)=0) →
    ∀ (G : Fin b→Fin B.b),Function.Injective G →
      (∀ c u,I u≠Fin.natAdd B.q (Fin.castAdd f (G c))) → a+b≤4 := by
  intro V vi ort G Gi out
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
  have gO u c : dot (T u) (v (B.D (G c)))=0 := by
    simpa only [T,V,Fin.addCases_right,Fin.addCases_left] using ort _ (out c) (omitFamilyIndex 0 u)
  have Jo u a : dot (J u) (v (B.D (G a)))=0 :=
    Fin.addCases (motive:=fun u=>dot (J u) (v (B.D (G a)))=0)
      (fun u=>by simpa only [J,joinVectors,Fin.addCases_left] using Ng u (G a))
      (fun u=>by simpa only [J,joinVectors,Fin.addCases_right] using gO u a) u
  have gi := independent_injective_owner_subframe (fun a=>v (B.D a)) B.dd G Gi
  have dim := AwgnFieldProjection.ambient_dimension_bound _
    (AwgnFieldProjection.independent_orthogonal_join J (fun a=>v (B.D (G a))) Ji gi Jo)
  omega
theorem FourteenthLowFamilyLabelsSevenResidual.circuit_not_all_raw_guards {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) (cp : ∀ t,0<c t) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    coordinates (fun i=>V (I i)) c=(fun _=>0) →
    ¬∀ u,∃ d : Fin B.b,I u=Fin.natAdd B.q (Fin.castAdd f d) := by
  intro V eq all
  classical
  let G u := Classical.choose (all u)
  have ge u : I u=Fin.natAdd B.q (Fin.castAdd f (G u)) := Classical.choose_spec (all u)
  have gi : Function.Injective G := fun a b h=>Ii (by rw [ge a,ge b,h])
  have di := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd G gi
  have E : (fun i=>V (I i))=(fun i=>v (B.D (G i))) := by
    funext i
    simp only [ge,V,Fin.addCases_left,Fin.addCases_right]
  rw [E] at eq
  have h := di c (congrFun eq) 0
  have z := cp 0
  grind only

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
