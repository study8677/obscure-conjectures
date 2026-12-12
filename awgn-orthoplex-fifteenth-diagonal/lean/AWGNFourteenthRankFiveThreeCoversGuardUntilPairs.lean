import AWGNFourteenthRankFiveThreeCoversGuardTriangleRoute
import AWGNFourteenthFiveTailInitialRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_three_covers_guard_until_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=1) (ha : B.a=5) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃ i j : Fin (B.q+(B.b+f)),i≠j ∧ g i=0 ∧ g j=0 ∧
      ∃ u : R,0<u ∧ (∀ a,V i a+u*V j a=0) ∧
      (∀ a,a≠i→a≠j→dot (V i) (V a)=0 ∧ dot (V j) (V a)=0) := by
  intro V g
  rcases B.five_tail_initial_routes ha P sp y yl with win|⟨z,I,c,lo,hi,Ii,Iz,cp,cz,bi,ort,_⟩
  · exact Or.inl (by simpa only [show B.q+(B.b+f)-2=2+f by omega] using win)
  rcases (show z=1 ∨ z=2 from by omega) with e|e <;> subst z
  · obtain ⟨u,up,rel⟩ := positive_two_support_opposed_ratio (fun j=>V (I j)) c cp cz
    have ne : I 0≠I 1 := fun h=>(by decide : (0:Fin 2)≠1) (Ii h)
    apply Or.inr
    apply Or.inr
    refine ⟨I 0,I 1,ne,Iz 0,Iz 1,u,up,rel,fun a h0 h1=>?_⟩
    have no j : I j≠a := by
      rcases (by decide : ∀ j : Fin 2,j=0∨j=1) j with h|h
      · rw [h]; exact Ne.symm h0
      · rw [h]; exact Ne.symm h1
    exact ⟨ort a no 0,ort a no 1⟩
  · exact Or.inr (Or.inl (B.rank_five_three_covers_guard_triangle_route hq hb ha count P I Ii c cp K0 sp y yl Iz cz bi ort))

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
