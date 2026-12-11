import AWGNFourteenthRankFourThreeCoversTwoGuardsTriangleRoute
import AWGNFourteenthFourTailGuardCompact
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_three_covers_two_guards_after_triangles {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    (∃ i j : Fin (B.q+(B.b+f)),i≠j ∧ g i=0 ∧ g j=0 ∧
      ∃ u : R,0<u ∧ (∀ a,V i a+u*V j a=0) ∧
      (∀ a,a≠i→a≠j→dot (V i) (V a)=0 ∧ dot (V j) (V a)=0)) ∨
    (∃ (I : Fin 4→Fin (B.q+(B.b+f))) (c : Fin 4→R),
      Function.Injective I ∧ (∀ a,g (I a)=0) ∧ (∀ a,0<c a) ∧
      coordinates (fun a=>V (I a)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (∀ d : Fin B.b,∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d))) := by
  intro V g
  rcases B.four_tail_guard_initial_compact ha P sp y yl with win|⟨z,I,c,lo,hi,Ii,Iz,cp,cz,bi,ort,full⟩
  · have ed : HasTargetDotEdges (B.q+(B.b+f)-3) (fun t=>Fin.addCases
      (fun i=>coordinates (fun u=>Z t (B.A i u)) ((P.cov i).pk.α t))
      (Fin.addCases (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)))) := by
      have F t : (fun a=>Z t (Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F a))=
          Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)) := by
        funext a
        exact Fin.addCases (motive:=fun a=>Z t (Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F a)=
          Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)) a)
          (fun _=>by simp only [Fin.addCases_left]) (fun _=>by simp only [Fin.addCases_right]) a
      simpa only [F] using win
    apply Or.inl
    have ed' : HasTargetDotEdges (2+f) (fun t=>Fin.addCases
      (fun i=>coordinates (fun u=>Z t (B.A i u)) ((P.cov i).pk.α t))
      (Fin.addCases (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)))) := by
      simpa only [show B.q+(B.b+f)-3=2+f by omega] using ed
    exact append_guard_family_sized_witness B.k (fun D=>D∈base) Z B.F B.A B.D B.am B.dm B.da B.di B.dis
      (fun i a k=>Ne.symm (B.fa k i a)) B.df id (fun t=>Nat.lt_succ_self t) (fun t i=>(P.cov i).pk.α t)
      (fun t i u=>AwgnFieldToolkit.le_of_lt ((P.cov i).pk.ap t u)) (fun t i=>(P.cov i).pk.am t) ed'
  rcases (show z=1 ∨ z=2 ∨ z=3 from by omega) with e|e|e <;> subst z
  · obtain ⟨u,up,rel⟩ := positive_two_support_opposed_ratio (fun j=>V (I j)) c cp cz
    have ne : I 0≠I 1 := fun h=>(by decide : (0:Fin 2)≠1) (Ii h)
    apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inl
    refine ⟨I 0,I 1,ne,Iz 0,Iz 1,u,up,rel,fun a h0 h1=>?_⟩
    have no j : I j≠a := by
      rcases (by decide : ∀ j : Fin 2,j=0∨j=1) j with h|h
      · rw [h]; exact Ne.symm h0
      · rw [h]; exact Ne.symm h1
    exact ⟨ort a no 0,ort a no 1⟩
  · rcases B.rank_four_three_covers_two_guards_triangle_route hq hb ha count P I Ii c cp K0 sp y yl Iz cz bi ort with win|win|win
    · exact Or.inr (Or.inl win)
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr
    refine ⟨I,c,Ii,Iz,cp,cz,bi,ort,?_⟩
    intro d
    classical
    by_cases hit : ∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d)
    · exact hit
    · have pos := (full rfl _ (fun a e=>hit ⟨a,e⟩)).1
      simp only [Fin.addCases_right,Fin.addCases_left] at pos
      grind only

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
