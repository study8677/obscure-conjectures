import AWGNFourteenthThreeTailGuardCompact
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_three_covers_three_guards_initial_supports {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤4 ∧ Function.Injective I ∧ (∀ j,g (I j)=0) ∧ (∀ j,0<c j) ∧
      coordinates (fun j=>V (I j)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=4→∀ d : Fin B.b,∃ j,I j=Fin.natAdd B.q (Fin.castAdd f d)) := by
  intro V g
  rcases B.three_tail_guard_initial_compact ha P sp y yl with win|⟨z,I,c,lo,hi,Ii,Iz,cp,cz,bi,ort,full⟩
  · have ed : HasTargetDotEdges (B.q+(B.b+f)-4) (fun t=>Fin.addCases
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
      simpa only [show B.q+(B.b+f)-4=2+f by omega] using ed
    exact append_guard_family_sized_witness B.k (fun D=>D∈base) Z B.F B.A B.D B.am B.dm B.da B.di B.dis
      (fun i a k=>Ne.symm (B.fa k i a)) B.df id (fun t=>Nat.lt_succ_self t) (fun t i=>(P.cov i).pk.α t)
      (fun t i u=>AwgnFieldToolkit.le_of_lt ((P.cov i).pk.ap t u)) (fun t i=>(P.cov i).pk.am t) ed'
  · apply Or.inr
    refine ⟨z,I,c,lo,hi,Ii,Iz,cp,cz,bi,ort,?_⟩
    intro e d
    classical
    by_cases hit : ∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d)
    · exact hit
    · have pos := (full e _ (fun a eq=>hit ⟨a,eq⟩)).1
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
