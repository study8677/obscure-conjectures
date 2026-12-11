import AWGNFourteenthThreeTailGuardCompact
import AWGNAppendGuardFamilySizedWitness
import AWGNFourteenthTwoMacroThreeGuardFinalLine
import AWGNFourteenthOpposedMacrosAnyGuardsSevenResidual
import AWGNFourteenthTwoGuardPredicates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_three_guard_initial_routes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=3) (hh : h=8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
    ((¬B.opposed_two_macros P) ∧ (¬B.full_guards_single_macro P) ∧
      ∃ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤4 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
        (a=4→∀ j,(∀ i,I i≠Fin.natAdd B.q (Fin.natAdd B.b j))→
          V (Fin.natAdd B.q (Fin.natAdd B.b j))=(fun _=>0))) := by
  intro V g
  classical
  have hc := B.height_count
  have ha : B.a=3 := by omega
  by_cases opp : B.opposed_two_macros P
  · obtain ⟨i,j,r,ij,iz,jz,rp,op⟩ := opp
    have out := B.opposed_macros_any_guards_terminal hq (by omega) P i j ij iz jz r rp op K0 sp y yl
    exact Or.inl (by simpa only [show f+h-7=f+1 by omega] using out)
  by_cases allG : B.full_guards_single_macro P
  · obtain ⟨i,j,c,ij,iz,cp,re⟩ := allG
    have tails := B.two_tail_count hq i j ij
    have sz : B.k i+B.b+B.k j=6 := by omega
    rcases B.two_macro_four_tail_all_guards_line P i j ij sz iz c cp re K0 sp y yl with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inl one
  rcases B.three_tail_guard_initial_compact ha P sp y yl with win|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,full⟩
  · have eq : B.q+(B.b+f)-4=f+1 := by omega
    have ed : HasTargetDotEdges (f+1) (fun t=>Fin.addCases
      (fun i=>coordinates (fun u=>Z t (B.A i u)) ((P.cov i).pk.α t))
      (Fin.addCases (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)))) := by
      have F t : (fun a=>Z t (Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F a))=
          Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)) := by
        funext a
        exact Fin.addCases (motive:=fun a=>Z t (Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F a)=
          Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun u=>Z t (B.D u)) (fun u=>Z t (B.F u)) a)
          (fun _=>by simp only [Fin.addCases_left]) (fun _=>by simp only [Fin.addCases_right]) a
      simpa only [eq,F] using win
    exact Or.inr (Or.inr (Or.inl (append_guard_family_sized_witness B.k (fun D=>D∈base) Z B.F B.A B.D B.am B.dm B.da B.di B.dis
      (fun i a k=>Ne.symm (B.fa k i a)) B.df id (fun t=>Nat.lt_succ_self t) (fun t i=>(P.cov i).pk.α t)
      (fun t i u=>le_of_lt ((P.cov i).pk.ap t u)) (fun t i=>(P.cov i).pk.am t) ed)))
  · exact Or.inr (Or.inr (Or.inr ⟨opp,allG,a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,fun h j out=>(full h _ out).2.1⟩))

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
