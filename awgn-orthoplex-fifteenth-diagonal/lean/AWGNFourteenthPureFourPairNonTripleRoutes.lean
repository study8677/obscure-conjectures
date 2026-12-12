import AWGNFourteenthPureRankFourMinimalCircuit
import AWGNFourteenthRankFourTripleWithRetainedTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

def FourteenthLowFamilyLabelsSevenResidual.PureFourPairNonTripleRoutes
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) : Prop :=
    ∃ (a : Nat) (I : Fin (a+1)→Fin B.q) (c : Fin (a+1)→R),
      (a=1 ∨ a=3) ∧ Function.Injective I ∧
      (∀ i,(P.cov (I i)).pk.weight=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>(P.cov (I (omitFamilyIndex j i))).pk.val)) ∧
      (∀ i j,dot (P.cov (I i)).pk.val (y j)=0)

private theorem fin3_cases (u : Fin 3) : u=0 ∨ u=1 ∨ u=2 := by
  by_cases p : u.val=0
  · exact Or.inl (Fin.ext p)
  · by_cases q : u.val=1
    · exact Or.inr (Or.inl (Fin.ext q))
    · exact Or.inr (Or.inr (Fin.ext (by have h:=u.isLt;change u.val=2;omega)))

set_option maxHeartbeats 8000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_four_pair_nontriple_routes
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (ha : B.a=4) (hq : B.q=4) (hb : B.b=0) (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
      B.PureFourPairNonTripleRoutes P y := by
  obtain ⟨a,I,c,ar,Ii,Iz,cp,cz,bas,orth⟩ := B.pure_rank_four_minimal_circuit_seven ha hb P dep y yl
  by_cases a2 : a=2
  · subst a
    let i := I 0
    let j := I 1
    let k := I 2
    have ij : i≠j := fun e=>(by decide : (0:Fin 3)≠1) (Ii e)
    have ik : i≠k := fun e=>(by decide : (0:Fin 3)≠2) (Ii e)
    have jk : j≠k := fun e=>(by decide : (1:Fin 3)≠2) (Ii e)
    let l₀ := 6-i.val-j.val-k.val
    have iv:=i.isLt;have jv:=j.isLt;have kv:=k.isLt
    have vi : i.val≠j.val := fun e=>ij (Fin.ext e)
    have vk : i.val≠k.val := fun e=>ik (Fin.ext e)
    have vj : j.val≠k.val := fun e=>jk (Fin.ext e)
    let l : Fin B.q := ⟨l₀,by dsimp [l₀];omega⟩
    have li (x : Fin 3) : l≠I x := by
      intro e
      have t := congrArg (fun a : Fin B.q=>a.val) e
      rcases fin3_cases x with rfl|rfl|rfl
      · change l₀=i.val at t;dsimp [l₀] at t;omega
      · change l₀=j.val at t;dsimp [l₀] at t;omega
      · change l₀=k.val at t;dsimp [l₀] at t;omega
    rcases B.rank_four_triple_with_retained_terminal_seven P I Ii Iz c cp cz l li (by simp only [pp]) K0 sp y yl with two|one
    · exact Or.inl two
    · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr ⟨a,I,c,by omega,Ii,Iz,cp,cz,bas,orth⟩)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
