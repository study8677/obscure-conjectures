import AWGNTwelfthRankThreeOneGuardTripleEnergy
import AWGNTwelfthLoneGuardTriangleDispatch
import AWGNOneMacroHistoryEnergySixResidual
import AWGNTwelfthRankThreeOneGuardTripleTerminal
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem another_of_three {q : Nat} (hq : q=3) (i j : Fin q) (ne : i≠j) : ∃ k : Fin q,k≠i ∧ k≠j := by
  have n : i.val≠j.val := fun e=>ne (Fin.ext e)
  let k₀ := 3-i.val-j.val
  have bounds : k₀<q := by have a:=i.isLt;have b:=j.isLt;dsimp [k₀];omega
  let k : Fin q := ⟨k₀,bounds⟩
  refine ⟨k,?_,?_⟩
  · intro e
    have e' : k₀=i.val := congrArg Fin.val e
    have a:=i.isLt
    have b:=j.isLt
    dsimp [k₀] at e'
    omega
  · intro e
    have e' : k₀=j.val := congrArg Fin.val e
    have a:=i.isLt
    have b:=j.isLt
    dsimp [k₀] at e'
    omega

set_option maxHeartbeats 1300000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_lone_original_guard_triangle_energy {m n f h : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+6)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (ht : ∀ t,0<T t) (K : R) (hk : 0≤K)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
    (hq : B.q=3) (hb : B.b=1) (count : (centroidBlocks C).length=7+f)
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (op : B.hasOneOriginalGuardTriple P)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+1:Nat):R))*(((f+1:Nat):R))-((f+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) := by
  have sp t : 0<(1:R)/T t := inverse_positive_of_positive _ (ht t)
  obtain ⟨i,j,d,ij,iz,jz,tr,ind⟩ := op
  obtain ⟨k,ki,kj⟩ := another_of_three hq i j ij
  have cnt : (centroidBlocks C).length=6+B.b+f := by rw [count,hb]
  have rk := B.rank_three_count_from_six_and_guards cnt i j k ij (Ne.symm ki) (Ne.symm kj)
  rcases B.rank_three_lone_guard_triangle_terminal P i j k ij (Ne.symm ki) (Ne.symm kj) rk
    d iz jz tr ind hk sp y yL with out|out
  · obtain ⟨q⟩ := out
    exact TwoMacroSubtargetWitness.tangent_energy C full reg ho X hX T B.F B.fm B.fi q φ φ0 φ1
  · exact one_macro_terminal_tangent_energySixResidual C full reg ho X hX T (B.A i) B.F
      (B.am i) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (P.cov i).pk.α
      (fun t u=>le_of_lt ((P.cov i).pk.ap t u)) (P.cov i).pk.am φ φ0 φ1 out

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
