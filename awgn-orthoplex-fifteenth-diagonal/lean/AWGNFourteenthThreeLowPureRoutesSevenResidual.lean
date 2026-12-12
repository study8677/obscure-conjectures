import AWGNFourteenthThreeLowOpposedFirstCompactSevenResidual
import AWGNFourteenthThreeLowPairsActiveSupportSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnBisection (StrictSteps)

theorem find_third_fin_of_size_threeSevenResidual {q : Nat} (hq : q=3) (i j : Fin q) (ij : i≠j) :
    ∃ k : Fin q,k≠i ∧ k≠j := by
  classical
  apply Classical.byContradiction
  intro none
  have z : ∀ k,k=i ∨ k=j := by
    intro k
    by_cases h : k=i
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction (fun n=>none ⟨k,h,n⟩))
  let e : Fin q→Fin 2 := fun k=>if k=i then 0 else 1
  have ei : Function.Injective e := by
    intro a b eq
    rcases z a with ea|ea <;> rcases z b with eb|eb <;> subst a <;> subst b
    · rfl
    · have bad : (0:Fin 2)=1 := by simpa only [e,ite_eq_left rfl,ite_eq_right (Ne.symm ij)] using eq
      exact False.elim ((by decide : (0:Fin 2)≠1) bad)
    · have bad : (0:Fin 2)=1 := by simpa only [e,ite_eq_left rfl,ite_eq_right (Ne.symm ij)] using eq.symm
      exact False.elim ((by decide : (0:Fin 2)≠1) bad)
    · rfl
  have cap := fin_injective_length_le e ei
  omega

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_low_pure_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (pairs : ∀ i,B.k i=1) (small : h≤6)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f-1)) ∨
      (∃ i j k, i≠j ∧ k≠i ∧ k≠j ∧ ∃ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,H.secondDivergent k) ∨
      (∃ (I : Fin 3→Fin B.q) (c : Fin 3→R), Function.Injective I ∧
        (∀ i,(P.cov (I i)).pk.weight=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0)) := by
  obtain ⟨a,I,c,sz,Ii,iz,cp,cz⟩ := B.three_low_pairs_active_support hq small P dep
  rcases sz with rfl|rfl
  · let i := I 0
    let j := I 1
    have ne : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Ii e)
    obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j ne
    obtain ⟨r,rp,rr⟩ := positive_two_support_opposed_ratio (fun u=>(P.cov (I u)).pk.val) c cp cz
    obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ne P (iz 0) (iz 1) r rp rr K0 sp y yl
    rcases H.three_low_opposed_first_compact hq pairs ne k ki kj sp yl with done|unfinished
    · exact Or.inl done
    · exact Or.inr (Or.inl ⟨i,j,k,ne,ki,kj,H,unfinished⟩)
  · exact Or.inr (Or.inr ⟨I,c,Ii,iz,cp,cz⟩)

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
