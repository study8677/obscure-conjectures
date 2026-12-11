import AWGNFourteenthRankFivePureFiveOnlyDisjoint
import AWGNFourteenthRankFiveTwoDisjointOpposedPairsRetained

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_five_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=5) (hb : B.b=0) (hh : h=10)
    (one : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  apply B.rank_five_pure_five_only_disjoint hq hb hh one P K0 sp y yl
  intro i j ij u iz jz up first J Ji hi hj H σ ss X d e l r lr hl hr lz rz t tp rel _ext _dest
  have nz (a : Fin 4) : a≠0→∃ b : Fin 3,a=b.succ :=
    Fin.cases (motive:=fun a=>a≠0→∃ b : Fin 3,a=b.succ)
      (fun no=>False.elim (no rfl)) (fun b _=>⟨b,rfl⟩) a
  obtain ⟨k,kl⟩ := nz l hl
  obtain ⟨m,mr⟩ := nz r hr
  subst l
  subst r
  have km : k≠m := fun eq=>lr (congrArg Fin.succ eq)
  have avail : ∀ k m : Fin 3, k≠m→∃ z,z≠k ∧ z≠m := by decide
  obtain ⟨z,zk,zm⟩ := avail k m km
  let L := H.stageAfter sp 0
  have castUndo {m n d a b e : Nat}
      {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
      {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
      {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
      (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (eq : a=b)
      {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
      {σ : Nat→Nat} (X : HistoricalCompactOn (L.castSites eq) W0 ω v σ) : HistoricalCompactOn L W0 ω v σ := by
    cases eq
    exact X
  have X' : HistoricalCompactOn L P.W0 ω v σ := castUndo L (by omega) X
  exact B.rank_five_two_disjoint_opposed_pairs_retained i j (J k) (J m) (J z) ij
    (Ne.symm (hi k)) (Ne.symm (hi m)) (Ne.symm (hj k)) (Ne.symm (hj m)) (fun h=>km (Ji h))
    (hi z) (hj z) (fun h=>zk (Ji h)) (fun h=>zm (Ji h))
    P y yl H K0 sp (by simp only [one]) σ ss X' iz jz u up first lz rz t tp rel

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
