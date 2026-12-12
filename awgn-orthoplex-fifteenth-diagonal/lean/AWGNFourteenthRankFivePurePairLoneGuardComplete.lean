import AWGNFourteenthRankFivePureThenHeadGuard
import AWGNFourteenthRankFivePureThenCoverGuard
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

private theorem pure_guard_two_remaining {q : Nat} (hq : q=4) (i j : Fin q) :
    ∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l := by
  subst q
  exact (by decide : ∀ i j : Fin 4,∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l) i j

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_pair_lone_guard_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j) (d : Fin B.b) (hq : B.q=4) (ha : B.a=5) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨k,l,ki,kj,li,lj,kl⟩ := pure_guard_two_remaining hq i j
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  have Ii := twoRetainedOwners_injective kl
  have hi a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) ki (fun _=>li) a
  have hj a : I a≠j := Fin.cases (motive:=fun a=>I a≠j) kj (fun _=>lj) a
  have ti := B.two_retained_tail_pick_independent k l kl
  have rank := (B.four_tail_rank_exact hq count i j k l ij (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) kl).trans ha
  rcases B.rank_five_pure_pair_guard_line i j ij d I Ii hi hj pick ti P y yl K0 sp (by omega)
    iz jz u up ab qg with win|⟨H,σ,ss,X,a,az,t,tp,eq,ext,fy⟩
  · exact Or.inl win
  · apply Or.inr
    have solve (p z : Fin 2) (pz : p≠z) (kz : (P.cov (I p)).pk.weight=0)
        (rel : ∀ a,(P.cov (I p)).pk.val a+t*v (B.D d) a=0) :
        Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
      have undo {m n d a b e : Nat}
          {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
          {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
          {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
          (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (e' : a=b)
          {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
          {σ : Nat→Nat} (X : HistoricalCompactOn (L.castSites e') W0 ω v σ) : HistoricalCompactOn L W0 ω v σ := by
        cases e'
        exact X
      have rk := (B.four_tail_rank_exact hq count i j (I p) (I z) ij (Ne.symm (hi p))
        (Ne.symm (hi z)) (Ne.symm (hj p)) (Ne.symm (hj z)) (fun e=>pz (Ii e))).trans ha
      exact B.rank_five_pure_then_cover_guard i j (I p) (I z)
        (Ne.symm (hi p)) (Ne.symm (hj p)) (hi p) (hj p) (hi z) (hj z) (fun e=>pz (Ii e.symm))
        P y yl H K0 sp (by omega) σ ss (undo (H.stageAfter sp 0) (by omega) X)
        iz jz u up ab d kz t tp rel qg
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with h|h|h
    · subst a
      exact B.rank_five_pure_then_head_guard i j k l ki kj li lj kl d P K0 sp y yl (by omega)
        H σ ss X az t tp eq qg (ext 1 (by decide)).1 (ext 2 (by decide)).1 (fun n=>(fy n).1)
    · subst a
      exact solve 0 1 (by decide) az eq
    · subst a
      exact solve 1 0 (by decide) az eq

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
