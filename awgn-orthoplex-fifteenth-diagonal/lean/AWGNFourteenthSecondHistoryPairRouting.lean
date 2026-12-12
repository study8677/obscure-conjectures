import AWGNFourteenthRankFiveSecondHistoryPair

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnBisection (StrictSteps)

private theorem swap_positive_opposition {d : Nat} (x y : Fin d→R) (u : R) (up : 0<u)
    (opp : ∀ a,x a+u*y a=0) : ∃ v : R,0<v ∧ ∀ a,y a+v*x a=0 := by
  let v := (1:R)/u
  have vp : 0<v := inverse_positive_of_positive _ up
  have nz : u≠0 := by grind only
  have mul : v*u=1 := AwgnFieldToolkit.div_mul_cancel nz
  exact ⟨v,vp,fun a=>by have eq:=congrArg (fun x:R=>v*x) (opp a);grind only⟩

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.second_history_pair_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (one : ∀ a,B.k a=1)
    (J : Fin 3→Fin B.q) (Ji : Function.Injective J) (hi : ∀ a,J a≠i) (hj : ∀ a,J a≠j)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (l r : Fin 4) (lr : l≠r) (history : l=0 ∨ r=0) :
    let d := (Fin.cases X.val (fun k=>(P.cov (J k)).pk.val) : Fin 4→Fin (n+7)→R)
    let e := (Fin.cases X.weight (fun k=>(P.cov (J k)).pk.weight) : Fin 4→R)
    e l=0 → e r=0 → ∀ t : R,0<t → (∀ a,d l a+t*d r a=0) →
      (∀ a,a≠l→a≠r→dot (d l) (d a)=0 ∧ dot (d r) (d a)=0) →
      (∀ a,dot (d l) (y a)=0 ∧ dot (d r) (y a)=0) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  intro d e lz rz t tp opp ext fy
  have solve (k : Fin 3) (xz : X.weight=0) (kz : (P.cov (J k)).pk.weight=0)
      (u : R) (up : 0<u) (rel : ∀ a,X.val a+u*(P.cov (J k)).pk.val a=0)
      (other : ∀ a,a≠k→dot (P.cov (J k)).pk.val (P.cov (J a)).pk.val=0)
      (finite : ∀ a,dot (P.cov (J k)).pk.val (y a)=0) :
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
    have avail : ∀ k : Fin 3,∃ a b,a≠k ∧ b≠k ∧ a≠b := by decide
    obtain ⟨a,b,ak,bk,ab⟩ := avail k
    exact B.rank_five_second_history_pair i j (J k) (J a) (J b)
      (hi k) (hj k) (hi a) (hj a) (hi b) (hj b)
      (fun h=>ak (Ji h)) (fun h=>bk (Ji h)) (fun h=>ab (Ji h))
      P y yl K0 sp (by simp only [one]) H σ ss X xz kz u up rel (other a ak) (other b bk) finite
  rcases history with h|h
  · subst l
    refine Fin.cases (motive:=fun r=>0≠r→e r=0→(∀ a,d 0 a+t*d r a=0)→
      (∀ a,a≠0→a≠r→dot (d 0) (d a)=0 ∧ dot (d r) (d a)=0)→
      (∀ a,dot (d 0) (y a)=0 ∧ dot (d r) (y a)=0)→_) ?_ ?_ r lr rz opp ext fy
    · intro no;exact False.elim (no rfl)
    · intro k _ kz rel ex fr
      exact solve k lz kz t tp rel
        (fun a ne=>(ex a.succ (by intro h;have e:=congrArg Fin.val h;simp at e)
          (fun h=>ne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))).2) (fun a=>(fr a).2)
  · subst r
    refine Fin.cases (motive:=fun l=>l≠0→e l=0→(∀ a,d l a+t*d 0 a=0)→
      (∀ a,a≠l→a≠0→dot (d l) (d a)=0 ∧ dot (d 0) (d a)=0)→
      (∀ a,dot (d l) (y a)=0 ∧ dot (d 0) (y a)=0)→_) ?_ ?_ l lr lz opp ext fy
    · intro no;exact False.elim (no rfl)
    · intro k _ kz rel ex fr
      obtain ⟨u,up,rel'⟩ := swap_positive_opposition (P.cov (J k)).pk.val X.val t tp rel
      exact solve k rz kz u up rel'
        (fun a ne=>(ex a.succ (fun h=>ne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
          (by intro h;have e:=congrArg Fin.val h;simp at e)).1) (fun a=>(fr a).1)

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
