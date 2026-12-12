import AWGNFourteenthRankFiveMixedSecondHistoryPair
import AWGNFourteenthRankFiveMixedThenPureRetained
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnBisection (StrictSteps)

private theorem mixed_swap_positive_opposition {d : Nat} (x y : Fin d→R) (u : R) (up : 0<u)
    (opp : ∀ a,x a+u*y a=0) : ∃ v : R,0<v ∧ ∀ a,y a+v*x a=0 := by
  let v := (1:R)/u
  have vp : 0<v := inverse_positive_of_positive _ up
  have nz : u≠0 := by grind only
  have mul : v*u=1 := AwgnFieldToolkit.div_mul_cancel nz
  exact ⟨v,vp,fun a=>by have eq:=congrArg (fun x:R=>v*x) (opp a);grind only⟩

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.second_pair_after_mixed_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (hq : B.q=4) (ha : B.a=5) (count : base.length=h+f)
    (J : Fin 3→Fin B.q) (Ji : Function.Injective J) (hi : ∀ a,J a≠i)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (d0 : Fin B.b) (iz : (P.cov i).pk.weight=0) (ρ : R) (ρp : 0<ρ)
    (first : ∀ a,(P.cov i).pk.val a+ρ*v (B.D d0) a=0)
    (H : LowOneGuardInitialActivationSevenResidual B i (J 0) d0 P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (l r : Fin 4) (lr : l≠r) :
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
    have rk := (B.four_tail_rank_exact hq count i (J k) (J a) (J b)
      (Ne.symm (hi k)) (Ne.symm (hi a)) (Ne.symm (hi b))
      (fun h=>ak (Ji h.symm)) (fun h=>bk (Ji h.symm)) (fun h=>ab (Ji h))).trans ha
    exact B.rank_five_mixed_second_history_pair i (J 0) (J k) (J a) (J b)
      (hi k) (hi a) (hi b) (fun h=>ak (Ji h)) (fun h=>bk (Ji h)) (fun h=>ab (Ji h))
      P y yl K0 sp (by omega) d0 iz ρ ρp first H σ ss X xz kz u up rel (other a ak) (other b bk) finite
  by_cases history : l=0 ∨ r=0
  · rcases history with h|h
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
        obtain ⟨u,up,rel'⟩ := mixed_swap_positive_opposition (P.cov (J k)).pk.val X.val t tp rel
        exact solve k rz kz u up rel'
          (fun a ne=>(ex a.succ (fun h=>ne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
            (by intro h;have e:=congrArg Fin.val h;simp at e)).1) (fun a=>(fr a).1)

  · have nz (a : Fin 4) : a≠0→∃ b : Fin 3,a=b.succ :=
      Fin.cases (motive:=fun a=>a≠0→∃ b : Fin 3,a=b.succ)
        (fun no=>False.elim (no rfl)) (fun b _=>⟨b,rfl⟩) a
    obtain ⟨k,ke⟩ := nz l (fun h=>history (Or.inl h))
    obtain ⟨p,pe⟩ := nz r (fun h=>history (Or.inr h))
    subst l
    subst r
    have kp : k≠p := fun e=>lr (congrArg Fin.succ e)
    have av : ∀ k p : Fin 3,k≠p→∃ z,z≠k ∧ z≠p := by decide
    obtain ⟨z,zk,zp⟩ := av k p kp
    have rk := (B.four_tail_rank_exact hq count i (J k) (J p) (J z)
      (Ne.symm (hi k)) (Ne.symm (hi p)) (Ne.symm (hi z))
      (fun h=>kp (Ji h)) (fun h=>zk (Ji h.symm)) (fun h=>zp (Ji h.symm))).trans ha
    exact B.rank_five_mixed_then_pure_retained i (J 0) (J k) (J p) (J z)
      (Ne.symm (hi k)) (Ne.symm (hi p)) (fun h=>kp (Ji h)) d0 (hi z) (fun h=>zk (Ji h)) (fun h=>zp (Ji h))
      P y yl H K0 sp (by omega) σ ss X iz ρ ρp first lz rz t tp opp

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
