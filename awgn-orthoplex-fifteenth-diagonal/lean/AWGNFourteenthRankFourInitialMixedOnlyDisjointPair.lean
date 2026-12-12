import AWGNFourteenthRankFourInitialMixedPairPartial
import AWGNFourteenthRankFourMixedHistoryTriangleDispatch
import AWGNFourteenthRankFourMixedSecondHistoryPair

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_initial_mixed_pair_until_disjoint_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (d : Fin B.b)
    (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    ∃ (I : Fin 3→Fin B.q) (_Ii : Function.Injective I) (_hi : ∀ a,I a≠i)
      (H : LowOneGuardInitialActivationSevenResidual B i (I 0) d P y)
      (σ : Nat→Nat) (_ss : AwgnBisection.StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ),
      let _p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin 4→Fin (n+7)→R)
      let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin 4→R)
      ∃ p q : Fin 3,p≠q ∧ g p.succ=0 ∧ g q.succ=0 ∧
        ∃ r : R,0<r ∧ ∀ a,(P.cov (I p)).pk.val a+r*(P.cov (I q)).pk.val a=0 := by
  rcases B.rank_four_initial_mixed_pair_until_history_triangle i d hq ha count P y yl K0 sp iz u up ab with
    direct|win|⟨I,Ii,hi,H,σ,ss,X,a,J,c,lo,high,ht,Ji,Jz,cp,bal,bi,ext,fy⟩
  · exact Or.inl direct
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · rcases (show a=1 ∨ a=2 from by omega) with eq|eq <;> subst a
    · let p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin 4→Fin (n+7)→R)
      let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin 4→R)
      obtain ⟨r,rp,anti⟩ := positive_two_support_opposed_ratio (fun a=>p (J a)) c cp bal
      have ne : J 0≠J 1 := fun h=>(by decide : (0:Fin 2)≠1) (Ji h)
      have nz (a : Fin 4) : a≠0→∃ b : Fin 3,a=b.succ :=
        Fin.cases (motive:=fun a=>a≠0→∃ b : Fin 3,a=b.succ)
          (fun h=>False.elim (h rfl)) (fun a _=>⟨a,rfl⟩) a
      have solve (k : Fin 3) (xz : X.weight=0) (kz : (P.cov (I k)).pk.weight=0)
          (t : R) (tp : 0<t) (rel : ∀ a,X.val a+t*(P.cov (I k)).pk.val a=0)
          (other : ∀ a,a≠k→dot (P.cov (I k)).pk.val (P.cov (I a)).pk.val=0)
          (finite : ∀ a,dot (P.cov (I k)).pk.val (y a)=0) :
          Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
          Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
        have fnd : ∀ k : Fin 3,∃ l m,l≠k∧m≠k∧l≠m := by decide
        obtain ⟨l,m,lk,mk,lm⟩ := fnd k
        have rk := (B.four_tail_rank_exact hq count i (I k) (I l) (I m) (Ne.symm (hi _))
          (Ne.symm (hi _)) (Ne.symm (hi _)) (fun h=>lk (Ii h.symm)) (fun h=>mk (Ii h.symm)) (fun h=>lm (Ii h))).trans ha
        exact B.rank_four_mixed_second_history_pair i (I 0) (I k) (I l) (I m) (hi _) (hi _) (hi _)
          (fun h=>lk (Ii h)) (fun h=>mk (Ii h)) (fun h=>lm (Ii h))
          P y yl K0 sp (by omega) d iz u up ab H σ ss X xz kz t tp rel (other l lk) (other m mk) finite
      have support a (h0 : J 0≠a) (h1 : J 1≠a) k : J k≠a := by
        rcases (by decide : ∀ k : Fin 2,k=0∨k=1) k with rfl|rfl
        · exact h0
        · exact h1
      have sg0 (m : Fin 3) : (0:Fin 4)≠m.succ := by intro h;have eq:=congrArg Fin.val h;simp at eq
      by_cases h0 : J 0=0
      · obtain ⟨k,ke⟩ := nz (J 1) (fun h=>ne (h0.trans h.symm))
        have xz : X.weight=0 := by simpa only [h0,g,Fin.cases_zero] using Jz 0
        have kz : (P.cov (I k)).pk.weight=0 := by simpa only [ke,g,Fin.cases_succ] using Jz 1
        have rel : ∀ a,X.val a+r*(P.cov (I k)).pk.val a=0 := by simpa only [h0,ke,p,Fin.cases_zero,Fin.cases_succ] using anti
        have fin b : dot (P.cov (I k)).pk.val (y b)=0 := by simpa only [ke,p,Fin.cases_succ] using fy b 1
        have oth m (nm : m≠k) : dot (P.cov (I k)).pk.val (P.cov (I m)).pk.val=0 := by
          have no := support m.succ (h0 ▸ sg0 m) (fun e=>nm (Fin.ext
            (Nat.succ.inj (congrArg (fun q : Fin 4=>q.val) (e.symm.trans ke)))))
          simpa only [ke,p,Fin.cases_succ] using ext m.succ no 1
        rcases solve k xz kz r rp rel oth fin with win|win
        · exact Or.inr (Or.inl win)
        · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
      · by_cases h1 : J 1=0
        · obtain ⟨k,ke⟩ := nz (J 0) h0
          have xz : X.weight=0 := by simpa only [h1,g,Fin.cases_zero] using Jz 1
          have kz : (P.cov (I k)).pk.weight=0 := by simpa only [ke,g,Fin.cases_succ] using Jz 0
          have opp' : ∀ a,(P.cov (I k)).pk.val a+r*X.val a=0 := by
            simpa only [h1,ke,p,Fin.cases_zero,Fin.cases_succ] using anti
          let t := (1:R)/r
          have tp : 0<t := inverse_positive_of_positive _ rp
          have rn : r≠0 := by grind only
          have tr : t*r=1 := AwgnFieldToolkit.div_mul_cancel rn
          have rel a : X.val a+t*(P.cov (I k)).pk.val a=0 := by
            have e := congrArg (fun x:R=>t*x) (opp' a)
            grind only
          have fin b : dot (P.cov (I k)).pk.val (y b)=0 := by simpa only [ke,p,Fin.cases_succ] using fy b 0
          have oth m (nm : m≠k) : dot (P.cov (I k)).pk.val (P.cov (I m)).pk.val=0 := by
            have no := support m.succ (fun e=>nm (Fin.ext
              (Nat.succ.inj (congrArg (fun q : Fin 4=>q.val) (e.symm.trans ke))))) (h1 ▸ sg0 m)
            simpa only [ke,p,Fin.cases_succ] using ext m.succ no 0
          rcases solve k xz kz t tp rel oth fin with win|win
          · exact Or.inr (Or.inl win)
          · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
        · obtain ⟨k,ke⟩ := nz (J 0) h0
          obtain ⟨l,le⟩ := nz (J 1) h1
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨I,Ii,hi,H,σ,ss,X,k,l,
            (fun e=>ne (ke.trans ((congrArg Fin.succ e).trans le.symm))),ke ▸ Jz 0,le ▸ Jz 1,
            r,rp,(by simpa only [ke,le,p,Fin.cases_succ] using anti)⟩)))
    · obtain ⟨t,tt⟩ := ht rfl
      exact Or.inr (Or.inr (Or.inl (B.rank_four_mixed_history_triangle_dispatch i (I 0) d hq ha count
        I Ii hi P K0 sp y yl H σ ss X iz u up ab J Ji t tt c cp Jz bal bi ext fy)))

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
