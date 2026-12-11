import AWGNFourteenthRankFourMixedThreeCoversUntilDisjointSecondPairs
import AWGNFourteenthRankFourMixedThenDisjointPurePairWithCoverGuard
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_three_covers_reduce_to_two_mixed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    (i : Fin B.q) (g d : Fin B.b) (dg : d≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D g) a=0)
    (gg : dot (v (B.D g)) (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ∃ k : Fin B.q,k≠i ∧ (P.cov k).pk.weight=0 ∧ ∃ r:R,0<r ∧
      ∀ a,(P.cov k).pk.val a+r*v (B.D d) a=0 := by
  rcases B.rank_four_mixed_three_covers_until_disjoint_second_pairs hq ha count i g d dg P K0 sp y yl iz u up ab gg with
    win|win|win|⟨I,Ii,ni,H,σ,ss,X,J,c,Ji,wz,cp,cz,ext,noHead⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · let C : Fin 4→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)
    let w₀ : Fin 4→R := Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight)
    let V : Fin (4+(f+1))→Fin (n+7)→R := Fin.addCases C (Fin.cases (v (B.D d)) y)
    let w : Fin (4+(f+1))→R := Fin.addCases w₀ (Fin.cases 0 (fun _ : Fin f=>1))
    let A (a : Fin 4) := Fin.castAdd (f+1) a
    let G := Fin.natAdd 4 (0:Fin (f+1))
    have vA a : V (A a)=C a := by simp only [A,V,Fin.addCases_left]
    have wA a : w (A a)=w₀ a := by simp only [A,w,Fin.addCases_left]
    have vG : V G=v (B.D d) := by simp only [G,V,Fin.addCases_right,Fin.cases_zero]
    have split b : w b=0→(∃ a,b=A a)∨b=G :=
      Fin.addCases (motive:=fun b=>w b=0→(∃ a,b=A a)∨b=G)
        (fun a _=>Or.inl ⟨a,rfl⟩)
        (fun a=>Fin.cases (motive:=fun a=>w (Fin.natAdd 4 a)=0→(∃ b,Fin.natAdd 4 a=A b)∨Fin.natAdd 4 a=G)
          (fun _=>Or.inr rfl) (fun _ h=>by simp only [w,Fin.addCases_right,Fin.cases_succ] at h;grind only) a) b
    have type t : (∃ a : Fin 3,J t=A a.succ)∨J t=G := by
      rcases split _ (wz t) with ⟨a,ae⟩|h
      · refine Or.inl ?_
        exact Fin.cases (motive:=fun a=>J t=A a→∃ b : Fin 3,J t=A b.succ)
          (fun e=>(noHead t e).elim) (fun b h=>⟨b,h⟩) a ae
      · exact Or.inr h
    have ne : J 0≠J 1 := fun e=>(by decide : (0:Fin 2)≠1) (Ji e)
    obtain ⟨r,rp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp cz
    have weight a b (h : J a=A b.succ) : (P.cov (I b)).pk.weight=0 := by
      have e : w (J a)=0 := wz a
      rw [h,wA] at e
      exact e
    rcases type 0 with ⟨p,pe⟩|pe <;> rcases type 1 with ⟨q,qe⟩|qe
    · have pq : p≠q := fun h=>ne (pe.trans ((congrArg (fun a=>A a.succ) h).trans qe.symm))
      obtain ⟨m,mP,mQ⟩ := (by decide : ∀ p q : Fin 3,∃ m,m≠p∧m≠q) p q
      have ipq : I p≠I q := fun h=>pq (Ii h)
      have imp : I m≠I p := fun h=>mP (Ii h)
      have imq : I m≠I q := fun h=>mQ (Ii h)
      have rank := (B.four_tail_rank_exact hq count i (I p) (I q) (I m)
        (Ne.symm (ni p)) (Ne.symm (ni q)) (Ne.symm (ni m)) ipq (Ne.symm imp) (Ne.symm imq)).trans ha
      have pp t : (P.cov (I p)).pk.val t+r*(P.cov (I q)).pk.val t=0 := by
        have h:=rel t
        rw [pe,qe,vA,vA] at h
        exact h
      have outside : ∀ a,J a≠G := by
        intro a
        rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
        · rw [pe]
          intro h
          have e := congrArg (fun a : Fin (4+(f+1))=>a.val) h
          change p.val+1=4 at e
          have n:=p.isLt
          omega
        · rw [qe]
          intro h
          have e := congrArg (fun a : Fin (4+(f+1))=>a.val) h
          change q.val+1=4 at e
          have n:=q.isLt
          omega
      have qG : dot (P.cov (I q)).pk.val (v (B.D d))=0 := by
        have ex := ext G outside 1
        change dot (V (J 1)) (V G)=0 at ex
        rw [qe,vA,vG] at ex
        exact ex
      rcases B.rank_four_mixed_then_disjoint_pure_pair_with_cover_guard i (I 0) (I p) (I q) (I m)
        (Ne.symm (ni p)) (Ne.symm (ni q)) ipq (ni m) imp imq g d dg P y yl H K0 sp (by omega)
        σ ss X iz u up ab gg (weight 0 p pe) (weight 1 q qe) r rp pp qG with w4|w3|⟨mz,s,sp',eq⟩
      · exact Or.inr (Or.inl w4)
      · exact Or.inr (Or.inr (Or.inl w3))
      · exact Or.inr (Or.inr (Or.inr ⟨I m,ni m,mz,s,sp',eq⟩))
    · have opp t : (P.cov (I p)).pk.val t+r*v (B.D d) t=0 := by
        have h:=rel t
        rw [pe,qe,vA,vG] at h
        exact h
      exact Or.inr (Or.inr (Or.inr ⟨I p,ni p,weight 0 p pe,r,rp,opp⟩))
    · let s := (1:R)/r
      have sp' : 0<s := inverse_positive_of_positive _ rp
      have rn : r≠0 := by grind only
      have sr : s*r=1 := AwgnFieldToolkit.div_mul_cancel rn
      have opp t : (P.cov (I q)).pk.val t+s*v (B.D d) t=0 := by
        have h:=rel t
        rw [pe,qe,vG,vA] at h
        change v (B.D d) t+r*(P.cov (I q)).pk.val t=0 at h
        have mul := congrArg (fun x:R=>s*x) h
        grind only
      exact Or.inr (Or.inr (Or.inr ⟨I q,ni q,weight 1 q qe,s,sp',opp⟩))
    · exact (ne (pe.trans qe.symm)).elim

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
