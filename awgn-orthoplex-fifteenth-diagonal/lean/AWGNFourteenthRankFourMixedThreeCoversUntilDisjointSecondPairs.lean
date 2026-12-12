import AWGNFourteenthRankFourMixedThreeCoversUntilSecondPairs
import AWGNFourteenthRankFourMixedThenHeadGuardThreeCoversLineCloses
import AWGNFourteenthRankFourMixedThenHeadCoverWithTwoCoversGuardLine
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_three_covers_until_disjoint_second_pairs {m n f h : Nat}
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
    ∃ (I : Fin 3→Fin B.q),Function.Injective I ∧ (∀ a,I a≠i) ∧
      ∃ H : LowOneGuardInitialActivationSevenResidual B i (I 0) g P y,
        ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn H.stage P.W0 ω v σ,
          let V : Fin (4+(f+1))→Fin (n+7)→R := Fin.addCases (Fin.cases X.val (fun a=>(P.cov (I a)).pk.val))
            (Fin.cases (v (B.D d)) y)
          let w : Fin (4+(f+1))→R := Fin.addCases (Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight))
            (Fin.cases 0 (fun _ : Fin f=>1))
          ∃ (J : Fin 2→Fin (4+(f+1))) (c : Fin 2→R),Function.Injective J ∧
            (∀ a,w (J a)=0) ∧ (∀ a,0<c a) ∧ coordinates (fun a=>V (J a)) c=(fun _=>0) ∧
            (∀ j,(∀ a,J a≠j)→∀ a,dot (V (J a)) (V j)=0) ∧
            (∀ a,J a≠Fin.castAdd (f+1) (0:Fin 4)) := by
  rcases B.rank_four_mixed_three_covers_until_second_pairs hq ha count i g d dg P K0 sp y yl iz u up ab gg with
    win|win|⟨I,Ii,ni,H,σ,ss,X,J,c,Ji,wz,cp,cz,ext⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr (Or.inl win))
  · let C : Fin 4→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)
    let w₀ : Fin 4→R := Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight)
    let V : Fin (4+(f+1))→Fin (n+7)→R := Fin.addCases C (Fin.cases (v (B.D d)) y)
    let w : Fin (4+(f+1))→R := Fin.addCases w₀ (Fin.cases 0 (fun _ : Fin f=>1))
    let A (a : Fin 4) := Fin.castAdd (f+1) a
    let G := Fin.natAdd 4 (0:Fin (f+1))
    let F (a : Fin f) := Fin.natAdd 4 a.succ
    have vA a : V (A a)=C a := by simp only [A,V,Fin.addCases_left]
    have wA a : w (A a)=w₀ a := by simp only [A,w,Fin.addCases_left]
    have vG : V G=v (B.D d) := by simp only [G,V,Fin.addCases_right,Fin.cases_zero]
    have vF a : V (F a)=y a := by simp only [F,V,Fin.addCases_right,Fin.cases_succ]
    have split b : w b=0→(∃ a,b=A a)∨b=G :=
      Fin.addCases (motive:=fun b=>w b=0→(∃ a,b=A a)∨b=G)
        (fun a _=>Or.inl ⟨a,rfl⟩)
        (fun a=>Fin.cases (motive:=fun a=>w (Fin.natAdd 4 a)=0→(∃ b,Fin.natAdd 4 a=A b)∨Fin.natAdd 4 a=G)
          (fun _=>Or.inr rfl) (fun _ h=>by simp only [w,Fin.addCases_right,Fin.cases_succ] at h;grind only) a) b
    have notA a : G≠A a := by
      intro eq
      have e := congrArg (fun t : Fin (4+(f+1))=>t.val) eq
      change 4=a.val at e
      have lt:=a.isLt
      omega
    have notF a b : F a≠A b := by
      intro eq
      have e := congrArg (fun t : Fin (4+(f+1))=>t.val) eq
      change 4+(a.val+1)=b.val at e
      have lt:=b.isLt
      omega
    have fg a : F a≠G := by
      intro eq
      have e := congrArg (fun t : Fin (4+(f+1))=>t.val) eq
      change 4+(a.val+1)=4 at e
      omega
    obtain ⟨r,rp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp cz
    let s := (1:R)/r
    have sp' : 0<s := inverse_positive_of_positive _ rp
    have rn : r≠0 := by grind only
    have sr : s*r=1 := AwgnFieldToolkit.div_mul_cancel rn
    have rev a : V (J 1) a+s*V (J 0) a=0 := by
      have mul := congrArg (fun x:R=>s*x) (rel a)
      grind only
    have close (a b : Fin 2) (an : a≠b) (head : J a=A 0)
        (r : R) (rp : 0<r) (eq : ∀ t,V (J a) t+r*V (J b) t=0) :
        Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
        Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
      have opposite : J a≠J b := fun e=>an (Ji e)
      have xz : X.weight=0 := by
        have e : w (J a)=0 := wz a
        rw [head,wA] at e
        exact e
      have ex z (za : z≠J a) (zb : z≠J b) : dot (V (J b)) (V z)=0 :=
        ext z (fun v=>by
          rcases (by decide : ∀ a b : Fin 2,a≠b→∀ v,v=a∨v=b) a b an v with rfl|rfl
          · exact Ne.symm za
          · exact Ne.symm zb) b
      rcases split (J b) (wz b) with ⟨j,je⟩|je
      · have j0 : j≠0 := fun h=>opposite (head.trans ((congrArg A h).symm.trans je.symm))
        obtain ⟨j,hj⟩ : ∃ k : Fin 3,j=k.succ :=
          Fin.cases (motive:=fun j=>j≠0→∃ k : Fin 3,j=k.succ) (fun h=>(h rfl).elim) (fun k _=>⟨k,rfl⟩) j j0
        rw [hj] at je
        have jz : (P.cov (I j)).pk.weight=0 := by
          have h : w (J b)=0 := wz b
          rw [je,wA] at h
          exact h
        have opp t : X.val t+r*(P.cov (I j)).pk.val t=0 := by
          have h:=eq t
          rw [head,je,vA,vA] at h
          exact h
        have na k (kj : k≠j) : A k.succ≠J b := by
          rw [je]
          intro eq
          apply kj
          exact Fin.ext (by have h:=congrArg (fun a : Fin (4+(f+1))=>a.val) eq;change k.val+1=j.val+1 at h;omega)
        have n0 (k : Fin 3) : A k.succ≠J a := by
          rw [head]
          intro eq
          have h := congrArg (fun a : Fin (4+(f+1))=>a.val) eq
          change k.val+1=0 at h
          omega
        obtain ⟨k,l,kj,lj,kl⟩ := (by decide : ∀ j : Fin 3,∃ k l,k≠j∧l≠j∧k≠l) j
        have rr := (B.four_tail_rank_exact hq count i (I j) (I k) (I l) (Ne.symm (ni j))
          (Ne.symm (ni k)) (Ne.symm (ni l)) (fun e=>kj (Ii e.symm))
          (fun e=>lj (Ii e.symm)) (fun e=>kl (Ii e))).trans ha
        have cj k (kj : k≠j) : dot (P.cov (I j)).pk.val (P.cov (I k)).pk.val=0 := by
          simpa only [je,vA,C,Fin.cases_succ] using ex (A k.succ) (n0 k) (na k kj)
        exact B.rank_four_mixed_then_head_cover_with_two_covers_guard_line i (I 0) (I j) (I k) (I l)
          (ni j) (ni k) (ni l) (fun e=>kj (Ii e.symm)) (fun e=>lj (Ii e.symm)) (fun e=>kl (Ii e))
          g d dg (by omega) P K0 sp y yl H σ ss X iz u up ab gg xz jz r rp opp (cj k kj) (cj l lj)
          (by simpa only [je,vA,vG,C,Fin.cases_succ] using ex G (head ▸ notA 0) (je ▸ notA j.succ))
          (fun a'=>by simpa only [je,vA,vF,C,Fin.cases_succ] using ex (F a') (head ▸ notF a' 0) (je ▸ notF a' j.succ))
      · have opp t : X.val t+r*v (B.D d) t=0 := by
          have h:=eq t
          rw [head,je,vA,vG] at h
          exact h
        have rr := (B.four_tail_rank_exact hq count i (I 0) (I 1) (I 2) (Ne.symm (ni 0))
          (Ne.symm (ni 1)) (Ne.symm (ni 2)) (fun e=>(by decide : (0:Fin 3)≠1) (Ii e))
          (fun e=>(by decide : (0:Fin 3)≠2) (Ii e)) (fun e=>(by decide : (1:Fin 3)≠2) (Ii e))).trans ha
        have gp j' : dot (v (B.D d)) (P.cov (I j')).pk.val=0 := by
          have zo : A j'.succ≠A 0 := by
            intro e
            have nv := congrArg (fun a : Fin (4+(f+1))=>a.val) e
            change j'.val+1=0 at nv
            omega
          simpa only [je,vG,vA,C,Fin.cases_succ] using ex (A j'.succ) (head ▸ zo) (je ▸ Ne.symm (notA j'.succ))
        have gY a' : dot (v (B.D d)) (y a')=0 := by
          simpa only [je,vG,vF] using ex (F a') (head ▸ notF a' 0) (je ▸ fg a')
        rcases B.rank_four_mixed_then_head_guard_three_covers_line_closes i (I 0) (I 0) (I 1) (I 2)
          (ni 0) (ni 1) (ni 2) (fun e=>(by decide : (0:Fin 3)≠1) (Ii e))
          (fun e=>(by decide : (0:Fin 3)≠2) (Ii e)) (fun e=>(by decide : (1:Fin 3)≠2) (Ii e))
          g d dg P K0 sp y yl (by omega) H σ ss X xz r rp opp iz u up ab gg
          (fun z hz=>by
            rcases hz with h|h|h
            · rw [h];exact gp 0
            · rw [h];exact gp 1
            · rw [h];exact gp 2)
          gY with a|b
        · exact Or.inr a
        · exact Or.inl b
    classical
    by_cases h0 : J 0=A 0
    · rcases close 0 1 (by decide) h0 r rp rel with a|b
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl b))
    · by_cases h1 : J 1=A 0
      · rcases close 1 0 (by decide) h1 s sp' rev with a|b
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inr (Or.inr ⟨I,Ii,ni,H,σ,ss,X,J,c,Ji,wz,cp,cz,ext,
          fun a=>by
            rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
            · exact h0
            · exact h1⟩))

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
