import AWGNFourteenthRankThreeInitialOneCoverTwoGuardsUntilSecondaryPairs
import AWGNFourteenthRankThreeOneCoverTwoGuardsThenHeadGuardLine
import AWGNFourteenthRankThreeOneCoverTwoGuardsThenHeadCoverLine
import AWGNFourteenthRankThreeOneCoverTwoGuardsThenDisjointPurePair
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankThreeInitialOneCoverTwoGuardsPlane
import AWGNFourteenthRankThreeOneCoverTwoGuardsSecondTriangleDispatch
import AWGNFourteenthHistoryCoversPlaneWithGuard
import AWGNFourteenthLowSomeGuardsInitialActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_one_cover_two_guards_reduce_to_disjoint_mixed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (D : Fin 2→Fin B.b) (Di : Function.Injective D) (e : Fin B.b) (ed : ∀ a,D a≠e)
    (k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (iz : (P.cov i).pk.weight=0) (u : Fin 2→R) (up : ∀ a,0<u a)
    (ab : (P.cov i).pk.val=(fun a=> -(coordinates (fun j=>v (B.D (D j))) u a)))
    (dj : ∀ a k',dot (v (B.D (D a))) (P.cov (twoRetainedOwners k l k')).pk.val=0)
    (dy : ∀ a k,dot (v (B.D (D a))) (y k)=0)
    (dg : ∀ a,dot (v (B.D (D a))) (v (B.D e))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃j : Fin B.q,j≠i ∧ (P.cov j).pk.weight=0 ∧ ∃ r : R,0<r ∧
      ∀ a,(P.cov j).pk.val a+r*v (B.D e) a=0 := by
  let I := twoRetainedOwners k l
  rcases B.rank_three_initial_one_cover_two_guards_until_secondary_pairs i D Di e ed k l ki li kl P y yl K0 sp
    rank iz u up ab dj dy dg with win|win|win|⟨H,σ,ss,X,J,c,Ji,cz,cp,bal,ext⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · let V : Fin (3+(f+1))→Fin (n+7)→R := Fin.addCases
      (Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)) (Fin.cases (v (B.D e)) y)
    let w : Fin (3+(f+1))→R := Fin.addCases
      (Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight)) (Fin.cases 0 (fun _ : Fin f=>1))
    let T : Fin 4→Fin (3+(f+1)) := Fin.castLE (by omega)
    have t0 : T 0=Fin.castAdd (f+1) (0:Fin 3) := rfl
    have t1 : T 1=Fin.castAdd (f+1) (1:Fin 3) := rfl
    have t2 : T 2=Fin.castAdd (f+1) (2:Fin 3) := rfl
    have t3 : T 3=Fin.natAdd 3 (0:Fin (f+1)) := rfl
    have tv0 : V (T 0)=X.val := by rw [t0];rfl
    have tv1 : V (T 1)=(P.cov k).pk.val := by rw [t1];rfl
    have tv2 : V (T 2)=(P.cov l).pk.val := by rw [t2];rfl
    have tv3 : V (T 3)=v (B.D e) := by rw [t3];rfl
    have tw0 : w (T 0)=X.weight := by rw [t0];rfl
    have tw1 : w (T 1)=(P.cov k).pk.weight := by rw [t1];rfl
    have tw2 : w (T 2)=(P.cov l).pk.weight := by rw [t2];rfl
    have split j : w j=0→∃ t:Fin 4,j=T t := by
      refine Fin.addCases (motive:=fun j=>w j=0→∃ t:Fin 4,j=T t) ?_ ?_ j
      · exact fun a _=>⟨Fin.castLE (by decide : 3≤4) a,rfl⟩
      · intro a
        refine Fin.cases (motive:=fun a=>w (Fin.natAdd 3 a)=0→∃ t : Fin 4,Fin.natAdd 3 a=T t) (fun _=>⟨3,t3.symm⟩) ?_ a
        intro a e
        have no : (1:R)=0 := by simpa only [w,Fin.addCases_right,Fin.cases_succ] using e
        grind only
    obtain ⟨p,pe⟩ := split (J 0) (cz 0)
    obtain ⟨q,qe⟩ := split (J 1) (cz 1)
    have pq : p≠q := fun e=>(by decide : (0:Fin 2)≠1) (Ji (pe.trans ((congrArg T e).trans qe.symm)))
    have pw : w (T p)=0 := pe ▸ cz 0
    have qw : w (T q)=0 := qe ▸ cz 1
    obtain ⟨ρ,ρp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp bal
    have rel0 b : V (T p) b+ρ*V (T q) b=0 := by simpa only [pe,qe] using rel b
    have rel1 : ∃ r:R,0<r ∧ ∀ a,V (T q) a+r*V (T p) a=0 := by
      let r := (1:R)/ρ
      have rp := inverse_positive_of_positive ρ ρp
      have rn : ρ≠0 := by grind only
      have ru : r*ρ=1 := AwgnFieldToolkit.div_mul_cancel rn
      exact ⟨r,rp,fun b=>by have mul:=congrArg (fun x:R=>r*x) (rel0 b);grind only⟩
    have ext0 j (jp : j≠T p) (jq : j≠T q) :
        dot (V (T p)) (V j)=0 ∧ dot (V (T q)) (V j)=0 := by
      have ne a : J a≠j := by
        rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
        · exact fun e=>jp (e.symm.trans pe)
        · exact fun e=>jq (e.symm.trans qe)
      exact ⟨by simpa only [pe] using ext j ne 0,by simpa only [qe] using ext j ne 1⟩
    have Tne {a b} (ne : a≠b) : T a≠T b := fun eq=>ne (Fin.ext (congrArg (fun a : Fin (3+(f+1))=>a.val) eq))
    have tvf (z : Fin f) : V (Fin.natAdd 3 z.succ)=y z := by
      simp only [V,Fin.addCases_right,Fin.cases_succ]
    have fne (b : Fin f) (a : Fin 4) : Fin.natAdd 3 b.succ≠T a := by
      intro eq
      have e := congrArg Fin.val eq
      change 3+(b.val+1)=a.val at e
      have lt := a.isLt
      omega
    apply Or.inr
    have orient (a b : Fin 4) (hit : (p=a ∧ q=b)∨(p=b ∧ q=a)) :
        w (T a)=0 ∧ w (T b)=0 ∧
        (∃ r:R,0<r ∧ ∀ t,V (T a) t+r*V (T b) t=0) ∧
        (∀ j,j≠T a→j≠T b→dot (V (T a)) (V j)=0 ∧ dot (V (T b)) (V j)=0) := by
      rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨pw,qw,⟨ρ,ρp,rel0⟩,ext0⟩
      · exact ⟨qw,pw,rel1,fun j ja jb=>⟨(ext0 j jb ja).2,(ext0 j jb ja).1⟩⟩
    have sort : ∀ p q : Fin 4,p≠q →
      ((p=0∧q=1)∨(p=1∧q=0)) ∨ ((p=0∧q=2)∨(p=2∧q=0)) ∨
      ((p=0∧q=3)∨(p=3∧q=0)) ∨ ((p=1∧q=2)∨(p=2∧q=1)) ∨
      ((p=1∧q=3)∨(p=3∧q=1)) ∨ ((p=2∧q=3)∨(p=3∧q=2)) := by decide
    rcases sort p q pq with h01|h02|h03|h12|h13|h23
    · obtain ⟨w0,w1,⟨t,tp,eq⟩,ex⟩ := orient 0 1 h01
      simp only [tw0,tw1] at w0 w1
      simp only [tv0,tv1] at eq
      have kg := (ex (T 3) (Tne (by decide)) (Tne (by decide))).2
      have kc := (ex (T 2) (Tne (by decide)) (Tne (by decide))).2
      have yy z := (ex (Fin.natAdd 3 z.succ) (fne z 0) (fne z 1)).2
      rcases B.rank_three_one_cover_two_guards_then_head_cover_line i k k l ki li kl
        D Di e ed rank P K0 sp y yl H σ ss X iz u up ab dg (dj · 0) (dj · 1) dy w0 w1 t tp eq
        (by simpa only [tv1,tv2] using kc) (by simpa only [tv1,tv3] using kg)
        (fun z=>by
          have zz : dot (V (T 1)) (V (Fin.natAdd 3 z.succ))=0 := yy z
          rwa [tv1,tvf] at zz) with out|out|out
      · exact Or.inr (Or.inr (Or.inl out))
      · exact Or.inl out
      · exact Or.inr (Or.inl out)
    · obtain ⟨w0,w2,⟨t,tp,eq⟩,ex⟩ := orient 0 2 h02
      simp only [tw0,tw2] at w0 w2
      simp only [tv0,tv2] at eq
      have kg := (ex (T 3) (Tne (by decide)) (Tne (by decide))).2
      have kc := (ex (T 1) (Tne (by decide)) (Tne (by decide))).2
      have yy z := (ex (Fin.natAdd 3 z.succ) (fne z 0) (fne z 2)).2
      rcases B.rank_three_one_cover_two_guards_then_head_cover_line i k l k li ki (Ne.symm kl)
        D Di e ed (by omega) P K0 sp y yl H σ ss X iz u up ab dg (dj · 1) (dj · 0) dy w0 w2 t tp eq
        (by simpa only [tv2,tv1] using kc) (by simpa only [tv2,tv3] using kg)
        (fun z=>by
          have zz : dot (V (T 2)) (V (Fin.natAdd 3 z.succ))=0 := yy z
          rwa [tv2,tvf] at zz) with out|out|out
      · exact Or.inr (Or.inr (Or.inl out))
      · exact Or.inl out
      · exact Or.inr (Or.inl out)
    · obtain ⟨w0,_,⟨t,tp,eq⟩,ex⟩ := orient 0 3 h03
      simp only [tw0] at w0
      simp only [tv0,tv3] at eq
      have e1 := (ex (T 1) (Tne (by decide)) (Tne (by decide))).2
      have e2 := (ex (T 2) (Tne (by decide)) (Tne (by decide))).2
      have yy z := (ex (Fin.natAdd 3 z.succ) (fne z 0) (fne z 3)).2
      rcases B.rank_three_one_cover_two_guards_then_head_guard_line i k k l ki li kl D Di e ed P K0 sp y yl rank
        H σ ss X w0 t tp eq iz u up ab dg (dj · 0) (dj · 1) dy (by simpa only [tv3,tv1] using e1)
        (by simpa only [tv3,tv2] using e2) (fun z=>by
          have zz : dot (V (T 3)) (V (Fin.natAdd 3 z.succ))=0 := yy z
          rwa [tv3,tvf] at zz) with win|win
      · exact Or.inr (Or.inr (Or.inl (by simpa only [Nat.add_comm f 2] using win)))
      · exact Or.inr (Or.inl win)
    · obtain ⟨w1,w2,⟨t,tp,eq⟩,ex⟩ := orient 1 2 h12
      simp only [tw1,tw2] at w1 w2
      simp only [tv1,tv2] at eq
      have e3 := (ex (T 3) (Tne (by decide)) (Tne (by decide))).2
      rcases B.rank_three_one_cover_two_guards_then_disjoint_pure_pair i k k l (Ne.symm ki) (Ne.symm li) kl D Di e ed
        P y yl H K0 sp rank σ ss X iz u up ab dg (dj · 0) (dj · 1) dy w1 w2 t tp eq (by simpa only [tv2,tv3] using e3) with win|win
      · exact Or.inr (Or.inr (Or.inl win))
      · exact Or.inr (Or.inl win)
    · obtain ⟨w1,_,⟨t,tp,eq⟩,_⟩ := orient 1 3 h13
      simp only [tw1] at w1
      simp only [tv1,tv3] at eq
      exact Or.inr (Or.inr (Or.inr ⟨k,ki,w1,t,tp,eq⟩))
    · obtain ⟨w2,_,⟨t,tp,eq⟩,_⟩ := orient 2 3 h23
      simp only [tw2] at w2
      simp only [tv2,tv3] at eq
      exact Or.inr (Or.inr (Or.inr ⟨l,li,w2,t,tp,eq⟩))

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
