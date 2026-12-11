import AWGNFourteenthRankFourPurePairTwoCoversTwoGuardsUntilSecondPairs
import AWGNFourteenthRankFourPureSecondaryMustMixGuard
import AWGNFourteenthRankFourPureThenHeadGuardWithTwoCoversGuardLine
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_pair_two_covers_two_guards_until_disjoint_second_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j) (hq : B.q=4) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ∃ k : Fin B.q,∃ d g : Fin B.b,g≠d ∧ (P.cov k).pk.weight=0 ∧
      ∃ r : R,0<r ∧ (∀ a,(P.cov k).pk.val a+r*v (B.D d) a=0) ∧ dot (v (B.D d)) (v (B.D g))=0 := by
  rcases B.rank_four_pure_pair_two_covers_two_guards_until_second_pairs i j ij hq hb ha count P y yl K0 sp iz jz u up ab qg with
    win|win|win|⟨I,Ii,hi,hj,H,σ,ss,X,J,c,Ji,wz,cp,cz,ext⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · obtain ⟨a,d,lab⟩ := B.rank_four_pure_secondary_mixed_guard_labels ha hb i j I hi hj P sp y yl H σ X
      jz qg J Ji c cp wz cz ext
    let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (fun b=>(P.cov (I b)).pk.val)
    let w₀ : Fin 3→R := Fin.cases X.weight (fun b=>(P.cov (I b)).pk.weight)
    let V : Fin (3+(B.b+f))→Fin (n+7)→R := Fin.addCases C (Fin.addCases (fun d=>v (B.D d)) y)
    let w : Fin (3+(B.b+f))→R := Fin.addCases w₀ (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let A (a : Fin 3) := Fin.castAdd (B.b+f) a
    let G (d : Fin B.b) := Fin.natAdd 3 (Fin.castAdd f d)
    let F (i : Fin f) := Fin.natAdd 3 (Fin.natAdd B.b i)
    have av a : V (A a)=C a := by simp only [V,A,Fin.addCases_left]
    have aw a : w (A a)=w₀ a := by simp only [w,A,Fin.addCases_left]
    have gv d : V (G d)=v (B.D d) := by simp only [V,G,Fin.addCases_right,Fin.addCases_left]
    have fv a : V (F a)=y a := by simp only [V,F,Fin.addCases_right]
    have ga d a : G d≠A a := by
      intro e
      have q := congrArg (fun x : Fin (3+(B.b+f))=>x.val) e
      change 3+d.val=a.val at q
      have lt := a.isLt
      omega
    have fG a d : F a≠G d := by
      intro e
      have q := congrArg (fun x : Fin (3+(B.b+f))=>x.val) e
      change 3+(B.b+a.val)=3+d.val at q
      have lt := d.isLt
      omega
    have fA a b : F a≠A b := by
      intro e
      have q := congrArg (fun x : Fin (3+(B.b+f))=>x.val) e
      change 3+(B.b+a.val)=b.val at q
      have lt := b.isLt
      omega
    obtain ⟨r,rp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp cz
    have orientation : ∃ p q : Fin 2,p≠q ∧ J p=A a ∧ J q=G d ∧ ∃ r:R,0<r ∧
        ∀ t,V (J p) t+r*V (J q) t=0 := by
      rcases lab with ⟨h,j⟩|⟨h,j⟩
      · exact ⟨0,1,by decide,h,j,r,rp,rel⟩
      · let s := (1:R)/r
        have sp' : 0<s := inverse_positive_of_positive _ rp
        have rn : r≠0 := by grind only
        have sr : s*r=1 := AwgnFieldToolkit.div_mul_cancel rn
        refine ⟨1,0,by decide,h,j,s,sp',?_⟩
        intro t
        have mul := congrArg (fun x:R=>s*x) (rel t)
        grind only
    obtain ⟨p,q,pq,pa,qd,r,rp,eq⟩ := orientation
    obtain ⟨gg,gd⟩ := (by decide : ∀ x : Fin 2,∃ y : Fin 2,y≠x) (Fin.cast hb d)
    let g : Fin B.b := Fin.cast hb.symm gg
    have gn : g≠d := fun h=>gd (Fin.ext (congrArg (fun a : Fin B.b=>a.val) h))
    have ge : G g≠G d := by
      intro h
      apply gn
      have e := congrArg (fun a : Fin (3+(B.b+f))=>a.val) h
      change 3+g.val=3+d.val at e
      exact Fin.ext (by omega)
    have ev z (za : z≠A a) (zg : z≠G d) : dot (v (B.D d)) (V z)=0 := by
      have he := ext z (fun b=>by
        rcases (by decide : ∀ p q : Fin 2,p≠q→∀ b,b=p∨b=q) p q pq b with rfl|rfl
        · rw [pa];exact Ne.symm za
        · rw [qd];exact Ne.symm zg) q
      change dot (V (J q)) (V z)=0 at he
      rwa [qd,gv] at he
    have gg : dot (v (B.D d)) (v (B.D g))=0 := by
      simpa only [gv] using ev (G g) (ga g a) ge
    have az : w₀ a=0 := by
      have e : w (J p)=0 := wz p
      rwa [pa,aw] at e
    have opp t : C a t+r*v (B.D d) t=0 := by
      have e:=eq t
      rwa [pa,qd,av,gv] at e
    have aCase : a=0∨∃ k : Fin 2,a=k.succ :=
      Fin.cases (motive:=fun a=>a=0∨∃ k : Fin 2,a=k.succ) (Or.inl rfl) (fun a=>Or.inr ⟨a,rfl⟩) a
    rcases aCase with rfl|⟨k,rfl⟩
    · have rank := (B.four_tail_rank_exact hq count i j (I 0) (I 1) ij (Ne.symm (hi 0)) (Ne.symm (hi 1))
          (Ne.symm (hj 0)) (Ne.symm (hj 1)) (fun e=>(by decide : (0:Fin 2)≠1) (Ii e))).trans ha
      have pc (k : Fin 2) : dot (v (B.D d)) (P.cov (I k)).pk.val=0 := by
        have ne : A k.succ≠A 0 := by
          intro h
          have e:=congrArg (fun a : Fin (3+(B.b+f))=>a.val) h
          change k.val+1=0 at e
          omega
        simpa only [av,C,Fin.cases_succ] using ev (A k.succ) ne (Ne.symm (ga d k.succ))
      have gy a : dot (v (B.D d)) (y a)=0 := by simpa only [fv] using ev (F a) (fA a 0) (fG a d)
      rcases B.rank_four_pure_then_head_guard_with_two_covers_guard_line i j (I 0) (I 1)
        (hi 0) (hj 0) (hi 1) (hj 1) (fun e=>(by decide : (0:Fin 2)≠1) (Ii e)) d g gn P K0 sp y yl (by omega)
        H σ ss X az r rp opp iz jz u up ab qg (pc 0) (pc 1) gg gy with w4|w3
      · exact Or.inr (Or.inl w4)
      · exact Or.inr (Or.inr (Or.inl w3))
    · exact Or.inr (Or.inr (Or.inr ⟨I k,d,g,gn,az,r,rp,opp,gg⟩))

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
