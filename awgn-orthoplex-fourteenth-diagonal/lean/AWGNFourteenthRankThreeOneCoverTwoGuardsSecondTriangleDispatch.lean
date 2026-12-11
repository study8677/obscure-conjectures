import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankThreeOneCoverTwoGuardsThenDisjointTriangle
import AWGNFourteenthRankThreeOneCoverTwoGuardsThenHeadTriangle
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_one_cover_two_guards_second_triangle_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (G₀ : Fin 2→Fin B.b) (Gi : Function.Injective G₀) (d : Fin B.b) (dg : ∀ a,G₀ a≠d) (rank : B.k i+(B.k k+B.k l)=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowSomeGuardsInitialActivationSevenResidual B i k G₀ P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : Fin 2→R) (rp : ∀ a,0<r a)
    (opp : (P.cov i).pk.val=(fun a=> -(coordinates (fun t=>v (B.D (G₀ t))) r a)))
    (gg : ∀ a,dot (v (B.D (G₀ a))) (v (B.D d))=0)
    (Gk : ∀ a,dot (v (B.D (G₀ a))) (P.cov k).pk.val=0)
    (Gl : ∀ a,dot (v (B.D (G₀ a))) (P.cov l).pk.val=0)
    (Gy : ∀ a b,dot (v (B.D (G₀ a))) (y b)=0)
    (I : Fin 3→Fin (3+(f+1))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ a,0<c a) :
    let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (twoRetainedOwners k l a)).pk.val)
    let g : Fin 3→R := Fin.cases X.weight (fun a=>(P.cov (twoRetainedOwners k l a)).pk.weight)
    let V : Fin (3+(f+1))→Fin (n+7)→R := Fin.addCases C (Fin.cases (v (B.D d)) y)
    let w : Fin (3+(f+1))→R := Fin.addCases g (Fin.cases 0 (fun _ : Fin f=>1))
    (∀ a,w (I a)=0) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→0<w j ∧ V j=(fun _=>0)) →
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro C g V w Iz cz bi full
  let G := Fin.natAdd 3 (0 : Fin (f+1))
  have hit : ∃ a,I a=G := by
    classical
    by_cases yes : ∃ a,I a=G
    · exact yes
    · have p := (full G (fun a h=>yes ⟨a,h⟩)).1
      simp only [G,w,Fin.addCases_right,Fin.cases_zero] at p
      grind only
  obtain ⟨z,ze⟩ := hit
  let u := omitFamilyIndex z
  have uN a : u a≠z := omitFamilyIndex_not z a
  have group j : w j=0→j≠G→∃ a : Fin 3,j=Fin.castAdd (f+1) a :=
    Fin.addCases (motive:=fun j=>w j=0→j≠G→∃ a : Fin 3,j=Fin.castAdd (f+1) a)
      (fun a _ _=>⟨a,rfl⟩)
      (fun b=>Fin.cases (motive:=fun b=>w (Fin.natAdd 3 b)=0→Fin.natAdd 3 b≠G→_)
        (fun _ no=>False.elim (no rfl))
        (fun _ h _=>by simp only [w,Fin.addCases_right,Fin.cases_succ] at h;grind only) b) j
  have label a : ∃ b : Fin 3,I (u a)=Fin.castAdd (f+1) b :=
    group _ (Iz _) (fun h=>uN a (Ii (h.trans ze.symm)))
  classical
  let p a := Classical.choose (label a)
  have pe a : I (u a)=Fin.castAdd (f+1) (p a) := Classical.choose_spec (label a)
  have pIn : Function.Injective p := fun a b e=>omitFamilyIndex_inj z (Ii ((pe a).trans
    ((congrArg (Fin.castAdd (f+1)) e).trans (pe b).symm)))
  have c01 : p 0≠p 1 := fun e=>(by decide : (0:Fin 2)≠1) (pIn e)
  have sort : ∀ a b : Fin 3,a≠b → ∃ s t : Fin 2,s≠t ∧
      ((Fin.cases (motive:=fun _=>Fin 3) a (fun _ : Fin 1=>b) s=0 ∧ Fin.cases (motive:=fun _=>Fin 3) a (fun _ : Fin 1=>b) t=1) ∨
       (Fin.cases (motive:=fun _=>Fin 3) a (fun _ : Fin 1=>b) s=0 ∧ Fin.cases (motive:=fun _=>Fin 3) a (fun _ : Fin 1=>b) t=2) ∨
       (Fin.cases (motive:=fun _=>Fin 3) a (fun _ : Fin 1=>b) s=1 ∧ Fin.cases (motive:=fun _=>Fin 3) a (fun _ : Fin 1=>b) t=2)) := by decide
  obtain ⟨a,b,ab,ord⟩ := sort (p 0) (p 1) c01
  have pp (a : Fin 2) : Fin.cases (p 0) (fun _ : Fin 1=>p 1) a=p a := by
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl <;> rfl
  rw [pp a,pp b] at ord
  let perm : Fin 3→Fin 3 := Fin.cases (u a) (Fin.cases (u b) (fun _ : Fin 1=>z))
  have uv : u a≠u b := fun h=>ab (omitFamilyIndex_inj z h)
  have RI : Function.Injective perm := by
    intro a b e
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl <;>
      rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) b with rfl|rfl|rfl
    all_goals first | rfl | exact (uv e).elim | exact (uv e.symm).elim |
      exact (uN _ e).elim | exact (uN _ e.symm).elim
  obtain ⟨c',cp',cz',bi'⟩ := positive_circuit_reindex (fun a=>V (I a)) c cp cz bi perm RI
  let Q : Fin 3→Fin (n+7)→R := Fin.cases (C (p a)) (Fin.cases (C (p b)) (fun _ : Fin 1=>v (B.D d)))
  have row q : V (I (perm q))=Q q := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) q with rfl|rfl|rfl
    · change V (I (u a))=C (p a); rw [pe]; simp only [V,Fin.addCases_left]
    · change V (I (u b))=C (p b); rw [pe]; simp only [V,Fin.addCases_left]
    · change V (I z)=v (B.D d); rw [ze]; simp only [V,G,Fin.addCases_right,Fin.cases_zero]
  have dep : coordinates Q c'=(fun _=>0) := (funext row) ▸ cz'
  have ind : CoordinateIndependent (fun a : Fin 2=>Q a.succ) := (funext (fun a : Fin 2=>row a.succ)) ▸ bi'
  have aw : g (p a)=0 := by simpa only [pe,w,Fin.addCases_left] using Iz (u a)
  have bw : g (p b)=0 := by simpa only [pe,w,Fin.addCases_left] using Iz (u b)
  have onto : ∀ t : Fin 3,t=perm 0∨t=perm 1∨t=perm 2 := by
    have rule : ∀ a b c : Fin 3,a≠b→a≠c→b≠c→∀ t,t=a∨t=b∨t=c := by decide
    exact rule _ _ _ uv (uN a) (uN b)
  have finite t : y t=(fun _=>0) := by
    let F := Fin.natAdd 3 t.succ
    have h q : I q≠F := by
      intro e
      have ee := Iz q
      rw [e] at ee
      simp only [F,w,Fin.addCases_right,Fin.cases_succ] at ee
      grind only
    simpa only [V,F,Fin.addCases_right,Fin.cases_succ] using (full F h).2
  have exterior (q : Fin 3) (qa : q≠p a) (qb : q≠p b) : C q=(fun _=>0) := by
    let F := Fin.castAdd (f+1) q
    have h j : I j≠F := by
      rcases onto j with h|h|h
      · rw [h];change I (u a)≠F;rw [pe]
        intro eq;exact qa (Fin.ext (congrArg (fun w : Fin (3+(f+1))=>w.val) eq.symm))
      · rw [h];change I (u b)≠F;rw [pe]
        intro eq;exact qb (Fin.ext (congrArg (fun w : Fin (3+(f+1))=>w.val) eq.symm))
      · rw [h];change I z≠F;rw [ze]
        intro eq
        have n := congrArg Fin.val eq
        change 3=q.val at n
        exact (Nat.ne_of_lt q.isLt) n.symm
    simpa only [V,F,Fin.addCases_left] using (full F h).2
  have y0 v a : dot v (y a)=0 := by rw [finite]; exact AwgnFieldProjection.dot_zero_right _
  have col (p' : Fin (n+7)→R) (q : Fin 3) (qa : q≠p a) (qb : q≠p b) : dot p' (C q)=0 := by
    rw [exterior q qa qb];exact AwgnFieldProjection.dot_zero_right _
  have pair0 (p0 p1 : Fin (n+7)→R) (pa : C (p a)=p0) (pb : C (p b)=p1) j' :
      c' 0*p0 j'+c' 1*p1 j'+c' 2*v (B.D d) j'=0 := by
    have h := congrFun dep j'
    rw [awgn_coordinates_three] at h
    change c' 0*C (p a) j'+c' 1*C (p b) j'+c' 2*v (B.D d) j'=0 at h
    rwa [pa,pb] at h
  have normalized (p1 : Fin (n+7)→R) (pa : C (p a)=X.val) (pb : C (p b)=p1) :
      X.val=(fun a=> -((c' 1/c' 0)*p1 a+(c' 2/c' 0)*v (B.D d) a)) := by
    funext i
    have norm := awgn_normalize_quad (c' 0) (c' 1) (c' 2) 0 (X.val i) (p1 i) (v (B.D d) i) 0 (cp' 0)
      (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using pair0 _ _ pa pb i)
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at norm
    grind only
  have up1 := (dual_positive_quantities_nonzero _ _ (cp' 1) (cp' 0)).2.2.2
  have up2 := (dual_positive_quantities_nonzero _ _ (cp' 2) (cp' 0)).2.2.2
  rcases ord with ⟨p0,p1⟩|⟨p0,p1⟩|⟨p0,p1⟩
  · have ac : C (p a)=X.val := by rw [p0];rfl
    have bc : C (p b)=(P.cov k).pk.val := by rw [p1];rfl
    have zk : (P.cov k).pk.weight=0 := by have h:=bw;rw [p1] at h;exact h
    have az : X.weight=0 := by have h:=aw;rw [p0] at h;exact h
    have I' : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D d))) := by
      exact (by simpa only [Q,bc,Fin.cases_succ] using ind)
    have nc0 : (2:Fin 3)≠p a := by rw [p0];decide
    have nc1 : (2:Fin 3)≠p b := by rw [p1];decide
    exact Or.inl (B.rank_three_one_cover_two_guards_then_head_triangle i k k l ki li kl G₀ Gi d dg rank P K0 sp y yl
      H σ ss X iz r rp opp gg Gk Gl Gy az zk (c' 1/c' 0) (c' 2/c' 0) up1 up2 (normalized _ ac bc) I'
      (col _ 2 nc0 nc1) (col _ 2 nc0 nc1) (y0 _) (y0 _))
  · have ac : C (p a)=X.val := by rw [p0];rfl
    have bc : C (p b)=(P.cov l).pk.val := by rw [p1];rfl
    have zl : (P.cov l).pk.weight=0 := by have h:=bw;rw [p1] at h;exact h
    have az : X.weight=0 := by have h:=aw;rw [p0] at h;exact h
    have I' : CoordinateIndependent (Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>v (B.D d))) := by
      exact (by simpa only [Q,bc,Fin.cases_succ] using ind)
    have nc0 : (1:Fin 3)≠p a := by rw [p0];decide
    have nc1 : (1:Fin 3)≠p b := by rw [p1];decide
    exact Or.inl (B.rank_three_one_cover_two_guards_then_head_triangle i k l k li ki (Ne.symm kl) G₀ Gi d dg (by omega) P K0 sp y yl
      H σ ss X iz r rp opp gg Gl Gk Gy az zl (c' 1/c' 0) (c' 2/c' 0) up1 up2 (normalized _ ac bc) I'
      (col _ 1 nc0 nc1) (col _ 1 nc0 nc1) (y0 _) (y0 _))
  · have ac : C (p a)=(P.cov k).pk.val := by rw [p0];rfl
    have bc : C (p b)=(P.cov l).pk.val := by rw [p1];rfl
    have zk : (P.cov k).pk.weight=0 := by have h:=aw;rw [p0] at h;exact h
    have zl : (P.cov l).pk.weight=0 := by have h:=bw;rw [p1] at h;exact h
    have I' : CoordinateIndependent (Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>v (B.D d))) := by
      exact (by simpa only [Q,bc,Fin.cases_succ] using ind)
    exact Or.inr (B.rank_three_one_cover_two_guards_then_disjoint_triangle i k k l ki li kl G₀ Gi d dg rank P K0 sp y yl
      H σ ss X iz r rp opp gg Gk Gl Gy zk zl ⟨c' 0,c' 1,c' 2,cp' 0,cp' 1,cp' 2,pair0 _ _ ac bc⟩ I' (y0 _) (y0 _))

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
