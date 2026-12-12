import AWGNFourteenthRankThreeTriangleShape
import AWGNFourteenthThreeTailRankExact
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthGuardTripleGeneralStage

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

private theorem triangle_3_cases : ∀ a : Fin 3,a=0∨a=1∨a=2 := by decide

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_triangle_normalized {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=3) (ha : B.a=3)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin 3→Fin (B.q+(B.b+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∃ (i j k : Fin B.q), i≠j ∧ k≠i ∧ k≠j ∧ (B.k i+B.k j)+B.k k=3 ∧
      ∃ (d : Fin B.b) (D : Fin 2→Fin B.b), Function.Injective D ∧ (∀ a,D a≠d) ∧
      (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)) ∧
      CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))) ∧
      (∀ a,dot (P.cov j).pk.val (y a)=0) ∧ (∀ a,dot (v (B.D d)) (y a)=0) ∧
      dot (P.cov j).pk.val (P.cov k).pk.val=0 ∧ dot (v (B.D d)) (P.cov k).pk.val=0 ∧
      (∀ a,dot (P.cov j).pk.val (v (B.D (D a)))=0) ∧ (∀ a,dot (v (B.D d)) (v (B.D (D a)))=0)) ∨
    (∃ (i k l : Fin B.q), k≠i ∧ l≠i ∧ k≠l ∧ B.k i+(B.k k+B.k l)=3 ∧
      ∃ (D : Fin 2→Fin B.b) (e : Fin B.b),Function.Injective D ∧ (∀ a,D a≠e) ∧
      (P.cov i).pk.weight=0 ∧ ∃ u : Fin 2→R,(∀ a,0<u a) ∧
      ((P.cov i).pk.val=(fun a=> -(coordinates (fun j=>v (B.D (D j))) u a))) ∧
      (∀ a,dot (v (B.D (D a))) (P.cov k).pk.val=0) ∧
      (∀ a,dot (v (B.D (D a))) (P.cov l).pk.val=0) ∧
      (∀ a k,dot (v (B.D (D a))) (y k)=0) ∧ (∀ a,dot (v (B.D (D a))) (v (B.D e))=0)) := by
  intro V g iz cz bas ort
  classical
  obtain ⟨p,q,r,pq,pr,qr,⟨i,ip⟩,⟨d,dr⟩,mid⟩ :=
    B.rank_three_initial_triangle_shape hq hb ha P y yl I Ii c cp iz cz bas ort
  let perm : Fin 3→Fin 3 := Fin.cases p (Fin.cases q (fun _=>r))
  have permI : Function.Injective perm := by
    intro x y e
    rcases triangle_3_cases x with rfl|rfl|rfl <;> rcases triangle_3_cases y with rfl|rfl|rfl
    all_goals first | rfl | exact (pq e).elim | exact (pq e.symm).elim |
      exact (pr e).elim | exact (pr e.symm).elim | exact (qr e).elim | exact (qr e.symm).elim
  have hit t : t=p∨t=q∨t=r :=
    (by decide : ∀ p q r : Fin 3,p≠q→p≠r→q≠r→∀ t,t=p∨t=q∨t=r) p q r pq pr qr t
  obtain ⟨w,wp,wz,wi⟩ := positive_circuit_reindex (fun t=>V (I t)) c cp cz bas perm permI
  have row0 : V (I p)=(P.cov i).pk.val := by simp only [ip,V,Fin.addCases_left]
  have row2 : V (I r)=v (B.D d) := by simp only [dr,V,Fin.addCases_right,Fin.addCases_left]
  have w0 : (P.cov i).pk.weight=0 := by simpa only [ip,g,Fin.addCases_left] using iz p
  have coverGuard (i : Fin B.q) (d : Fin B.b) :
      Fin.castAdd (B.b+f) i≠Fin.natAdd B.q (Fin.castAdd f d) := by
    intro e
    have h := congrArg Fin.val e
    change i.val=B.q+d.val at h
    have a:=i.isLt
    omega
  have cf (i : Fin B.q) (a : Fin f) :
      Fin.castAdd (B.b+f) i≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
    intro e
    have h := congrArg Fin.val e
    change i.val=B.q+(B.b+a.val) at h
    have a:=i.isLt
    omega
  have gf (d : Fin B.b) (a : Fin f) :
      Fin.natAdd B.q (Fin.castAdd f d)≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
    intro e
    have h := congrArg Fin.val e
    change B.q+d.val=B.q+(B.b+a.val) at h
    have a:=d.isLt
    omega
  have guardNe (a b : Fin B.b) (h : a≠b) :
      Fin.natAdd B.q (Fin.castAdd f a)≠Fin.natAdd B.q (Fin.castAdd f b) := by
    intro eq
    have e := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) eq
    change B.q+a.val=B.q+b.val at e
    exact h (Fin.ext (by omega))
  have covNe (a b : Fin B.q) (h : a≠b) :
      Fin.castAdd (B.b+f) a≠Fin.castAdd (B.b+f) b :=
    fun e=>h (Fin.ext (congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) e))
  have chooseTwo {n : Nat} (hn : n=3) (i : Fin n) :
      ∃ j k,j≠i ∧ k≠i ∧ j≠k := by
    subst n
    exact (by decide : ∀ i : Fin 3,∃ j k,j≠i∧k≠i∧j≠k) i
  have chooseOne {n : Nat} (hn : n=3) (i j : Fin n) :
      ∃ k,k≠i ∧ k≠j := by
    subst n
    exact (by decide : ∀ i j : Fin 3,∃ k,k≠i∧k≠j) i j
  have mass a : w 0*V (I p) a+(w 1*V (I q) a+w 2*V (I r) a)=0 := by
    have h := congrFun wz a
    change finSum (fun t=>w t*V (I (perm t)) a)=0 at h
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    exact h
  rcases mid with ⟨j,jq⟩|⟨e,eq⟩
  · have ij : i≠j := fun e=>pq (Ii (ip.trans ((congrArg (Fin.castAdd (B.b+f)) e).trans jq.symm)))
    obtain ⟨k,ki,kj⟩ := chooseOne hq i j
    obtain ⟨g₀,g₁,h₀,h₁,h₀₁⟩ := chooseTwo hb d
    let D : Fin 2→Fin B.b := twoRetainedOwners g₀ g₁
    have Di := twoRetainedOwners_injective h₀₁
    have Dd a : D a≠d := Fin.cases (motive:=fun a=>D a≠d) h₀ (fun _=>h₁) a
    have rk := (B.three_tail_rank_exact count hq i j k ij (Ne.symm ki) (Ne.symm kj)).trans ha
    have row1 : V (I q)=(P.cov j).pk.val := by simp only [jq,V,Fin.addCases_left]
    have w1 : (P.cov j).pk.weight=0 := by simpa only [jq,g,Fin.addCases_left] using iz q
    have tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)) :=
      ⟨w 0,w 1,w 2,wp 0,wp 1,wp 2,fun a=>by have m:=mass a;rw [row0,row1,row2] at m;grind only⟩
    have e : (fun a : Fin 2=>V (I (perm a.succ)))=Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)) :=
      funext (fun a=>Fin.cases (motive:=fun a=>V (I (perm a.succ))=Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)) a)
        row1 (fun _=>row2) a)
    have xo target (a : ∀ t,I t≠target) :
        dot (P.cov j).pk.val (V target)=0 ∧ dot (v (B.D d)) (V target)=0 := by
      exact ⟨row1 ▸ ort target a q,row2 ▸ ort target a r⟩
    have xF a : ∀ t,I t≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
      intro t
      rcases hit t with rfl|rfl|rfl
      · rw [ip];exact cf i a
      · rw [jq];exact cf j a
      · rw [dr];exact gf d a
    have xK : ∀ t,I t≠Fin.castAdd (B.b+f) k := by
      intro t
      rcases hit t with rfl|rfl|rfl
      · rw [ip];exact covNe i k (Ne.symm ki)
      · rw [jq];exact covNe j k (Ne.symm kj)
      · rw [dr];exact Ne.symm (coverGuard k d)
    have xD a : ∀ t,I t≠Fin.natAdd B.q (Fin.castAdd f (D a)) := by
      intro t
      rcases hit t with rfl|rfl|rfl
      · rw [ip];exact coverGuard i (D a)
      · rw [jq];exact coverGuard j (D a)
      · rw [dr];exact guardNe d (D a) (Ne.symm (Dd a))
    have F a := xo _ (xF a)
    have H := xo _ xK
    have G a := xo _ (xD a)
    exact Or.inl ⟨i,j,k,ij,ki,kj,rk,d,D,Di,Dd,w0,w1,tri,e ▸ wi,
      (fun a=>by simpa only [V,Fin.addCases_right] using (F a).1),
      (fun a=>by simpa only [V,Fin.addCases_right] using (F a).2),
      (by simpa only [V,Fin.addCases_left] using H.1),(by simpa only [V,Fin.addCases_left] using H.2),
      (fun a=>by simpa only [V,Fin.addCases_left,Fin.addCases_right] using (G a).1),
      (fun a=>by simpa only [V,Fin.addCases_left,Fin.addCases_right] using (G a).2)⟩
  · have de : e≠d := fun h=>qr (Ii (eq.trans ((congrArg (fun a=>Fin.natAdd B.q (Fin.castAdd f a)) h).trans dr.symm)))
    obtain ⟨g,ge,gd⟩ := chooseOne hb e d
    obtain ⟨k,l,ki,li,kl⟩ := chooseTwo hq i
    let D : Fin 2→Fin B.b := twoRetainedOwners e d
    have Di := twoRetainedOwners_injective de
    have Dg a : D a≠g := Fin.cases (motive:=fun a=>D a≠g) (Ne.symm ge) (fun _=>Ne.symm gd) a
    have rk := (B.three_tail_rank_exact count hq i k l (Ne.symm ki) (Ne.symm li) kl).trans ha
    have row1 : V (I q)=v (B.D e) := by simp only [eq,V,Fin.addCases_right,Fin.addCases_left]
    let u (a : Fin 2) := w a.succ/w 0
    have up a : 0<u a := (dual_positive_quantities_nonzero _ _ (wp a.succ) (wp 0)).2.2.2
    have dep : (P.cov i).pk.val=(fun a=> -(coordinates (fun j=>v (B.D (D j))) u a)) := by
      funext a
      have m:=mass a
      rw [row0,row1,row2] at m
      simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero]
      change (P.cov i).pk.val a = -(u 0*v (B.D e) a+u 1*v (B.D d) a)
      have no : w 0≠0 := by have p:=wp 0;grind only
      have t := AwgnFieldToolkit.div_mul_cancel (a:=1) no
      have s := AwgnFieldToolkit.div_mul_cancel (a:=w 1) no
      have g := AwgnFieldToolkit.div_mul_cancel (a:=w 2) no
      have mul:=congrArg (fun x:R=>x*(1/w 0)) m
      dsimp only [u]
      grind only
    have xo target (a : ∀ t,I t≠target) (b : Fin 2) : dot (v (B.D (D b))) (V target)=0 :=
      Fin.cases (motive:=fun b=>dot (v (B.D (D b))) (V target)=0)
        (row1 ▸ ort target a q) (fun _=>row2 ▸ ort target a r) b
    have xF a : ∀ t,I t≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
      intro t
      rcases hit t with rfl|rfl|rfl
      · rw [ip];exact cf i a
      · rw [eq];exact gf e a
      · rw [dr];exact gf d a
    have xK (a : Fin B.q) (ni : a≠i) : ∀ t,I t≠Fin.castAdd (B.b+f) a := by
      intro t
      rcases hit t with rfl|rfl|rfl
      · rw [ip];exact covNe i a (Ne.symm ni)
      · rw [eq];exact Ne.symm (coverGuard a e)
      · rw [dr];exact Ne.symm (coverGuard a d)
    have xG : ∀ t,I t≠Fin.natAdd B.q (Fin.castAdd f g) := by
      intro t
      rcases hit t with rfl|rfl|rfl
      · rw [ip];exact coverGuard i g
      · rw [eq];exact guardNe e g (Ne.symm ge)
      · rw [dr];exact guardNe d g (Ne.symm gd)
    exact Or.inr ⟨i,k,l,ki,li,kl,by omega,D,g,Di,Dg,w0,u,up,dep,
      (fun a=>by simpa only [V,Fin.addCases_left] using xo _ (xK k ki) a),
      (fun a=>by simpa only [V,Fin.addCases_left] using xo _ (xK l li) a),
      (fun a b=>by simpa only [V,Fin.addCases_right] using xo _ (xF b) a),
      (fun a=>by simpa only [V,Fin.addCases_left,Fin.addCases_right] using xo _ xG a)⟩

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
