import AWGNFourteenthRankFourMixedThenHistoryTriangleRetained
import AWGNFinitePositiveCircuitReindex
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot CoordinateIndependent finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_history_triangle_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (d : Fin B.b) (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (ni : ∀ a,I a≠i)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (opp : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (J : Fin 3→Fin 4) (Ji : Function.Injective J) (t : Fin 3) (ht : J t=0)
    (c : Fin 3→R) (cp : ∀ a,0<c a) :
    let p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin 4→Fin (n+7)→R)
    let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin 4→R)
    (∀ a,g (J a)=0) → coordinates (fun a=>p (J a)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun a=>p (J (omitFamilyIndex j a)))) →
    (∀ j,(∀ a,J a≠j)→∀ a,dot (p (J a)) (p j)=0) →
    (∀ j a,dot (p (J a)) (y j)=0) →
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  intro p g wz bal bi ext fy
  classical
  let rem := omitFamilyIndex t
  have neq a : J (rem a)≠0 := fun e=>(omitFamilyIndex_not t a) (Ji (e.trans ht.symm))
  have suc a : ∃ b : Fin 3,J (rem a)=b.succ :=
    Fin.cases (motive:=fun b=>b≠0→∃ k : Fin 3,b=k.succ)
      (fun h=>False.elim (h rfl)) (fun b _=>⟨b,rfl⟩) (J (rem a)) (neq a)
  let k a := Classical.choose (suc a)
  have ke a : J (rem a)=(k a).succ := Classical.choose_spec (suc a)
  have ki : Function.Injective k := fun a b e=>omitFamilyIndex_inj t (Ji
    ((ke a).trans ((congrArg Fin.succ e).trans (ke b).symm)))
  let perm : Fin 3→Fin 3 := Fin.cases t rem
  have permI : Function.Injective perm := by
    intro a b eq
    revert b
    refine Fin.cases (motive:=fun a=>∀ b,perm a=perm b→a=b) ?_ ?_ a
    · intro b
      exact Fin.cases (motive:=fun b=>perm 0=perm b→0=b) (fun _=>rfl)
        (fun b h=>False.elim ((omitFamilyIndex_not t b) h.symm)) b
    · intro a b
      exact Fin.cases (motive:=fun b=>perm a.succ=perm b→a.succ=b)
        (fun h=>False.elim ((omitFamilyIndex_not t a) h))
        (fun b h=>congrArg Fin.succ (omitFamilyIndex_inj t h)) b
  obtain ⟨c',hp,hz,hi⟩ := positive_circuit_reindex (fun a=>p (J a)) c cp bal bi perm permI
  let V : Fin 3→Fin (n+7)→R := Fin.cases X.val
    (Fin.cases (P.cov (I (k 0))).pk.val (fun _ : Fin 1=>(P.cov (I (k 1))).pk.val))
  have row a : p (J (perm a))=V a := by
    refine Fin.cases (motive:=fun a=>p (J (perm a))=V a) ?_ ?_ a
    · change p (J t)=X.val
      rw [ht]
      rfl
    · intro a
      change p (J (rem a))=V a.succ
      rw [ke]
      rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl <;> rfl
  have cb : coordinates V c'=(fun _=>0) := (funext row) ▸ hz
  let C : Fin 2→Fin (n+7)→R := Fin.cases (P.cov (I (k 0))).pk.val (fun _ : Fin 1=>(P.cov (I (k 1))).pk.val)
  let w : Fin 2→R := fun a=>c' a.succ/c' 0
  have wp a : 0<w a := (dual_positive_quantities_nonzero _ _ (hp a.succ) (hp 0)).2.2.2
  have rel : coordinates C w=(fun b=> -(X.val b)) := by
    funext b
    have z := congrFun cb b
    rw [awgn_coordinates_three] at z
    change c' 0*X.val b+c' 1*C 0 b+c' 2*C 1 b=0 at z
    have hn := awgn_normalize_quad (c' 0) (c' 1) (c' 2) 0 (X.val b) (C 0 b) (C 1 b) 0 (hp 0)
      (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using z)
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (c' 1/c' 0)*C 0 b+(c' 2/c' 0)*C 1 b= -(X.val b)
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at hn
    grind only
  have CI : CoordinateIndependent C := by
    have e : (fun a : Fin 2=>p (J (perm a.succ)))=C := funext (fun a=>row a.succ)
    exact e ▸ hi
  have xz : X.weight=0 := by simpa only [ht,g,Fin.cases_zero] using wz t
  have kz a : (P.cov (I (k a))).pk.weight=0 := by simpa only [ke,g,Fin.cases_succ] using wz (rem a)
  have kl : k 0≠k 1 := fun e=>(by decide : (0:Fin 2)≠1) (ki e)
  have find : ∀ p q : Fin 3,∃ r,r≠p∧r≠q := by decide
  obtain ⟨r,rk,rl⟩ := find (k 0) (k 1)
  have oc a : J a≠r.succ := by
    rcases omitFamilyIndex_covers t a with h|⟨b,h⟩
    · have h' : a=t := by first | exact h | exact h.symm
      rw [h',ht]
      intro e; have z := congrArg Fin.val e; simp at z
    · have h' : a=rem b := by first | exact h | exact h.symm
      rw [h',ke]
      intro e
      have e' : k b=r := Fin.ext (Nat.succ.inj (congrArg Fin.val e))
      rcases (by decide : ∀ b : Fin 2,b=0∨b=1) b with rfl|rfl
      · exact rk e'.symm
      · exact rl e'.symm
  have yf a b : dot (P.cov (I (k a))).pk.val (y b)=0 := by simpa only [ke,p,Fin.cases_succ] using fy b (rem a)
  have rr a : dot (P.cov (I (k a))).pk.val (P.cov (I r)).pk.val=0 :=
    by simpa only [ke,p,Fin.cases_succ] using ext r.succ oc (rem a)
  have rank := (B.four_tail_rank_exact hq count i (I (k 0)) (I (k 1)) (I r)
    (Ne.symm (ni _)) (Ne.symm (ni _)) (Ne.symm (ni _))
    (fun h=>kl (Ii h)) (fun h=>rk (Ii h.symm)) (fun h=>rl (Ii h.symm))).trans ha
  exact B.rank_four_mixed_then_history_triangle_retained i j (I (k 0)) (I (k 1)) (I r)
    (ni _) (ni _) (ni _) (fun h=>kl (Ii h)) (fun h=>rk (Ii h)) (fun h=>rl (Ii h))
    d P K0 sp y yl rank H σ ss X iz u up opp xz (kz 0) (kz 1) w wp rel CI (yf 0) (yf 1) (rr 0) (rr 1)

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
