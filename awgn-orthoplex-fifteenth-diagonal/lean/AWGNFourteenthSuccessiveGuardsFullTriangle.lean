import AWGNFourteenthBothGuardsSecondaryPlane
import AWGNPhysicalHistoryTwoCenteredPairsTerminal
import AWGNCenteredCoverCastSites

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.successive_guards_full_triangle {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (j k : Fin B.q) (jk : j≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e=3) (hj : B.k j=1) (hk : B.k k=1)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ u l,B.A k u≠A l)
    (fd : ∀ u l,B.F u≠A l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0)
    (zj : (P.cov j).pk.weight=0) (zk : (P.cov k).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ a,0<c a)
    (bal : coordinates (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))) c=(fun _=>0))
    (ind : CoordinateIndependent (fun a : Fin 2=>Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val) a))
    (fyj : ∀ a,dot (P.cov j).pk.val (y a)=0) (fyk : ∀ a,dot (P.cov k).pk.val (y a)=0) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro T U Q qi qw qy qj qk
  let I : Fin 2→Fin B.q := Fin.cases j (fun _=>k)
  have iI : Function.Injective I := by
    intro a b he
    have H (u : Fin 2) : u=0 ∨ u=1 := (by decide : ∀ a : Fin 2,a=0 ∨ a=1) u
    rcases H a with rfl|rfl <;> rcases H b with rfl|rfl
    · rfl
    · exact (jk he).elim
    · exact (jk he.symm).elim
    · rfl
  let sz a : B.k (I a)+1=2 := Fin.cases (motive:=fun a=>B.k (I a)+1=2)
    (congrArg (·+1) hj) (fun _=>congrArg (·+1) hk) a
  let C (a : Fin 2) (u : Fin 2) := B.A (I a) (Fin.cast (sz a).symm u)
  let p a := (P.cov (I a)).pk.castSites (sz a)
  let D : Fin 2→Fin (n+7)→R := Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)
  have eq a : (p a).val=D a := by
    rw [show (p a).val=(P.cov (I a)).pk.val from (P.cov (I a)).pk.castSites_val (sz a)]
    exact Fin.cases (motive:=fun a=>(P.cov (I a)).pk.val=D a) rfl (fun _=>rfl) a
  have z a : (P.cov (I a)).pk.weight=0 :=
    Fin.cases (motive:=fun a=>(P.cov (I a)).pk.weight=0) zj (fun _=>zk) a
  have pz a : (p a).weight=0 := ((P.cov (I a)).pk.castSites_weight (sz a)).trans (z a)
  have pc : ∀ a,Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o (fun D=>D∈base) (C a) s K P.H P.Q P.S P.G P.frame v (p a)) := by
    intro a
    obtain ⟨rate⟩ := (P.cov (I a)).centered P.WL P.frame (B.am (I a)) (z a) (B.lp (I a)) (B.lm (I a)) (B.lz (I a)) (fun u t=>P.iv _ (B.am (I a) u) t)
    exact ⟨rate.castSites (sz a)⟩
  let rates a := Classical.choice (pc a)
  have ca a u l : C a u≠A l :=
    Fin.cases (motive:=fun a=>C a u≠A l) (jd _ _) (fun _=>kd _ _) a
  have ci a : Function.Injective (C a) := by
    intro u w d
    exact Fin.ext (congrArg (fun u : Fin (B.k (I a)+1)=>u.val) (B.ai (I a) d))
  let r (a : Fin 2) := c a.succ/c 0
  have rp a : 0<r a := (dual_positive_quantities_nonzero _ _ (cp a.succ) (cp 0)).2.2.2
  have op : coordinates (fun a=>(p a).val) r=(fun a=> -(X.val a)) := by
    funext a
    have h := congrFun bal a
    rw [awgn_coordinates_three] at h
    change c 0*X.val a+c 1*D 0 a+c 2*D 1 a=0 at h
    have hr := awgn_normalize_quad (c 0) (c 1) (c 2) 0 (X.val a) (D 0 a) (D 1 a) 0 (cp 0)
      (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using h)
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,eq]
    change (c 1/c 0)*D 0 a+(c 2/c 0)*D 1 a= -(X.val a)
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at hr
    grind only
  let S := fun a : Fin 2=>v (C a 1)
  have szT : 2=B.k j+B.k k := by omega
  have eqT a : S a=joinVectors T U (Fin.cast szT a) := by
    have H : a=0 ∨ a=1 := (by decide : ∀ a : Fin 2,a=0 ∨ a=1) a
    rcases H with rfl|rfl
    · let x : Fin (B.k j) := ⟨0,B.kpos j⟩
      rw [show Fin.cast szT (0:Fin 2)=Fin.castAdd (B.k k) x from Fin.ext rfl]
      simp only [joinVectors,Fin.addCases_left,T,S,C,I,Fin.cases_zero]
      rfl
    · let x : Fin (B.k k) := ⟨0,B.kpos k⟩
      rw [show Fin.cast szT (1:Fin 2)=Fin.natAdd (B.k j) x from Fin.ext (by simp [x,hj])]
      simp only [joinVectors,Fin.addCases_right,U,S,C,I]
      rfl
  have eqL : e+2=(e)+(B.k j+B.k k) := by omega
  let E' := joinVectors E S
  have eqE a : E' a=Q (Fin.cast eqL a) := by
    refine Fin.addCases (motive:=fun a=> E' a=Q (Fin.cast eqL a)) ?_ ?_ a
    · intro a
      rw [show Fin.cast eqL (Fin.castAdd 2 a)=Fin.castAdd (B.k j+B.k k) a from Fin.ext rfl]
      simp only [E',Q,joinVectors,Fin.addCases_left]
    · intro a
      rw [show Fin.cast eqL (Fin.natAdd (e) a)=Fin.natAdd (e) (Fin.cast szT a) from Fin.ext rfl]
      simpa only [E',Q,joinVectors,Fin.addCases_right] using eqT a
  have Ei : CoordinateIndependent E' := by
    have h : E'=(fun a=>Q (Fin.cast eqL a)) := funext eqE
    rw [h]
    exact independent_rows_cast eqL Q qi
  let M := joinVectors (fun a=>(p a).val) E'
  have Mi : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _
    (by simpa only [eq] using ind) Ei (fun a b=>by
      rw [eq,eqE,dot_comm]
      exact Fin.cases (motive:=fun a=>dot (Q (Fin.cast eqL b)) (D a)=0) (qj _) (fun _=>qk _) a)
  have Mw u a : dot (P.W0 u) (M a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (M a)=0)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_left] using (p a).Wval u)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right,eqE] using qw u (Fin.cast eqL a)) a
  have My a u : dot (M a) (y u)=0 :=
    Fin.addCases (motive:=fun a=>dot (M a) (y u)=0)
      (fun a=>by
        simp only [M,joinVectors,Fin.addCases_left,eq]
        exact Fin.cases (motive:=fun a=>dot (D a) (y u)=0) (fyj _) (fun _=>fyk _) a)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right,eqE] using qy (Fin.cast eqL a) u) a
  exact physical_history_two_centered_pairs_terminal_seven L σ ss X xz
    ag ai C (fun a u=>B.am (I a) _) ci ca
    (fun a b ne u w=>B.dis (I a) (I b) (fun d=>ne (iI d)) _ _) p rates pz r rp op
    B.F B.fm fd (fun a b u=>B.fa a (I b) _) y yl (by omega) Mi Mw My P.WL K0 sp P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
