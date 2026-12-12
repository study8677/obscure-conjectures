import AWGNFourteenthOneGuardTwoRetainedSecondary
import AWGNPhysicalHistoryTwoPairsGuardTerminal
import AWGNCenteredCoverCastSites

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_secondary_full_tetra_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (xz : X.weight=0)
    (zj : (P.cov j).pk.weight=0) (zk : (P.cov k).pk.weight=0)
    (r : Fin 3→R) (rp : ∀ a,0<r a)
    (bal : coordinates (Fin.addCases (m:=2) (n:=1)
      (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)) (fun _=>v (B.D l))) r=(fun a=> -(X.val a)))
    (ind : CoordinateIndependent (Fin.addCases (m:=2) (n:=1)
      (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)) (fun _=>v (B.D l))))
    (fyj : ∀ a,dot (P.cov j).pk.val (y a)=0) (fyk : ∀ a,dot (P.cov k).pk.val (y a)=0)
    (gy : ∀ a,dot (v (B.D l)) (y a)=0) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro T U E Q qi qw qy qj qk qg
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
  have ca a u l : C a u≠B.activatesOneSites i d l :=
    Fin.cases (motive:=fun a=>C a u≠B.activatesOneSites i d l)
      (L.jdis _ _) (fun _=>kd _ _) a
  have ci a : Function.Injective (C a) := by
    intro u w h
    exact Fin.ext (congrArg (fun u : Fin (B.k (I a)+1)=>u.val) (B.ai (I a) h))
  have gl a : B.D l≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>B.D l≠B.activatesOneSites i d a)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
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
  have eqL : B.k i+1+2=(B.k i+1)+(B.k j+B.k k) := by omega
  let E' := joinVectors E S
  have eqE a : E' a=Q (Fin.cast eqL a) := by
    refine Fin.addCases (motive:=fun a=> E' a=Q (Fin.cast eqL a)) ?_ ?_ a
    · intro a
      rw [show Fin.cast eqL (Fin.castAdd 2 a)=Fin.castAdd (B.k j+B.k k) a from Fin.ext rfl]
      simp only [E',Q,joinVectors,Fin.addCases_left]
    · intro a
      rw [show Fin.cast eqL (Fin.natAdd (B.k i+1) a)=Fin.natAdd (B.k i+1) (Fin.cast szT a) from Fin.ext rfl]
      simpa only [E',Q,joinVectors,Fin.addCases_right] using eqT a
  have Ei : CoordinateIndependent E' := by
    have h : E'=(fun a=>Q (Fin.cast eqL a)) := funext eqE
    rw [h]
    exact independent_rows_cast eqL Q qi
  let J : Fin 3→Fin (n+7)→R := Fin.addCases (m:=2) (n:=1) (fun a=>(p a).val) (fun _=>v (B.D l))
  have je : J=Fin.addCases (m:=2) (n:=1) D (fun _=>v (B.D l)) := by
    simp only [J,eq]
  let M := joinVectors J E'
  have Mi : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _
    (je.symm ▸ ind) Ei (fun a b=>by
      rw [eqE,dot_comm]
      exact Fin.addCases (m:=2) (n:=1) (motive:=fun a=>dot (Q (Fin.cast eqL b)) (J a)=0)
        (fun a=>by
          simp only [J,Fin.addCases_left,eq]
          exact Fin.cases (motive:=fun a=>dot (Q (Fin.cast eqL b)) (D a)=0) (qj _) (fun _=>qk _) a)
        (fun _=>by simpa only [J,Fin.addCases_right] using qg (Fin.cast eqL b)) a)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have gW a : dot (P.W0 a) (v (B.D l))=0 := geo.2.1 _ (B.dm l) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm l)) a
  have jW u a : dot (P.W0 u) (J a)=0 :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun a=>dot (P.W0 u) (J a)=0)
      (fun a=>by simpa only [J,Fin.addCases_left] using (p a).Wval u)
      (fun _=>by simpa only [J,Fin.addCases_right] using gW u) a
  have jY a u : dot (J a) (y u)=0 :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun a=>dot (J a) (y u)=0)
      (fun a=>by
        simp only [J,Fin.addCases_left,eq]
        exact Fin.cases (motive:=fun a=>dot (D a) (y u)=0) (fyj _) (fun _=>fyk _) a)
      (fun _=>by simpa only [J,Fin.addCases_right] using gy u) a
  have Mw u a : dot (P.W0 u) (M a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (M a)=0)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_left] using jW u a)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right,eqE] using qw u (Fin.cast eqL a)) a
  have My a u : dot (M a) (y u)=0 :=
    Fin.addCases (motive:=fun a=>dot (M a) (y u)=0)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_left] using jY a u)
      (fun a=>by simpa only [M,joinVectors,Fin.addCases_right,eqE] using qy (Fin.cast eqL a) u) a
  have jbal : coordinates J r=(fun a=> -(X.val a)) := by rw [je];exact bal
  exact physical_history_two_pairs_guard_terminal_seven L.stage σ ss X xz L.mem L.inj
    C (fun a u=>B.am (I a) _) ci ca (fun a b ne u w=>B.dis (I a) (I b) (fun d=>ne (iI d)) _ _) p rates pz
    (B.D l) (B.dm l) gl (fun a u=>B.da l (I a) _) (B.dz l) r rp jbal
    B.F B.fm L.fdis (fun a b u=>B.fa a (I b) _) (fun a=>Ne.symm (B.df l a)) y yl (by omega)
    Mi Mw My P.WL K0 sp P.iw P.iv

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
