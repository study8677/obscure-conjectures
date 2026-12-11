import AWGNFourteenthRankThreeInitialMixedPairNormalizeSecondary
import AWGNFourteenthRankThreeMixedThenHeadCoverGuardLineCloses
import AWGNMixedSecondaryTriangleCoefficients

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_pair_historical_cover_guard_triangle
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ j a,RealConverges (fun t=>Z t (B.F j) a) (y j a))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0)
    (H : LowOneGuardInitialActivationSevenResidual B i k d P y)
    (σ : Nat→Nat) (ss : AwgnBisection.StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (a : Fin 3) (a0 : a≠0) (j : Fin 2) :
    let M := (Fin.cases X.val (fun j=>(P.cov (twoRetainedOwners k l j)).pk.val) : Fin 3→Fin (n+7)→R)
    let g := (Fin.cases X.weight (fun j=>(P.cov (twoRetainedOwners k l j)).pk.weight) : Fin 3→R)
    let D := fun a=>v (B.D (G a))
    mixedSecondaryTrianglePacket M D g y (mixedSecondaryTriangleLabels 0 (Fin.castAdd 2 a) (Fin.natAdd 3 j)) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro M g D pk
  let A : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin (n+7)→R) M D
  let T := mixedSecondaryTriangleLabels 0 (Fin.castAdd 2 a) (Fin.natAdd 3 j)
  obtain ⟨c,cp,cz,dep,ind,ort,yt⟩ := pk
  change coordinates (fun a=>A (T a)) c=(fun _=>0) at dep
  change CoordinateIndependent (fun a : Fin 2=>A (T a.succ)) at ind
  change (∀ j,(∀ a,T a≠j)→∀ a,dot (A (T a)) (A j)=0) at ort
  change (∀ j a,dot (A (T a)) (y j)=0) at yt
  have at0 : A (T 0)=X.val := rfl
  have at1 : A (T 1)=M a := by
    change A (Fin.castAdd 2 a)=M a
    simp only [A,Fin.addCases_left]
  have at2 : A (T 2)=D j := by change A (Fin.natAdd 3 j)=D j; simp only [A,Fin.addCases_right]
  have xz : X.weight=0 := cz 0
  have az : g a=0 := by
    have h := cz 1
    change (Fin.addCases (motive:=fun _ : Fin (3+2)=>R) g (fun _ : Fin 2=>0)) (Fin.castAdd 2 a)=0 at h
    simpa only [Fin.addCases_left] using h
  obtain ⟨r,u',rp,up',rel'⟩ := positive_triangle_coefficients (fun a=>A (T a)) c cp dep
  have rel t : X.val t+r*M a t+u'*D j t=0 := by simpa only [at0,at1,at2] using rel' t
  have ind' : CoordinateIndependent (Fin.cases (M a) (fun _ : Fin 1=>D j)) := by
    have e : (fun b : Fin 2=>A (T b.succ))=Fin.cases (M a) (fun _ : Fin 1=>D j) :=
      funext (fun b=>Fin.cases (motive:=fun b=>A (T b.succ)=Fin.cases (M a) (fun _ : Fin 1=>D j) b)
        at1 (fun b=>by have h : b=0 := Subsingleton.elim _ _; subst b; exact at2) b)
    rwa [←e]
  obtain ⟨j',nj⟩ := (by decide : ∀ j : Fin 2,∃ j',j'≠j) j
  have out b : T b≠Fin.natAdd 3 j' := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) b with rfl|rfl|rfl
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change 0=3+j'.val at e;omega
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change a.val=3+j'.val at e;have z:=a.isLt;omega
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change 3+j.val=3+j'.val at e
      exact nj (Fin.ext (by omega))
  have ol : dot (M a) (D j')=0 := by simpa only [at1,A,Fin.addCases_right] using ort _ out 1
  have og : dot (D j) (D j')=0 := by simpa only [at2,A,Fin.addCases_right] using ort _ out 2
  have ym b : dot (M a) (y b)=0 := by simpa only [at1] using yt b 1
  have yg b : dot (D j) (y b)=0 := by simpa only [at2] using yt b 2
  have sep (b : Fin 3) (b0 : b≠0) (ba : b≠a) t : T t≠Fin.castAdd 2 b := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) t with rfl|rfl|rfl
    · intro h;exact b0 (Fin.ext (congrArg (fun a : Fin 5=>a.val) h.symm))
    · intro h;exact ba (Fin.ext (congrArg (fun a : Fin 5=>a.val) h.symm))
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change 3+j.val=b.val at e;have z:=b.isLt;omega
  have cm b (b0 : b≠0) (ba : b≠a) : dot (M a) (M b)=0 := by
    simpa only [at1,A,Fin.addCases_left] using ort _ (sep b b0 ba) 1
  have cg b (b0 : b≠0) (ba : b≠a) : dot (D j) (M b)=0 := by
    simpa only [at2,A,Fin.addCases_left] using ort _ (sep b b0 ba) 2
  have ng : G j'≠G j := fun h=>nj (Gi h)
  rcases (by decide : ∀ a : Fin 3,a≠0→a=1∨a=2) a a0 with rfl|rfl
  · exact B.rank_three_mixed_then_head_cover_guard_line_closes i k k l ki li kl d (G j) (G j')
      (gd j) (gd j') ng P K0 sp y yl rank H σ ss X xz az r u' rp up' rel ind' iz u up ab (dg j) (dg j')
      (cm 2 (by decide) (by decide)) (cg 2 (by decide) (by decide)) ol og ym yg
  · exact B.rank_three_mixed_then_head_cover_guard_line_closes i k l k li ki (Ne.symm kl) d (G j) (G j')
      (gd j) (gd j') ng P K0 sp y yl (by omega) H σ ss X xz az r u' rp up' rel ind' iz u up ab (dg j) (dg j')
      (cm 1 (by decide) (by decide)) (cg 1 (by decide) (by decide)) ol og ym yg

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
