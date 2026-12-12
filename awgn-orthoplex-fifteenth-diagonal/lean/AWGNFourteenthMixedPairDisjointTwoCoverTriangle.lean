import AWGNFourteenthRankThreeInitialMixedPairNormalizeSecondary
import AWGNFourteenthRankThreeInitialTwoCoversOneGuardComplete
import AWGNMixedSecondaryTriangleCoefficients

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_pair_disjoint_two_cover_triangle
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
    (σ : Nat→Nat) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (j : Fin 2) :
    let M := (Fin.cases X.val (fun j=>(P.cov (twoRetainedOwners k l j)).pk.val) : Fin 3→Fin (n+7)→R)
    let g := (Fin.cases X.weight (fun j=>(P.cov (twoRetainedOwners k l j)).pk.weight) : Fin 3→R)
    let D := fun a=>v (B.D (G a))
    mixedSecondaryTrianglePacket M D g y (mixedSecondaryTriangleLabels 1 2 (Fin.natAdd 3 j)) →
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) := by
  intro M g D pk
  let A : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin (n+7)→R) M D
  let T := mixedSecondaryTriangleLabels 1 2 (Fin.natAdd 3 j)
  obtain ⟨c,cp,cz,dep,ind,ort,yt⟩ := pk
  change coordinates (fun a=>A (T a)) c=(fun _=>0) at dep
  change CoordinateIndependent (fun a : Fin 2=>A (T a.succ)) at ind
  change (∀ j,(∀ a,T a≠j)→∀ a,dot (A (T a)) (A j)=0) at ort
  change (∀ j a,dot (A (T a)) (y j)=0) at yt
  have at0 : A (T 0)=(P.cov k).pk.val := rfl
  have at1 : A (T 1)=(P.cov l).pk.val := rfl
  have at2 : A (T 2)=D j := by change A (Fin.natAdd 3 j)=D j; simp only [A,Fin.addCases_right]
  have kz : (P.cov k).pk.weight=0 := cz 0
  have lz : (P.cov l).pk.weight=0 := cz 1
  obtain ⟨r,u',rp,up',rel⟩ := positive_triangle_coefficients (fun a=>A (T a)) c cp dep
  have tri : PositiveTripleCancellation (P.cov k).pk.val (P.cov l).pk.val (D j) :=
    ⟨1,r,u',by grind only,rp,up',fun a=>by have h := rel a; rw [at0,at1,at2] at h; grind only⟩
  have ind' : CoordinateIndependent (Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>D j)) := by
    have e : (fun a : Fin 2=>A (T a.succ))=Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>D j) :=
      funext (fun a=>Fin.cases (motive:=fun a=>A (T a.succ)=Fin.cases (P.cov l).pk.val (fun _ : Fin 1=>D j) a)
        at1 (fun a=>by have h : a=0 := Subsingleton.elim _ _; subst a; exact at2) a)
    rwa [←e]
  obtain ⟨j',nj⟩ := (by decide : ∀ j : Fin 2,∃ j',j'≠j) j
  let F : Fin 2→Fin B.b := twoRetainedOwners d (G j')
  have Fi := twoRetainedOwners_injective (Ne.symm (gd j'))
  have fj a : F a≠G j := Fin.cases (motive:=fun a=>F a≠G j) (Ne.symm (gd j)) (fun _=>fun h=>nj (Gi h)) a
  have yl' a : dot (P.cov l).pk.val (y a)=0 := by simpa only [at1] using yt a 1
  have yg a : dot (D j) (y a)=0 := by simpa only [at2] using yt a 2
  have out a : T a≠Fin.natAdd 3 j' := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change 1=3+j'.val at e;omega
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change 2=3+j'.val at e;omega
    · intro h;have e:=congrArg (fun a : Fin 5=>a.val) h;change 3+j.val=3+j'.val at e
      exact nj (Fin.ext (by omega))
  have ol : dot (P.cov l).pk.val (D j')=0 := by
    simpa only [at1,A,Fin.addCases_right] using ort _ out 1
  have og : dot (D j) (D j')=0 := by
    simpa only [at2,A,Fin.addCases_right] using ort _ out 2
  obtain ⟨L⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) d P iz u up ab K0 sp y yl
  have ld : dot (P.cov l).pk.val (v (B.D d))=0 := (dot_comm _ _).trans (by
    have e := L.pJ (Fin.natAdd (B.k i) (0:Fin 1))
    simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using e)
  have dG : dot (D j) (v (B.D d))=0 := (dot_comm _ _).trans (dg j)
  have lin (x : Fin (n+7)→R) (xd : dot x (v (B.D d))=0) :
      dot x (P.cov i).pk.val=0 := by
    have h := funext (fun t=>awgn_add_eq_zero_negative _ _ (ab t))
    have e : (fun t=> -(u*v (B.D d) t)) = (fun t=> (-u)*v (B.D d) t) := funext (fun t=>by grind only)
    have c := congrArg (dot x) (h.trans e)
    rwa [dot_scale_right_real,xd,AwgnFieldToolkit.mul_zero] at c
  exact B.rank_three_initial_two_covers_one_guard_complete P k l i kl (Ne.symm ki) (Ne.symm li)
    (G j) F Fi fj kz lz tri ind' (by omega) K0 sp y yl yl' yg (lin _ ld) (lin _ dG)
    (fun a=>Fin.cases (motive:=fun a=>dot (P.cov l).pk.val (v (B.D (F a)))=0) ld (fun _=>ol) a)
    (fun a=>Fin.cases (motive:=fun a=>dot (D j) (v (B.D (F a)))=0) dG (fun _=>og) a)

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
