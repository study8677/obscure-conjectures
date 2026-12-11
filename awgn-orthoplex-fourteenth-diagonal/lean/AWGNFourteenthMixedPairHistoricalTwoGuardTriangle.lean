import AWGNFourteenthRankThreeInitialMixedPairNormalizeSecondary
import AWGNFourteenthRankThreeMixedThenHeadTwoGuardsLineCloses
import AWGNMixedSecondaryTriangleCoefficients

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_pair_historical_two_guard_triangle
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
    (σ : Nat→Nat) (ss : AwgnBisection.StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ) :
    let M := (Fin.cases X.val (fun j=>(P.cov (twoRetainedOwners k l j)).pk.val) : Fin 3→Fin (n+7)→R)
    let g := (Fin.cases X.weight (fun j=>(P.cov (twoRetainedOwners k l j)).pk.weight) : Fin 3→R)
    let D := fun a=>v (B.D (G a))
    mixedSecondaryTrianglePacket M D g y (mixedSecondaryTriangleLabels 0 3 4) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro M g D pk
  let A : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin (n+7)→R) M D
  let T := mixedSecondaryTriangleLabels 0 3 4
  obtain ⟨c,cp,cz,dep,_ind,ort,yt⟩ := pk
  change coordinates (fun j=>A (T j)) c=(fun _=>0) at dep
  change (∀ j,(∀ a,T a≠j)→∀ a,dot (A (T a)) (A j)=0) at ort
  change (∀ j a,dot (A (T a)) (y j)=0) at yt
  have at0 : A (T 0)=X.val := rfl
  have atG (a : Fin 2) : A (T a.succ)=D a := by
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl <;> rfl
  have gy a b : dot (D a) (y b)=0 := by simpa only [atG] using yt b a.succ
  have sep (j : Fin 3) (ne : j≠0) a : T a≠Fin.castAdd 2 j := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · intro e;exact ne (Fin.ext (congrArg (fun a : Fin 5=>a.val) e.symm))
    · intro e;have h := congrArg (fun a : Fin 5=>a.val) e;change 3=j.val at h;have jh:=j.isLt;omega
    · intro e;have h := congrArg (fun a : Fin 5=>a.val) e;change 4=j.val at h;have jh:=j.isLt;omega
  have gm (j : Fin 3) (ne : j≠0) a : dot (D a) (M j)=0 := by
    simpa only [atG,A,Fin.addCases_left] using ort (Fin.castAdd 2 j) (sep j ne) a.succ
  have zg : X.weight=0 := by
    have h:=cz 0
    change (Fin.addCases (motive:=fun _ : Fin (3+2)=>R) g (fun _ : Fin 2=>0)) (Fin.castAdd 2 (0:Fin 3))=0 at h
    simpa only [Fin.addCases_left,g,Fin.cases_zero] using h
  obtain ⟨r,s',rp,sp',rel⟩ := positive_triangle_coefficients (fun j=>A (T j)) c cp dep
  let b : Fin 2→R := Fin.cases r (fun _=>s')
  have bp a : 0<b a := Fin.cases (motive:=fun a=>0<b a) rp (fun _=>sp') a
  have ce : X.val=(fun a=> -(coordinates D b a)) := by
    funext a
    have h := rel a
    rw [at0,← show A (T (0:Fin 2).succ)=A (T 1) from rfl,
      ← show A (T (1:Fin 2).succ)=A (T 2) from rfl,atG,atG] at h
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change X.val a= -(r*D 0 a+s'*D 1 a)
    grind only
  exact B.rank_three_mixed_then_head_two_guards_line_closes i k k l ki li kl d G Gi gd P K0 sp y yl
    rank H σ ss X zg b bp ce iz u up ab dg (gm 1 (by decide)) (gm 2 (by decide)) gy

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
