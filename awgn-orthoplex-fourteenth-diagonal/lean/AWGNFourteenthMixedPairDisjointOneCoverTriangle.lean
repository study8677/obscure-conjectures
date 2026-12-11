import AWGNFourteenthRankThreeInitialMixedPairNormalizeSecondary
import AWGNFourteenthRankThreeDisjointTriangleAndMixedPairRetainedComplete
import AWGNMixedSecondaryTriangleCoefficients

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_pair_disjoint_one_cover_triangle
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
    (t : Fin 3) (t0 : t≠0) :
    let M := (Fin.cases X.val (fun j=>(P.cov (twoRetainedOwners k l j)).pk.val) : Fin 3→Fin (n+7)→R)
    let g := (Fin.cases X.weight (fun j=>(P.cov (twoRetainedOwners k l j)).pk.weight) : Fin 3→R)
    let D := fun a=>v (B.D (G a))
    mixedSecondaryTrianglePacket M D g y (mixedSecondaryTriangleLabels (Fin.castAdd 2 t) 3 4) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro M g D pk
  let A : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin (n+7)→R) M D
  let T := mixedSecondaryTriangleLabels (Fin.castAdd 2 t) 3 4
  obtain ⟨c,cp,cz,dep,_ind,ort,yt⟩ := pk
  change coordinates (fun j=>A (T j)) c=(fun _=>0) at dep
  change (∀ j,(∀ a,T a≠j)→∀ a,dot (A (T a)) (A j)=0) at ort
  change (∀ j a,dot (A (T a)) (y j)=0) at yt
  have at0 : A (T 0)=M t := by simp only [A,T,Fin.cases_zero,Fin.addCases_left]
  have atG (a : Fin 2) : A (T a.succ)=D a := by
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl <;> rfl
  have gy a b : dot (D a) (y b)=0 := by simpa only [atG] using yt b a.succ
  have sep (j : Fin 3) (ne : j≠t) a : T a≠Fin.castAdd 2 j := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · intro e;exact ne (Fin.ext (congrArg (fun a : Fin 5=>a.val) e.symm))
    · intro e;have h := congrArg (fun a : Fin 5=>a.val) e;change 3=j.val at h;have jh:=j.isLt;omega
    · intro e;have h := congrArg (fun a : Fin 5=>a.val) e;change 4=j.val at h;have jh:=j.isLt;omega
  have gm (j : Fin 3) (ne : j≠t) a : dot (D a) (M j)=0 := by
    simpa only [atG,A,Fin.addCases_left] using ort (Fin.castAdd 2 j) (sep j ne) a.succ
  have zg : g t=0 := by
    have h:=cz 0
    change (Fin.addCases (motive:=fun _ : Fin (3+2)=>R) g (fun _ : Fin 2=>0)) (Fin.castAdd 2 t)=0 at h
    simpa only [Fin.addCases_left] using h
  obtain ⟨r,s',rp,sp',rel⟩ := positive_triangle_coefficients (fun j=>A (T j)) c cp dep
  let b : Fin 2→R := Fin.cases r (fun _=>s')
  have bp a : 0<b a := Fin.cases (motive:=fun a=>0<b a) rp (fun _=>sp') a
  have ce : M t=(fun a=> -(coordinates D b a)) := by
    funext a
    have h := rel a
    rw [at0,← show A (T (0:Fin 2).succ)=A (T 1) from rfl,
      ← show A (T (1:Fin 2).succ)=A (T 2) from rfl,atG,atG] at h
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change M t a= -(r*D 0 a+s'*D 1 a)
    grind only
  have gi a : dot (D a) (P.cov i).pk.val=0 := by
    have h := funext (fun t=>awgn_add_eq_zero_negative _ _ (ab t))
    have e : (fun t=> -(u*v (B.D d) t)) = (fun t=> (-u)*v (B.D d) t) := funext (fun t=>by grind only)
    have c := congrArg (dot (D a)) (h.trans e)
    rwa [dot_scale_right_real,show dot (D a) (v (B.D d))=0 from (dot_comm _ _).trans (dg a),
      AwgnFieldToolkit.mul_zero] at c
  have dr a : dot (D a) (v (B.D d))=0 := (dot_comm _ _).trans (dg a)
  rcases (by decide : ∀ t : Fin 3,t≠0→t=1∨t=2) t t0 with rfl|rfl
  · exact B.rank_three_disjoint_triangle_and_mixed_pair_retained_complete k i l ki G Gi d gd kl.symm li
      P y yl K0 sp (by omega) zg b bp ce gi (gm 2 (by decide)) gy dr iz u up ab
  · exact B.rank_three_disjoint_triangle_and_mixed_pair_retained_complete l i k li G Gi d gd kl ki
      P y yl K0 sp (by omega) zg b bp ce gi (gm 1 (by decide)) gy dr iz u up ab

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
