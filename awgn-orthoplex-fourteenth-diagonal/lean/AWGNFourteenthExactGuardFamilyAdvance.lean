import AWGNFourteenthHistoryAbsorbsSelectedGuardFamilyRetainedFullSpan
import AWGNSampledHistoryGuardFamilyExactClock

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

theorem ActivatedSimplexGuards.castSites_schedule {m n d a b e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (eq : a=b) :
    (L.castSites eq).σ=L.σ := by
  cases eq
  rfl

set_option maxHeartbeats 17000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.exact_guard_family_history_advance
    {m n f h a e r : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (G : Fin r→Fin B.b) (Gi : Function.Injective G)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (da : ∀ d a,B.D (G d)≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (eg : ∀ a d,dot (E a) (v (B.D (G d)))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (u : Fin r→R) (up : ∀ i,0<u i)
    (opp : X.val=(fun a=> -(coordinates (fun d=>v (B.D (G d))) u a))) :
    let D := fun i=>B.D (G i)
    let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) A D
    let C := fun z : Fin ((a+r)+1)=>A' (Fin.cast (by omega : (a+r)+1=(a+1)+r) z)
    let Q := joinVectors E (fun d=>v (D d))
    ∃ J : Nat,∃ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame C Q,
      (∀ t,L'.σ t=L.σ (σ (t+J))) ∧ (∀ a,C a∈base) ∧ Function.Injective C ∧
      (∀ V,(∀ a,V≠A a)→(∀ d,V≠D d)→∀ a,V≠C a) ∧
      CoordinateIndependent Q ∧ (∀ a b,dot (P.W0 a) (Q b)=0) ∧
      (∀ x : Fin (n+7)→R,(∀ a,dot (E a) x=0)→(∀ d,dot (v (D d)) x=0)→∀ a,dot (Q a) x=0) := by
  intro D A' C Q
  have di : CoordinateIndependent (fun d=>v (D d)) := independent_injective_owner_subframe _ B.dd G Gi
  have dj : Function.Injective D := fun _ _ e=>Gi (B.di e)
  obtain ⟨J,Stage,clk⟩ := X.activateSelectedGuardsSeven ss P.WL K0 sp ag ai ei ew D
    (fun d=>B.dm (G d)) da (fun d=>B.dz (G d)) di dj eg u up xz opp P.iw P.iv
  have len : (a+1)+r=(a+r)+1 := by omega
  let L' := Stage.castSites len
  have eq t : L'.σ t=L.σ (σ (t+J)) :=
    (congrFun (Stage.castSites_schedule len) t).trans (clk t)
  have am a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',Fin.addCases_left] using ag a)
    (fun d=>by simpa only [A',Fin.addCases_right,D] using B.dm (G d)) a
  have aj : Function.Injective A' := fin_join_injective_disjoint A D ai dj (fun a d=>Ne.symm (da d a))
  have sep V (va : ∀ a,V≠A a) (vd : ∀ d,V≠D d) b : V≠A' b :=
    Fin.addCases (motive:=fun b=>V≠A' b)
      (fun b=>by simpa only [A',Fin.addCases_left] using va b)
      (fun d=>by simpa only [A',Fin.addCases_right] using vd d) b
  have mk (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (dx : ∀ d,dot (v (D d)) x=0) b : dot (Q b) x=0 :=
    Fin.addCases (motive:=fun b=>dot (Q b) x=0)
      (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex b)
      (fun d=>by simpa only [Q,joinVectors,Fin.addCases_right] using dx d) b
  have normal (C : CentroidBlock m) (cg : C∈base) a : dot (P.W0 a) (v C)=0 :=
    (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame).2.1
      _ cg _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ cg) a
  exact ⟨J,L',eq,(fun a=>am (Fin.cast len.symm a)),
    (fun _ _ e=>Fin.ext (congrArg (fun a : Fin ((a+1)+r)=>a.val) (aj e))),
    (fun V va vd a=>sep V va vd (Fin.cast len.symm a)),
    AwgnFieldProjection.independent_orthogonal_join _ _ ei di eg,
    (fun a b=>(dot_comm _ _).trans (mk _ (fun j=>(dot_comm _ _).trans (ew a j))
      (fun d=>(dot_comm _ _).trans (normal _ (B.dm (G d)) a)) b)),mk⟩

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
