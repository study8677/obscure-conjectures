import AWGNTenthTwoPairsThreeRegularFiniteReblend

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26500000 in
theorem TwoPairsThreeRegularDivergentPacket.initial_subset_prepared_macro {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (r : Fin 2)
    (sL : RealConverges s 0) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (wz : (P.pk r).weight=0)
    (pick : Fin b→Fin 3) (pi : Function.Injective pick) (bp : 0<b)
    (sep : ∀ j,(∀ i,pick i≠j)→∀ i,dot (v (L.D j)) (v (L.D (pick i)))=0)
    (coef : Fin b→R) (act : ∀ a,0<coef a)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (L.D (pick a))) coef j))) :
    ∃ H : ThreeGuardPreparedMacro P r,
      ∃ ea : H.a=2+b,∃ eb : H.b=b,
        (∀ i,H.pick (Fin.cast eb.symm i)=pick i) ∧
        (∀ i,H.A (Fin.cast ea.symm i)=pairRegularSites (L.A r) (fun j=>L.D (pick j)) i) := by
  let A := pairRegularSites (L.A r) (fun i=>L.D (pick i))
  let a := v (L.A r 0)
  let C0 := fun j=>a j/dot a a
  let Ref : Fin (b+1)→Fin (n+5)→R := Fin.cases C0 (fun i=>v (L.D (pick i)))
  have aP : 0<dot a a := by
    apply centroid_heavy_self_positive
    have H := mass _ (L.am r 0)
    rwa [L.az,AwgnFieldToolkit.zero_add] at H
  have e0 : C0=(fun j=>(1/dot a a)*a j) := by funext j;dsimp [C0];grind only
  have cp : 0<dot C0 C0 := by
    have H := inverse_positive_of_positive _ aP
    rw [e0,dot_scale_left_real,dot_scale_right_real]
    exact AwgnFieldToolkit.mul_pos H (AwgnFieldToolkit.mul_pos H aP)
  have cD i : dot C0 (v (L.D i))=0 := by
    rw [e0,dot_scale_left_real]
    change (1/dot a a)*dot (v (L.A r 0)) (v (L.D i))=0
    rw [L.eo,AwgnFieldToolkit.mul_zero]
  have vI : CoordinateIndependent (fun i=>v (L.D (pick i))) :=
    independent_injective_owner_subframe _ L.dd pick (fun i j e=>pi e)
  have EInd : CoordinateIndependent Ref := independent_orthogonal_cons C0 _ cp vI (fun i=>cD (pick i))
  have eFree j (free : ∀ i,pick i≠j) i : dot (Ref i) (v (L.D j))=0 :=
    Fin.cases (motive:=fun i=>dot (Ref i) (v (L.D j))=0) (cD j)
      (fun i=>(dot_comm _ _).trans (sep j free i)) i
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 := geom.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  have eW i j : dot (P.W0 i) (Ref j)=0 := by
    refine Fin.cases (motive:=fun j=>dot (P.W0 i) (Ref j)=0) ?_ (fun j=>norm _ (L.dm (pick j)) i) j
    change dot (P.W0 i) C0=0
    rw [e0,dot_scale_right_real,show dot (P.W0 i) a=0 from norm _ (L.am r 0) i,AwgnFieldToolkit.mul_zero]
  have known x (ex : ∀ i,dot (Ref i) x=0) : dot a x=0 ∧ ∀ j,dot (v (L.D (pick j))) x=0 := by
    refine ⟨?_,fun j=>ex j.succ⟩
    have H := ex 0
    change dot C0 x=0 at H
    rw [e0,dot_scale_left_real] at H
    have K := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show dot a a≠0 by grind only)
    have J := congrArg (fun z:R=>z*dot a a) H
    grind only
  have ag i : A i∈base := Fin.addCases (m:=2) (n:=b) (motive:=fun i=>A i∈base)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using L.am r i)
    (fun j=>by simpa only [A,pairRegularSites,Fin.addCases_right] using L.dm (pick j)) i
  have ai : Function.Injective A := fin_join_injective_disjoint (L.A r) (fun i=>L.D (pick i)) (L.ai r)
    (fun i j e=>pi (L.di e)) (fun i j=>Ne.symm (L.ad (pick j) r i))
  have dis D (pair : ∀ i,D≠L.A r i) (used : ∀ i,D≠L.D (pick i)) i : D≠A i :=
    Fin.addCases (m:=2) (n:=b) (motive:=fun i=>D≠A i)
      (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using pair i)
      (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using used i) i
  obtain ⟨J,θ,tp,tm,rate,probe,g,gp,small,sr,hist,Cal,cL,cR⟩ :=
    P.activate_regular_subset_history K0 sp sL mass r wz pick pi coef act aRep
  let H : ThreeGuardPreparedMacro P r := ⟨2+b,b,b+1,by omega,bp,pick,pi,sep,A,ag,ai,dis,
    (fun t=>t+J),(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),Ref,EInd,eW,eFree,known,
    θ,tp,tm,g,gp,rate,probe,small,sr,hist,Cal,cL,cR⟩
  exact ⟨H,rfl,rfl,(fun _=>rfl),(fun _=>rfl)⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
