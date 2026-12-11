import AWGNHistoryRetainedGuardPlaneRoutes
import AWGNHistoricalCenteredGuardFamilyFullTerminalSeven
import AWGNIndependentEndsAroundMiddle
import AWGNThreeHeadSizedSubtarget
import AWGNFourCoefficientSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem history_retained_guard_plane_full_or_pair {m n a b h k f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin h→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {B : Fin (b+1)→CentroidBlock m} (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (center : P.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v P))
    (T : Fin k→Fin (n+7)→R) (pick : Fin k→Fin (b+1)) (pickEq : ∀ i,T i=v (B (pick i)))
    (sz : h+k=5) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (bg : ∀ i,B i∈base) (bi : Function.Injective B) (dis : ∀ i j,A i≠B j)
    (bz : ∀ i,ω (B i)=0) (l : Fin (b+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (dz : ω D=0) (dn : ∃ j,v D j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (NI : CoordinateIndependent (joinVectors E T))
    (NW : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (Np : ∀ j,dot (joinVectors E T j) P.val=0)
    (Ng : ∀ j,dot (joinVectors E T j) (v D)=0)
    (Ny : ∀ i j,dot (joinVectors E T i) (y j)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z F (f+1) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ PA : HistoricalCompactOn L W0 ω v σ,
      let C : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) PA.val
        (Fin.cases P.val (fun _ : Fin 1=>v D))
      let g : Fin 3→R := Fin.cases PA.weight (Fin.cases P.weight (fun _ : Fin 1=>(0:R)))
      ∃ i j : Fin 3,i≠j ∧ g i=0 ∧ g j=0 ∧ ∃ c : R,0<c ∧ (∀ u,C i u+c*C j u=0) ∧
        (∀ q,q≠i→q≠j→dot (C i) (C q)=0 ∧ dot (C j) (C q)=0) ∧
        (∀ q : Fin f,dot (C i) (y q)=0 ∧ dot (C j) (y q)=0) := by
  classical
  obtain ⟨σ,ss,⟨PA⟩⟩ := L.compactOn_some WL ag ai sp ω v iw iv
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let H0 := joinVectors E T
  let M := joinVectors W0 H0
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q S G fr
  have MI : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 NI NW
  have len : n+5=n+(h+k) := by omega
  let N := fun i : Fin (n+5)=>M (Fin.cast len i)
  have ind : CoordinateIndependent N := independent_rows_cast len M MI
  have mnorm x (wx : ∀ i,dot (W0 i) x=0) (hx : ∀ i,dot (H0 i) x=0) i : dot (N i) x=0 :=
    Fin.addCases (motive:=fun i=>dot (M i) x=0)
      (fun i=>by simpa only [M,joinVectors,Fin.addCases_left] using wx i)
      (fun i=>by simpa only [M,joinVectors,Fin.addCases_right] using hx i) (Fin.cast len i)
  have core i : dot (v (B i)) PA.val=0 := PA.orthogonalPositiveCore B bg bz (fun i j=>Ne.symm (dis j i)) l lp lz i
  have hx i : dot (H0 i) PA.val=0 :=
    Fin.addCases (motive:=fun i=>dot (H0 i) PA.val=0)
      (fun i=>by simpa only [H0,joinVectors,Fin.addCases_left] using PA.orthE i)
      (fun i=>by simpa only [H0,joinVectors,Fin.addCases_right,pickEq] using core (pick i)) i
  have dw i : dot (W0 i) (v D)=0 := geom.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv D dg) i
  have yd i j : dot (W0 i) (y j)=0 := geom.2.2 _ (fg j) _ (yl j) i
  rcases history_retained_guard_plane_routes L σ ss PA P ag bg dis sp D dg da db dz dn F fg fi fa fb df
    y yl iw iv N ind (mnorm _ PA.orthW hx) (mnorm _ P.Wval Np)
    (mnorm _ dw Ng) (fun i j=>mnorm _ (fun i=>yd i j) (fun i=>Ny i j) i) with direct|circuit
  · exact Or.inl (three_head_sized_subtarget _ Z A B D ag bg dg dis da db F fa fb df τ ts
      (fun t=>L.θ (σ t)) (fun t=>P.α (τ t))
      (fun t i=>le_of_lt (L.tp (σ t) i)) (fun t i=>le_of_lt (P.ap (τ t) i))
      (fun t=>L.tm (σ t)) (fun t=>P.am (τ t)) direct)
  rcases circuit with pair|⟨wz,⟨c,cp,cz,biC⟩,cy⟩
  · exact Or.inr (Or.inr ⟨σ,ss,PA,pair⟩)
  have xz : PA.weight=0 := wz 0
  have pz : P.weight=0 := wz 1
  obtain ⟨rate⟩ := center pz
  let r := c 1/c 0
  let u : Fin 1→R := fun _=>c 2/c 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
  have up i : 0<u i := (dual_positive_quantities_nonzero _ _ (cp 2) (cp 0)).2.2.2
  have can : PA.val=(fun j=> -(r*P.val j+coordinates (fun _ : Fin 1=>v D) u j)) := by
    funext j
    have h := congrFun cz j
    simp only [awgn_coordinates_three,Fin.cases_zero] at h
    change c 0*PA.val j+c 1*P.val j+c 2*v D j=0 at h
    have gn : c 0≠0 := by have p:=cp 0;grind only
    have h1 := AwgnFieldToolkit.div_mul_cancel (a:=c 1) gn
    have h2 := AwgnFieldToolkit.div_mul_cancel (a:=c 2) gn
    have h0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) gn
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change r*c 0=c 1 at h1
    change u 0*c 0=c 2 at h2
    have z := congrArg (fun x:R=>x*(1/c 0)) h
    grind only
  have nonzero : ∃ j,PA.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have e : PA.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    have m := PA.mass
    rw [xz,e] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  let J := joinVectors (Fin.cases P.val H0) (fun _ : Fin 1=>v D)
  have jI : CoordinateIndependent J := independent_ends_around_middle P.val (v D) H0 biC NI
    (fun i=>(dot_comm _ _).trans (Np i)) (fun i=>(dot_comm _ _).trans (Ng i))
  have jW i j : dot (W0 i) (J j)=0 :=
    Fin.addCases (motive:=fun j=>dot (W0 i) (J j)=0)
      (fun j=>Fin.cases (motive:=fun j=>dot (W0 i) (J (Fin.castAdd 1 j))=0)
        (by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_zero] using P.Wval i)
        (fun j=>by simpa only [J,H0,joinVectors,Fin.addCases_left,Fin.cases_succ] using NW i j) j)
      (fun _=>by simpa only [J,joinVectors,Fin.addCases_right] using dw i) j
  have jY i j : dot (J i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (J i) (y j)=0)
      (fun i=>Fin.cases (motive:=fun i=>dot (J (Fin.castAdd 1 i)) (y j)=0)
        (by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_zero,Fin.cases_succ] using cy ((0:Fin 2).succ) j)
        (fun i=>by simpa only [J,H0,joinVectors,Fin.addCases_left,Fin.cases_succ] using Ny i j) i)
      (fun _=>by simpa only [J,joinVectors,Fin.addCases_right,Fin.cases_succ] using cy ((0:Fin 1).succ.succ) j) i
  exact Or.inr (Or.inl (historical_centered_head_guard_family_full_terminal_seven_height_eight L σ ss PA P rate
    pick pickEq ag bg ai bi dis (fun _ : Fin 1=>D) (fun _=>dg) (fun _=>dz) (fun _=>da) (fun _=>db)
    (fun i j _=>Fin.ext (by have a:=i.isLt;have b:=j.isLt;omega)) 0 0 K0 sp WL iw iv r u rp up xz pz can nonzero
    jI jW (by omega) F fg fa fb (fun i _=>Ne.symm (df i)) y yl jY))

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
