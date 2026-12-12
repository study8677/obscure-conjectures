import AWGNPhysicalFirstSingleOfTwoGuardsSeven
import AWGNPreparedHeadOrRetainedLastActivationSeven
import AWGNSelectedLastActivationStableFamilyFinishSeven
import AWGNGuardFullNormalSpanning
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem first_single_full_rank_two_guards_closed_seven {m n a f k : Nat} (b : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bi : ∀ i,Function.Injective (B i))
    (ba : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (Gd : CentroidBlock m) (gg : good Gd) (ga : ∀ i,Gd≠A i) (gb : ∀ i j,Gd≠B i j)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (gz : ω Gd=0) (bz : ∀ i j,ω (B i j)=0)
    (az : ∀ j,ω (A j)=0)
    (lA : Fin (a+1)→R) (lAp : ∀ j,0<lA j) (lAz : coordinates (fun j=>v (A j)) lA=(fun _=>0))
    (Gpos : 0<dot (v Gd) (v Gd))
    (ti : CoordinateIndependent (fun j : Fin a=>v (A j.succ)))
    (tg : ∀ j : Fin a,dot (v (A j.succ)) (v Gd)=0)
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pz : p.weight=0) (ready : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v p)
    (c_initial : R) (cp : 0<c_initial) (cx : p.val=(fun j=> -(c_initial*v Gd j)))
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin k)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k) (fd : ∀ i,F i≠Gd)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+6)→Fin (n+7)→R) (HI : CoordinateIndependent Hd)
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0)
    (da : ∀ j,D≠A j) (dd : D≠Gd)
    (db : ∀ i j,D≠B i j) (df : ∀ i,D≠F i)
    (tD : ∀ j : Fin a,dot (v (A j.succ)) (v D)=0) (gD : dot (v Gd) (v D)=0)
    (bti : ∀ i,CoordinateIndependent (fun j : Fin (b i)=>v (B i j.succ)))
    (be : ∀ i (j : Fin (b i)),dot (v (B i j.succ)) (v D)=0)
    (bready : ∀ i,(pb i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (B i) s K H Q S G fr v (pb i)))
    (dp : 0<dot (v D) (v D)) (HDo : ∀ i,dot (Hd i) (v D)=0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ j,dot (v D) (pb j).val≤0) (yD : ∀ j,dot (v D) (y j)≤0)
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j : Fin a,dot (v (A j.succ)) x=0)→
      dot (v Gd) x=0→(∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv
  let C := appendReservedOwner A Gd
  let ref := joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v Gd)
  have cg j : good (C j) := Fin.addCases (motive:=fun j=>good (C j))
    (fun j=>by simpa only [C,append_reserved_owner_left] using ag j)
    (fun _=>by simpa only [C,append_reserved_owner_right] using gg) j
  have ci : Function.Injective C := append_reserved_owner_injective _ _ ai (fun j=>Ne.symm (ga j))
  have disC Y (ya : ∀ j,Y≠A j) (yd : Y≠Gd) j : Y≠C j :=
    Fin.addCases (motive:=fun j=>Y≠C j)
      (fun j=>by simpa only [C,append_reserved_owner_left] using ya j)
      (fun _=>by simpa only [C,append_reserved_owner_right] using yd) j
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 := geom.2.1 _ dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv D dg) i
  have ri : CoordinateIndependent ref :=
    AwgnFieldProjection.independent_orthogonal_join _ _ ti (one_row_independent_of_positive _ Gpos) (fun j _=>tg j)
  have rw i j : dot (W0 i) (ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (ref j)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using norm _ (ag j.succ) i)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using norm _ gg i) j
  have rd j : dot (ref j) (v D)=0 := Fin.addCases (motive:=fun j=>dot (ref j) (v D)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using tD j)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using gD) j
  apply physical_first_single_of_two_guards_seven b W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai B bg ba bb Gd gg ga gb v ω gz bz Gpos ti tg p pz ready c_initial cp cx pb l lp lz
    F fg fi fa fb fd y yL Hd HI D dg dz da dd dp HDo xbH yH xbD yD normal iw iv ?_
  intro act σ ss head τ ar atoms α prep M res X Ω sel β bp wz rz st fz
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (z : Nat→R) (c : R) (h : RealConverges z c)=>limit_along_strict_steps z c h τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let er : Fin (k+1)→Nat := Fin.cases (a+1) b
  let pr : (i : Fin (k+1))→Fin (er i)→Fin (n+7)→R :=
    Fin.cases (motive:=fun i=>Fin (er i)→Fin (n+7)→R) ref (fun i j=>v (B i j.succ))
  let cols i := joinVectors (pr i) (fun _ : Fin 1=>v D)
  have dC := disC D da dd
  obtain ⟨stage⟩ : Nonempty (ActivatedSimplexGuards (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K H Q S G frτ (appendReservedOwner (atoms sel) D) (cols sel)) :=
    prepared_head_or_retained_last_activation_seven b W W0 WL Z o good s K H Q S G K0 sp fr
      C cg ci B bg bi v ω pb bready ref ri rw act σ ss head D dg dz dC db dp rd be bti
      iw iv sel β bp wz rz
  let r : Fin (k+1)→Nat := Fin.cases (a+1) (fun i=>b i+1)
  let cores : (i : Fin (k+1))→Fin (r i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (r i)→CentroidBlock m) A B
  let coeff : (i : Fin (k+1))→Fin (r i)→R :=
    Fin.cases (motive:=fun i=>Fin (r i)→R) lA l
  have cg' i : ∀ j,good (cores i j) := Fin.cases (motive:=fun i=>∀ j,good (cores i j)) ag bg i
  have cz i : ∀ j,ω (cores i j)=0 := Fin.cases (motive:=fun i=>∀ j,ω (cores i j)=0) az bz i
  have pp i : ∀ j,0<coeff i j := Fin.cases (motive:=fun i=>∀ j,0<coeff i j) lAp lp i
  have cZ i : coordinates (fun j=>v (cores i j)) (coeff i)=(fun _=>0) :=
    Fin.cases (motive:=fun i=>coordinates (fun j=>v (cores i j)) (coeff i)=(fun _=>0)) lAz lz i
  have ac i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) cg bg i
  have aInj i : Function.Injective (atoms i) := Fin.cases (motive:=fun i=>Function.Injective (atoms i)) ci bi i
  have αp t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
    (fun j=>le_of_lt (act.tp _ _)) (fun i j=>le_of_lt ((pb i).ap _ _)) i
  have αm t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1)
    (act.tm _) (fun i=>(pb i).am _) i
  have dA i : ∀ j,D≠atoms i j := Fin.cases (motive:=fun i=>∀ j,D≠atoms i j) dC db i
  have fA j i : ∀ h,F j≠atoms i h := Fin.cases (motive:=fun i=>∀ h,F j≠atoms i h) (disC _ (fa j) (fd j)) (fb j) i
  have bc i j : ∀ u,B i j≠C u := disC _ (ba i j) (Ne.symm (gb i j))
  have sep i j (ne : i≠j) : ∀ u w,atoms i u≠atoms j w := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,atoms i u≠atoms j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,atoms 0 u≠atoms j w)
        (fun h=>(h rfl).elim) (fun j _ u w=>Ne.symm (bc j w u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,atoms i.succ u≠atoms j w)
        (fun _ u w=>bc i u w) (fun j h u w=>bb i j (fun e=>h (congrArg Fin.succ e)) u w) j
  have incl i : ∀ j,∃ u,cores i j=atoms i u := Fin.cases (motive:=fun i=>∀ j,∃ u,cores i j=atoms i u)
    (fun j=>⟨Fin.castAdd 1 j,(append_reserved_owner_left _ _ _).symm⟩) (fun _ j=>⟨j,rfl⟩) i
  have out i j (ne : i≠j) (z : Fin (r i)) : ∀ u,cores i z≠atoms j u := by
    obtain ⟨l,h⟩ := incl i z
    rw [h]
    exact sep i j ne l
  have coreD i (z : Fin (r i)) : cores i z≠D := by
    obtain ⟨j,h⟩ := incl i z
    rw [h]
    exact Ne.symm (dA i _)
  let count : Fin (k+1)→Nat := Fin.cases 0 (fun _=>1)
  let old := (HistoricalGuardSponsor.ofCover p ag sp (v Gd) c_initial cp pz cx).along τ ts
  have gone i : ∀ j : Fin (count i),i≠0 :=
    Fin.cases (motive:=fun i=>∀ _ : Fin (count i),i≠0) (fun j=>Fin.elim0 j) (fun i _=>Fin.succ_ne_zero i) i
  have lastSpan (i : Fin (k+1)) (x : Fin (n+7)→R)
      (w : ∀ j,dot (W0 j) x=0) (e : ∀ j,dot (cols i j) x=0)
      (b0 : ∀ h,h≠i→∀ j,dot (v (cores h j)) x=0) (ex : ∀ _ : Fin (count i),dot (v Gd) x=0) : x=(fun _=>0) := by
    have tail (j : Fin k) (p : ∀ u : Fin (b j),dot (v (B j u.succ)) x=0) u : dot (v (B j u)) x=0 := by
      refine Fin.cases ?_ p u
      have H := congrArg (dot x) (lz j)
      rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at H
      have S : (fun k : Fin (b j)=>l j k.succ*dot x (v (B j k.succ)))=(fun _=>0) := by
        funext k;rw [AwgnFieldProjection.dot_comm x,p,AwgnFieldToolkit.mul_zero]
      rw [S,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at H
      have q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l j 0≠0 by have p:=lp j 0;grind only)
      have z := congrArg (fun z:R=>z*(1/l j 0)) H
      rw [AwgnFieldProjection.dot_comm]
      grind only
    have xd : dot (v D) x=0 := by
      simpa only [cols,joinVectors,Fin.addCases_right] using e (Fin.natAdd (er i) (0:Fin 1))
    let V : Fin 1→Fin (n+7)→R := fun _=>v D
    have vi : CoordinateIndependent V := one_row_independent_of_positive _ dp
    have off (j j' : Fin 1) (ne : j≠j') : dot (V j) (V j')≤0 := (ne (Subsingleton.elim _ _)).elim
    apply full_normal_guard_orthogonal_zero Hd HI V vi (fun j _=>HDo j) off x _ (fun _=>xd)
    revert e b0 ex
    refine Fin.cases (motive:=fun i=>(∀ j,dot (cols i j) x=0)→
      (∀ h,h≠i→∀ j,dot (v (cores h j)) x=0)→(∀ _ : Fin (count i),dot (v Gd) x=0)→∀ j,dot (Hd j) x=0) ?_ ?_ i
    · intro e b0 _
      have p0 (j : Fin (a+1)) : dot (ref j) x=0 := by
        have z := e (show Fin (er 0+1) from Fin.castAdd 1 j)
        change dot (joinVectors ref (fun _ : Fin 1=>v D) (Fin.castAdd 1 j)) x=0 at z
        simpa only [joinVectors,Fin.addCases_left] using z
      exact normal x w
        (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using p0 (Fin.castAdd 1 j))
        (by simpa only [ref,joinVectors,Fin.addCases_right] using p0 (Fin.natAdd a (0:Fin 1)))
        (fun i=>b0 i.succ (Fin.succ_ne_zero i))
    · intro j e b0 ex
      apply normal x w (fun i=>b0 0 (Ne.symm (Fin.succ_ne_zero j)) i.succ) (ex (show Fin (count j.succ) from (0:Fin 1))) _
      intro i u
      by_cases eq : i=j
      · subst i
        apply tail j _ u
        intro i
        have z := e (show Fin (er j.succ+1) from Fin.castAdd 1 i)
        change dot (joinVectors (fun i : Fin (b j)=>v (B j i.succ)) (fun _ : Fin 1=>v D) (Fin.castAdd 1 i)) x=0 at z
        simpa only [joinVectors,Fin.addCases_left] using z
      · exact b0 i.succ (fun e=>eq (Fin.succ_inj.mp e)) u
  obtain ⟨P⟩ := selected_last_activation_stable_family_finish_seven ar r (fun t=>W (τ t)) W0
    (fun i j=>Lτ _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G
    (fun t=>sp (τ t)) frτ atoms ac aInj sep α αp αm prep F fg fi fA fz D dg dA df
    sel st (cols sel) stage cores cg' v ω cz (fun i n=>out i sel n) (fun i _=>coreD i) coeff pp cZ
    (fun _ : Fin (count sel)=>Gd) (fun _=>gg) (fun _=>gz)
    (fun i u=>by
      have e : atoms 0 (Fin.natAdd (a+1) (0:Fin 1))=Gd := append_reserved_owner_right _ _ _
      rw [←e]
      exact sep 0 sel (Ne.symm (gone sel i)) _ _)
    (fun _=>Ne.symm dd) (fun _=>old)
    (fun i z u=>by
      change A z≠atoms sel u
      have e : atoms 0 (Fin.castAdd 1 z)=A z := append_reserved_owner_left _ _ _
      rw [←e]
      exact sep 0 sel (Ne.symm (gone sel i)) _ _)
    (fun _ j=>Ne.symm (da j)) (lastSpan sel)
    (fun D h=>Lτ _ _ (iw D h)) (fun D h j=>Lτ _ _ (iv D h j))
  exact ⟨⟨(fun t=>τ (P.σ t)),strict_steps_compose_sequences τ P.σ ts P.ss,
    P.arity,P.A,P.ag,P.aa,P.af,P.α,P.ap,P.am,P.edges⟩⟩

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
