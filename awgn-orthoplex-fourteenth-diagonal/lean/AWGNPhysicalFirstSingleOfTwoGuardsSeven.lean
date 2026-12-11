import AWGNOnePreparedHeadLastGuardDichotomySeven
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem physical_first_single_of_two_guards_seven {m n a f k : Nat} (b : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ba : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (Gd : CentroidBlock m) (gg : good Gd) (ga : ∀ i,Gd≠A i) (gb : ∀ i j,Gd≠B i j)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (gz : ω Gd=0) (bz : ∀ i j,ω (B i j)=0)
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
    (dp : 0<dot (v D) (v D)) (HDo : ∀ i,dot (Hd i) (v D)=0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ j,dot (v D) (pb j).val≤0) (yD : ∀ j,dot (v D) (y j)≤0)
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j : Fin a,dot (v (A j.succ)) x=0)→
      dot (v Gd) x=0→(∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let C := appendReservedOwner A Gd
    let ref := joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v Gd)
    (∀ (act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref)
      (σ : Nat→Nat) (_ss : StrictSteps σ) (head : HistoricalCompactOn act W0 ω v σ),
      let τ := fun t=>act.σ (σ t)
      let ar : Fin (k+1)→Nat := Fin.cases (a+1) b
      let atoms : (i : Fin (k+1))→Fin (ar i+1)→CentroidBlock m :=
        Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) C B
      let α : Nat→(i : Fin (k+1))→Fin (ar i+1)→R := fun t=>Fin.cases (motive:=fun i=>Fin (ar i+1)→R)
        (act.θ (σ t)) (fun i=>(pb i).α (τ t))
      ∀ prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (atoms i) (fun t=>α t i),
      let M := fun t i=>coordinates (fun j=>Z (τ t) (atoms i j)) (α t i)
      let res := fun t i=>orthogonalResidual (fun j=>W (τ t) ((prep i).p j)) ((prep i).hp t) (M t i)
      let x : Fin (k+1)→Fin (n+7)→R := Fin.cases head.val (fun j=>(pb j).val)
      let Ω : Fin (k+1)→R := Fin.cases head.weight (fun j=>(pb j).weight)
      ∀ (sel : Fin (k+1)) (β : R),0<β→Ω sel=0→x sel=(fun j=> -(β*v D j)) →
      (∀ i,i≠sel→∀ j,RealConverges (fun t=>res t i j) 0) →
      (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
      Nonempty (StableGroupTargetWitness (k+1) good Z F)) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv C ref finish
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm E (eg : good E) i : dot (W0 i) (v E)=0 := geom.2.1 _ eg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv E eg) i
  have ri : CoordinateIndependent ref :=
    AwgnFieldProjection.independent_orthogonal_join _ _ ti (one_row_independent_of_positive _ Gpos) (fun j _=>tg j)
  have rw i j : dot (W0 i) (ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (ref j)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using norm _ (ag j.succ) i)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right] using norm _ gg i) j
  have cg i : good (C i) := Fin.addCases (motive:=fun i=>good (C i))
    (fun j=>by simpa only [C,append_reserved_owner_left] using ag j)
    (fun _=>by simpa only [C,append_reserved_owner_right] using gg) i
  have ci : Function.Injective C := append_reserved_owner_injective _ _ ai (fun j=>Ne.symm (ga j))
  have disC Y (a : ∀ i,Y≠A i) (g : Y≠Gd) i : Y≠C i := Fin.addCases (motive:=fun i=>Y≠C i)
    (fun i=>by simpa only [C,append_reserved_owner_left] using a i)
    (fun _=>by simpa only [C,append_reserved_owner_right] using g) i
  have anti : p.val=(fun j=> -(coordinates (fun _ : Fin 1=>v Gd) (fun _=>c_initial) j)) := by
    rw [cx]
    funext j
    unfold coordinates
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨act⟩ := physical_simplex_first_regular_activation W W0 geom.1 WL Z o good s K H Q S G fr K0 sp
    A (fun _ : Fin 1=>Gd) ag (fun _=>gg) ci v p pz ready 0 (fun j : Fin a=>j.succ)
    (fun _=>c_initial) (fun _=>cp) anti ri rw (fun _ j=>iv _ gg j) (fun _=>by simpa only [gz] using iw _ gg) (fun _=>ga)
  exact one_prepared_head_last_guard_dichotomy_seven b W W0 WL Z o good s K H Q S G sp fr
    C cg ci ref act B bg (fun i j=>disC _ (ba i j) (Ne.symm (gb i j))) bb v ω bz
    pb l lp lz F fg fi (fun i=>disC _ (fa i) (fd i)) fb y yL Hd HI D dg dz
    (disC _ da dd) dp HDo xbH yH xbD yD
    (fun x w e b=>normal x w
      (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using e (Fin.castAdd 1 i))
      (by simpa only [ref,joinVectors,Fin.addCases_right] using e (Fin.natAdd a (0:Fin 1))) b)
    iw iv (finish act)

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
