import AWGNActivatedSimplexHeadRetunesGuardFamilySeven
import AWGNStableGroupWitnessFromHead
import AWGNNestedMacroCrossDeficitDominates
import AWGNGuardFullNormalSpanning
import AWGNCenteredSimplexRatesRebase
import AWGNThreeGroupTargetWitness
import AWGNSimplexFamilyProbedMergeCompactPolar
import AWGNPreparedFamilyFullGuardPolarRoutes
import AWGNPreparedFamilyZeroTargetEdges
import AWGNSimplexRegularFirstHistoryFive
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

/-- Physical witness retained after the first singleton activation when its
two-dimensional polar complement has a divergent group. -/
def FourMacroSingleGuardPolarRemainderSeven {m n a f : Nat} (b : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : (i : Fin 3)→Fin (b i+1)→CentroidBlock m)
    (Gd : CentroidBlock m) (v : CentroidBlock m→Fin (n+7)→R)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (y : Fin f→Fin (n+7)→R) (D : Fin 2→CentroidBlock m) : Prop :=
    let C := appendReservedOwner A Gd
     let ref := joinVectors (fun j : Fin a=>v (A j.succ)) (fun _ : Fin 1=>v Gd)
     ∃ act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref,
     ∃ σ : Nat→Nat,StrictSteps σ ∧
     let τ := fun t=>act.σ (σ t)
     ∃ head : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
         K S C (fun t=>act.θ (σ t)),
     ∃ h : R,∃ x : Fin (n+7)→R,
       h+coordSize x=1 ∧
       let U := fun t=>coordinates (fun j=>Z (τ t) (C j)) (act.θ (σ t))
       let P := fun t=>orthogonalResidual (fun j=>W (τ t) (head.p j)) (head.hp t) (U t)
       RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) h ∧
       (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (x j)) ∧
       (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*
         orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (x j)) ∧
       (let Ω : Fin 4→R := Fin.cases h (fun j=>(pb j).weight)
        let X : Fin 4→Fin (n+7)→R := Fin.cases x (fun j=>(pb j).val)
        ∃ i : Fin 4,Ω i=0 ∧ ∃ q : Fin 2→R,(∀ j,0≤q j) ∧
          X i=(fun j=> -(coordinates (fun l=>v (D l)) q j)) ∧ (∃ j,0<q j) ∧
          (∀ j l,q j=0→0<q l→dot (v (D j)) (v (D l))=0) ∧
          (∀ j,0<q j→∀ k,i≠k→dot (v (D j)) (X k)=0) ∧
          (∀ j,0<q j→∀ k,dot (v (D j)) (y k)=0) ∧
          True)

set_option maxHeartbeats 20000000 in
theorem four_simplexes_first_singleton_polar_entry_seven {m n a f : Nat} (b : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin 3)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (_bi : ∀ i,Function.Injective (B i))
    (ba : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (Gd : CentroidBlock m) (gg : good Gd) (ga : ∀ i,Gd≠A i) (gb : ∀ i j,Gd≠B i j)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (gz : ω Gd=0) (bz : ∀ i j,ω (B i j)=0)
    (_az : ∀ j,ω (A j)=0)
    (lA : Fin (a+1)→R) (_lAp : ∀ j,0<lA j) (_lAz : coordinates (fun j=>v (A j)) lA=(fun _=>0))
    (Gpos : 0<dot (v Gd) (v Gd))
    (ti : CoordinateIndependent (fun j : Fin a=>v (A j.succ)))
    (tg : ∀ j : Fin a,dot (v (A j.succ)) (v Gd)=0)
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pz : p.weight=0) (ready : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v p)
    (c_initial : R) (cp : 0<c_initial) (cx : p.val=(fun j=> -(c_initial*v Gd j)))
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin 3)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k) (fd : ∀ i,F i≠Gd)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+5)→Fin (n+7)→R) (HdI : CoordinateIndependent Hd)
    (D : Fin 2→CentroidBlock m) (dg : ∀ j,good (D j)) (dz : ∀ j,ω (D j)=0)
    (da : ∀ j i,D j≠A i) (dd : ∀ j,D j≠Gd) (db : ∀ r i j,D r≠B i j) (df : ∀ r i,D r≠F i)
    (_bti : ∀ i,CoordinateIndependent (fun j : Fin (b i)=>v (B i j.succ)))
    (_be : ∀ i (j : Fin (b i)) r,dot (v (B i j.succ)) (v (D r))=0)
    (_beAll : ∀ i j r,dot (v (B i j)) (v (D r))=0)
    (_bready : ∀ i,(pb i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (B i)
      s K H Q S G fr v (pb i)))
    (_tDAll : ∀ i j,dot (v (A i)) (v (D j))=0)
    (tD : ∀ (i : Fin a) j,dot (v (A i.succ)) (v (D j))=0)
    (gD : ∀ j,dot (v Gd) (v (D j))=0)
    (DI : CoordinateIndependent (fun j=>v (D j))) (di : Function.Injective D) (HDo : ∀ i j,dot (Hd i) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ i j,dot (v (D i)) (pb j).val≤0) (yD : ∀ i j,dot (v (D i)) (y j)≤0)
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j : Fin a,dot (v (A j.succ)) x=0)→
      dot (v Gd) x=0→(∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness 4 good Z F) ∨
      FourMacroSingleGuardPolarRemainderSeven b W W0 Z o good s K H Q S G fr A B Gd v pb y D := by
  classical
  intro inv iw iv
  let C := appendReservedOwner A Gd
  let ref := joinVectors (fun j : Fin a=>v (A j.succ)) (fun _ : Fin 1=>v Gd)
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
  let ψ := act.σ
  have ps := act.ss
  let Lψ := fun (u : Nat→R) (c : R) (l : RealConverges u c)=>limit_along_strict_steps u c l ψ ps
  let frψ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ψ ps fr
  obtain ⟨nr,rows,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o C (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,h,x,h0,hm,xW,xE,xB,xD,hL,xL,loss,axis,coef,coef0,coefL,loss0,axis0,lossL,axisL,ext,ax,budget,gL⟩ :=
    simplex_family_probed_merge_compact_polar b (fun t=>W (ψ t)) W0 (fun i j=>Lψ _ _ (WL i j))
      (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K H Q S G (fun t=>sp (ψ t)) frψ
      C cg (fun _ _ h=>ci h) rows loc pi po co (fun t=>hp (ψ t))
      act.θ act.tp act.tm act.rate ref B bg (fun i j=>disC _ (ba i j) (Ne.symm (gb i j)))
      v ω bz l lp lz D dg (fun i=>disC _ (da i) (dd i)) dz act.probe
      (fun D h=>Lψ _ _ (iw D h)) (fun D h j=>Lψ _ _ (iv D h j))
  let τ := fun t=>ψ (σ t)
  have ts := strict_steps_compose_sequences ψ σ ps ss
  let Lτ := fun (u : Nat→R) (c : R) (l : RealConverges u c)=>limit_along_strict_steps u c l τ ts
  let head : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      C (fun t=>act.θ (σ t)) :=
    ⟨nr,rows,loc,po,(fun t=>hp (τ t)),loss,axis,coef,loss0,axis0,coef0,lossL,axisL,coefL,ext,ax,budget⟩
  let ar : Fin 4→Nat := Fin.cases (a+1) b
  let AA : (i : Fin 4)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) C B
  let θ : Nat→(i : Fin 4)→Fin (ar i+1)→R := fun t=>Fin.cases (motive:=fun i=>Fin (ar i+1)→R)
    (act.θ (σ t)) (fun i=>(pb i).α (τ t))
  let P : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      (AA i) (fun t=>θ t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (AA i) (fun t=>θ t i)) head
      (fun j=>((pb j).rebase τ ts).asCrossBudget (fun t=>sp (τ t)))
  let Ω : Fin 4→R := Fin.cases h (fun j=>(pb j).weight)
  let X : Fin 4→Fin (n+7)→R := Fin.cases x (fun j=>(pb j).val)
  have goodA i : ∀ j,good (AA i j) := Fin.cases (motive:=fun i=>∀ j,good (AA i j)) cg bg i
  have sep i j (ne : i≠j) : ∀ u w,AA i u≠AA j w := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,AA i u≠AA j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,AA 0 u≠AA j w)
        (fun h=>(h rfl).elim) (fun j _ u w=>Ne.symm (disC _ (ba j w) (Ne.symm (gb j w)) u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,AA i.succ u≠AA j w)
        (fun _ u w=>disC _ (ba i u) (Ne.symm (gb i u)) w)
        (fun j h u w=>bb i j (fun e=>h (congrArg Fin.succ e)) u w) j
  have fsep i j : ∀ k,F i≠AA j k := Fin.cases (motive:=fun j=>∀ k,F i≠AA j k)
    (disC _ (fa i) (fd i)) (fb i) j
  have θp t i : ∀ j,0≤θ t i j := Fin.cases (motive:=fun i=>∀ j,0≤θ t i j)
    (fun j=>le_of_lt (act.tp _ _)) (fun i j=>le_of_lt ((pb i).ap _ _)) i
  have θm t i : finSum (θ t i)=1 := Fin.cases (motive:=fun i=>finSum (θ t i)=1)
    (act.tm (σ t)) (fun i=>(pb i).am (τ t)) i
  have mass i : Ω i+coordSize (X i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (X i)=1)
    hm (fun i=>(pb i).mass) i
  have xH i : dot (Hd i) x=0 := normal x xW
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using xE (Fin.castAdd 1 j))
    (by simpa only [ref,joinVectors,Fin.addCases_right] using xE (Fin.natAdd a (0:Fin 1))) xB i
  have NH i j : dot (Hd i) (X j)=0 := Fin.cases (motive:=fun j=>dot (Hd i) (X j)=0) (xH i) (xbH i) j
  have ND i j : dot (v (D i)) (X j)≤0 := Fin.cases (motive:=fun j=>dot (v (D i)) (X j)≤0) (xD i) (xbD i) j
  let U := fun t i=>coordinates (fun j=>Z (τ t) (AA i j)) (θ t i)
  let Rf := fun t i=>orthogonalResidual (fun j=>W (τ t) ((P i).p j)) ((P i).hp t) (U t i)
  have Wl i : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0) (Ω i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0) (Ω i))
      hL (fun i=>Lτ _ _ ((pb i).weightL)) i
  have Xl i j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0*Rf t i j) (X i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0*Rf t i j) (X i j))
      (xL j) (fun i=>Lτ _ _ ((pb i).valL j)) i
  rcases prepared_block_family_full_guard_polar_routes (h:=n+5) (b:=2) (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
    K S (fun t=>sp (τ t)) AA goodA sep θ θp θm P F fg fsep
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (τ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    y (fun i j=>Lτ _ _ (yL i j)) Hd HdI (fun j=>v (D j)) DI HDo off Ω X mass NH yH ND yD Wl Xl with win|later
  · exact Or.inl ⟨⟨τ,ts,ar,AA,goodA,sep,(fun i j k=>Ne.symm (fsep k i j)),θ,θp,θm,win⟩⟩
  · obtain ⟨sel,sz,c,c0,ce,active,split,other,fperp⟩ := later
    by_cases full : ∀ j,0<c j
    · have outX j (ne : j≠sel) : X j=(fun _=>0) := full_normal_guard_orthogonal_zero Hd HdI _ DI HDo off
        (X j) (fun i=>NH i j) (fun i=>other i (full i) j (Ne.symm ne))
      have outY j : y j=(fun _=>0) := full_normal_guard_orthogonal_zero Hd HdI _ DI HDo off
        (y j) (fun i=>yH i j) (fun i=>fperp i (full i) j)
      by_cases base : sel=0
      · subst sel
        have hz : h=0 := sz
        have cx : x=(fun j=> -(coordinates (fun l=>v (D l)) c j)) := ce
        have nonzero : ∃ j,x j≠0 := by
          apply Classical.byContradiction
          intro no
          have zz : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun u=>no ⟨j,u⟩))
          rw [hz,zz] at hm
          have z : coordSize (fun _ : Fin (n+7)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
          rw [z,AwgnFieldToolkit.add_zero] at hm
          grind only
        have others i : (pb i).val=(fun _=>0) := outX i.succ (Fin.succ_ne_zero i)
        have wsp i : 0<(pb i).weight := by
          have m := (pb i).mass
          rw [others] at m
          have z : coordSize (fun _ : Fin (n+7)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
          rw [z,AwgnFieldToolkit.add_zero] at m
          grind only
        have bzero i j : RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pb i).p k))
            ((pb i).h (τ t)) (coordinates (fun k=>Z (τ t) (B i k)) ((pb i).α (τ t))) j) 0 := by
          have z := recovery_limit_when_weight_positive _ _ _ _ (wsp i) (Wl i.succ) (Xl i.succ j)
          change RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pb i).p k)) ((pb i).h (τ t))
            (coordinates (fun k=>Z (τ t) (B i k)) ((pb i).α (τ t))) j) ((pb i).val j/(pb i).weight) at z
          simpa only [others,show (0:R)/(pb i).weight=0 by have h:=wsp i;grind only] using z
        have fzero i j : RealConverges (fun t=>Z (τ t) (F i) j) 0 := by simpa only [outY] using Lτ _ _ (yL i j)
        have rD i j : dot (ref i) (v (D j))=0 := Fin.addCases (motive:=fun i=>dot (ref i) (v (D j))=0)
          (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using tD i j)
          (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using gD j) i
        have finspan (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (zr : ∀ i,dot (ref i) z=0)
            (zd : ∀ j,dot (v (D j)) z=0) (zb' : ∀ j i,dot (v (B j i)) z=0) :=
          full_normal_guard_orthogonal_zero Hd HdI _ DI HDo off z
            (normal z zw
              (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using zr (Fin.castAdd 1 i))
              (by simpa only [ref,joinVectors,Fin.addCases_right] using zr (Fin.natAdd a (0:Fin 1))) zb') zd
        let Qh := fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t 0) 0
        have hyp j : RelativeScoreTail (fun t=>dot (U t 0) (Z (τ t) (D j))) (fun t=>dot (Rf t 0) (Z (τ t) (D j))) K :=
          head.external_relative _ (dg j) (disC _ (da j) (dd j))
        have defL j := nested_fine_macro_deficit_limit (fun t=>U t 0) (fun t=>Z (τ t) (D j))
          (fun t=>Rf t 0) (fun t=>Z (τ t) (D j)) Qh (fun t=>inv (τ t) (D j)) K x (v (D j))
          (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
          (hz ▸ hL) (by simpa only [dz] using Lτ _ _ (iw _ (dg j))) xL (fun i=>Lτ _ _ (iv _ (dg j) i)) (hyp j)
        obtain ⟨η,es,z,za,zm,ed⟩ := activated_simplex_head_retunes_guard_family_seven b
          W W0 WL Z o good s K H Q S G K0 sp fr C cg ci ref ri rw act σ ss Qh (fun _=>compact_weight_positive _ _)
          v ω D dg (fun j=>disC _ (da j) (dd j)) dz DI di rD x nonzero c full cx
          B bg (fun i j=>disC _ (ba i j) (Ne.symm (gb i j))) (fun i j r=>Ne.symm (db r i j)) bb bz l lp lz pb
          F fg (fun i=>disC _ (fa i) (fd i)) (fun i j=>Ne.symm (df j i)) fb finspan gL defL iw iv bzero fzero
        let J : Fin ((a+2)+2)→CentroidBlock m := Fin.addCases C D
        have jc i : good (J i) := Fin.addCases (motive:=fun i=>good (J i))
          (fun j=>by simpa only [J,Fin.addCases_left] using cg j)
          (fun j=>by simpa only [J,Fin.addCases_right] using dg j) i
        have jB i j k : J i≠B j k := Fin.addCases (motive:=fun i=>J i≠B j k)
          (fun i=>by simpa only [J,Fin.addCases_left] using Ne.symm (disC _ (ba j k) (Ne.symm (gb j k)) i))
          (fun i=>by simpa only [J,Fin.addCases_right] using db i j k) i
        have jF i j : J i≠F j := Fin.addCases (motive:=fun i=>J i≠F j)
          (fun i=>by simpa only [J,Fin.addCases_left] using Ne.symm (disC _ (fa j) (fd j) i))
          (fun i=>by simpa only [J,Fin.addCases_right] using df i j) i
        apply Or.inl
        exact (stable_group_witness_from_head b good Z F J B jc bg jB bb jF (fun i j k=>Ne.symm (fb k i j))
          (fun t=>τ (η t)) (strict_steps_compose_sequences τ η ts es) z (fun t j=>(pb j).α (τ (η t))) za zm
          (fun t i j=>le_of_lt ((pb i).ap _ _)) (fun t j=>(pb j).am _) ed)
      · refine Or.inr ⟨act,σ,ss,head,h,x,hm,hL,xL,?_,sel,sz,c,c0,ce,active,split,other,fperp,trivial⟩
        exact gL
    · refine Or.inr ⟨act,σ,ss,head,h,x,hm,hL,xL,?_,sel,sz,c,c0,ce,active,split,other,fperp,trivial⟩
      exact gL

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
