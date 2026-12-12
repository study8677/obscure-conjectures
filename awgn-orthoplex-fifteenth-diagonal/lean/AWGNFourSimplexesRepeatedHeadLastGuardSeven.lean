import AWGNPreparedFamilyZeroTargetEdges
import AWGNStableGroupWitnessFromHead
import AWGNSimplexFamilyProbedMergeCompactPolar
import AWGNPreparedFamilyFullGuardPolarRoutes
import AWGNGuardFullNormalSpanning
import AWGNActivatedHeadAbsorbsNextSingleGuardSeven
import AWGNActivatedSimplexHeadRetunesLastGuardSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem four_simplexes_repeated_head_last_guard_seven {m n a f e : Nat} (b : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (C : Fin (a+1)→CentroidBlock m) (cg : ∀ i,good (C i)) (ci : Function.Injective C)
    (ref : Fin e→Fin (n+7)→R) (ri : CoordinateIndependent ref)
    (rw : ∀ i j,dot (W0 i) (ref j)=0)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref)
    (B : (i : Fin 3)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bc : ∀ i j l,B i j≠C l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin 3)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fc : ∀ i j,F i≠C j) (fb : ∀ i j k,F i≠B j k)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+6)→Fin (n+7)→R) (HdI : CoordinateIndependent Hd)
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0)
    (dc : ∀ i,D≠C i) (db : ∀ i j,D≠B i j) (df : ∀ i,D≠F i)
    (dp : 0<dot (v D) (v D)) (eD : ∀ i,dot (ref i) (v D)=0)
    (HDo : ∀ i,dot (Hd i) (v D)=0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ j,dot (v D) (pb j).val≤0) (yD : ∀ j,dot (v D) (y j)≤0)
    (finishRetained : ∀ (σ : Nat→Nat) (_ss : StrictSteps σ),
      let τ := fun t=>act.σ (σ t)
      ∀ (head : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
        K S C (fun t=>act.θ (σ t))), Function.Injective head.p → ∀ (sel : Fin 3) (c : R),
      0<c → (pb sel).weight=0 → (pb sel).val=(fun u=> -(c*v D u)) →
      (∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) (head.p k)) (head.hp t)
        (coordinates (fun k=>Z (τ t) (C k)) (act.θ (σ t))) j) 0) →
      (∀ i,i≠sel→∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pb i).p k))
        ((pb i).h (τ t)) (coordinates (fun k=>Z (τ t) (B i k)) ((pb i).α (τ t))) j) 0) →
      (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
      Nonempty (StableGroupTargetWitness 4 good Z F))
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j,dot (ref j) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness 4 good Z F) := by
  classical
  intro inv iw iv
  let DG : Fin 1→CentroidBlock m := fun _=>D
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
      act.θ act.tp act.tm act.rate ref B bg (fun i j=>bc i j)
      v ω bz l lp lz DG (fun _=>dg) (fun _=>dc) (fun _=>dz) act.probe
      (fun D h=>Lψ _ _ (iw D h)) (fun D h j=>Lψ _ _ (iv D h j))
  let τ := fun t=>ψ (σ t)
  have ts := strict_steps_compose_sequences ψ σ ps ss
  let Lτ := fun (u : Nat→R) (c : R) (l : RealConverges u c)=>limit_along_strict_steps u c l τ ts
  let head : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      C (fun t=>act.θ (σ t)) :=
    ⟨nr,rows,loc,po,(fun t=>hp (τ t)),loss,axis,coef,loss0,axis0,coef0,lossL,axisL,coefL,ext,ax,budget⟩
  let ar : Fin 4→Nat := Fin.cases a b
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
        (fun h=>(h rfl).elim) (fun j _ u w=>Ne.symm (bc j w u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,AA i.succ u≠AA j w)
        (fun _ u w=>bc i u w)
        (fun j h u w=>bb i j (fun e=>h (congrArg Fin.succ e)) u w) j
  have fsep i j : ∀ k,F i≠AA j k := Fin.cases (motive:=fun j=>∀ k,F i≠AA j k)
    (fc i) (fb i) j
  have θp t i : ∀ j,0≤θ t i j := Fin.cases (motive:=fun i=>∀ j,0≤θ t i j)
    (fun j=>le_of_lt (act.tp _ _)) (fun i j=>le_of_lt ((pb i).ap _ _)) i
  have θm t i : finSum (θ t i)=1 := Fin.cases (motive:=fun i=>finSum (θ t i)=1)
    (act.tm (σ t)) (fun i=>(pb i).am (τ t)) i
  have mass i : Ω i+coordSize (X i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (X i)=1)
    hm (fun i=>(pb i).mass) i
  have xH i : dot (Hd i) x=0 := normal x xW xE xB i
  have NH i j : dot (Hd i) (X j)=0 := Fin.cases (motive:=fun j=>dot (Hd i) (X j)=0) (xH i) (xbH i) j
  have ND (_ : Fin 1) j : dot (v D) (X j)≤0 := Fin.cases (motive:=fun j=>dot (v D) (X j)≤0) (xD 0) xbD j
  let U := fun t i=>coordinates (fun j=>Z (τ t) (AA i j)) (θ t i)
  let Rf := fun t i=>orthogonalResidual (fun j=>W (τ t) ((P i).p j)) ((P i).hp t) (U t i)
  have Wl i : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0) (Ω i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0) (Ω i))
      hL (fun i=>Lτ _ _ ((pb i).weightL)) i
  have Xl i j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0*Rf t i j) (X i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0*Rf t i j) (X i j))
      (xL j) (fun i=>Lτ _ _ ((pb i).valL j)) i
  let V : Fin 1→Fin (n+7)→R := fun _=>v D
  have VI : CoordinateIndependent V := one_row_independent_of_positive _ dp
  have off (i j : Fin 1) (ne : i≠j) : dot (V i) (V j)≤0 := (ne (Subsingleton.elim _ _)).elim
  rcases prepared_block_family_full_guard_polar_routes (h:=n+6) (b:=1) (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
    K S (fun t=>sp (τ t)) AA goodA sep θ θp θm P F fg fsep
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (τ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    y (fun i j=>Lτ _ _ (yL i j)) Hd HdI V VI (fun i _=>HDo i) off Ω X mass NH yH ND (fun _=>yD) Wl Xl with win|later
  · exact ⟨⟨τ,ts,ar,AA,goodA,sep,(fun i j k=>Ne.symm (fsep k i j)),θ,θp,θm,win⟩⟩
  · obtain ⟨sel,sz,c,c0,ce,⟨which,cp⟩,split,other,fperp⟩ := later
    have cp0 : 0<c 0 := by simpa only [show which=(0:Fin 1) from Subsingleton.elim _ _] using cp
    have ce' : X sel=(fun j=> -(c 0*v D j)) := by
      rw [ce]
      funext j
      simp only [V,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have outX (j : Fin 4) (h : sel≠j) : X j=(fun _=>0) := full_normal_guard_orthogonal_zero Hd HdI V VI (fun i _=>HDo i) off
      (X j) (fun i=>NH i j) (fun i=>other i (by simpa only [show i=(0:Fin 1) from Subsingleton.elim _ _] using cp0) _ h)
    have outY j : y j=(fun _=>0) := full_normal_guard_orthogonal_zero Hd HdI V VI (fun i _=>HDo i) off
      (y j) (fun i=>yH i j) (fun i=>fperp i (by simpa only [show i=(0:Fin 1) from Subsingleton.elim _ _] using cp0) j)
    have recover (i : Fin 4) (ne : sel≠i) j : RealConverges (fun t=>Rf t i j) 0 := by
      have z := outX i ne
      have m := mass i
      have zero : coordSize (fun _ : Fin (n+7)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
      rw [z,zero,AwgnFieldToolkit.add_zero] at m
      have pos : 0<Ω i := by grind only
      have out := recovery_limit_when_weight_positive _ _ _ _ pos (Wl i) (Xl i j)
      have e : X i j / Ω i=0 := by
        rw [congrFun z j]
        grind only
      rwa [e] at out
    have fzero i j : RealConverges (fun t=>Z (τ t) (F i) j) 0 := by simpa only [outY] using Lτ _ _ (yL i j)
    by_cases hx : sel=0
    · subst sel
      have bzero (i : Fin 3) j : RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pb i).p k))
          ((pb i).h (τ t)) (coordinates (fun k=>Z (τ t) (B i k)) ((pb i).α (τ t))) j) 0 :=
        recover i.succ (Ne.symm (Fin.succ_ne_zero i)) j
      have finspan (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (zr : ∀ i,dot (ref i) z=0)
          (zd : dot (v D) z=0) (zb : ∀ j i,dot (v (B j i)) z=0) :=
        full_normal_guard_orthogonal_zero Hd HdI V VI (fun i _=>HDo i) off z (normal z zw zr zb) (fun _=>zd)
      let Qh := fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t 0) 0
      have hyp : RelativeScoreTail (fun t=>dot (U t 0) (Z (τ t) D)) (fun t=>dot (Rf t 0) (Z (τ t) D)) K :=
        head.external_relative _ dg dc
      have hz : h=0 := sz
      have xx : x=(fun j=> -(c 0*v D j)) := ce'
      have defL := nested_fine_macro_deficit_limit (fun t=>U t 0) (fun t=>Z (τ t) D)
        (fun t=>Rf t 0) (fun t=>Z (τ t) D) Qh (fun t=>inv (τ t) D) K x (v D)
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (hz ▸ hL) (by simpa only [dz] using Lτ _ _ (iw _ dg)) xL (fun i=>Lτ _ _ (iv _ dg i)) hyp
      obtain ⟨η,es,z,za,zm,ed⟩ := activated_simplex_head_retunes_last_guard_seven b
        W W0 WL Z o good s K H Q S G sp fr C cg ci ref ri rw act σ ss Qh (fun _=>compact_weight_positive _ _)
        v ω D dg dc dz dp eD (c 0) cp0 B bg bc (fun i j=>Ne.symm (db i j)) bb bz l lp lz pb
        F fg fc (fun i=>Ne.symm (df i)) fb finspan (fun j=>by rw [←congrFun xx j]; exact gL j) (by rw [←xx]; exact defL) iw iv bzero fzero
      let J := appendReservedOwner C D
      have jc i : good (J i) := Fin.addCases (motive:=fun i=>good (J i))
        (fun j=>by simpa only [J,append_reserved_owner_left] using cg j)
        (fun j=>by simpa only [J,append_reserved_owner_right] using dg) i
      have jB i j k : J i≠B j k := Fin.addCases (motive:=fun i=>J i≠B j k)
        (fun i=>by simpa only [J,append_reserved_owner_left] using Ne.symm (bc j k i))
        (fun i=>by simpa only [J,append_reserved_owner_right] using db j k) i
      have jF i j : J i≠F j := Fin.addCases (motive:=fun i=>J i≠F j)
        (fun i=>by simpa only [J,append_reserved_owner_left] using Ne.symm (fc j i))
        (fun i=>by simpa only [J,append_reserved_owner_right] using df j) i
      exact stable_group_witness_from_head b good Z F J B jc bg jB bb jF (fun i j k=>Ne.symm (fb k i j))
        (fun t=>τ (η t)) (strict_steps_compose_sequences τ η ts es) z (fun t j=>(pb j).α (τ (η t))) za zm
        (fun t i j=>le_of_lt ((pb i).ap _ _)) (fun t j=>(pb j).am _) ed
    · have eq : (sel.pred hx).succ=sel := Fin.succ_pred _ _
      have z : (pb (sel.pred hx)).weight=0 := (congrArg Ω eq).trans sz
      have xeq : (pb (sel.pred hx)).val=(fun u=> -(c 0*v D u)) := (congrArg X eq).trans ce'
      refine finishRetained σ ss head pi (sel.pred hx) (c 0) cp0 z xeq (recover 0 hx) ?_ fzero
      intro i ne j
      apply recover i.succ _ j
      intro h
      exact ne (Fin.succ_inj.mp (h.symm.trans eq.symm))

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
