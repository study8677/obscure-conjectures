import AWGNStableGroupsAfterLastGuardSeven
import AWGNThreeGroupTargetWitness
import AWGNSimplexFamilyProbedMergeCompactPolar
import AWGNPreparedFamilyLimitingTargets
import AWGNFixedProbesZeroPreparedPacket
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem retained_simplex_consumes_last_guard_multi_closed_seven {m n a b c f r k t g : Nat} (coreArity : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (α : Nat→Fin (a+1)→R) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (ra : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*α t j/α t i) 0)
    (p : Fin r→Fin n) (loc : Fin r→Fin (a+1)) (pi : Function.Injective p)
    (po : ∀ i,o (p i)=A (loc i)) (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (a0 : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t)
      (coordinates (fun i=>Z t (A i)) (α t)) j) 0)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (D : CentroidBlock m) (dg : good D) (db : ∀ i,D≠B i) (da : ∀ i,D≠A i)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (dpB : ∀ j : Fin b,dot (v (B j.succ)) (v D)=0)
    (depB : CoordinateIndependent (fun j : Fin b=>v (B j.succ)))
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id) (bz : pb.weight=0)
    (rb : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (β : R) (βp : 0<β) (βeq : pb.val=(fun j=> -(β*v D j)))
    (arC : Fin c→Nat) (C : (i : Fin c)→Fin (arC i+1)→CentroidBlock m)
    (cg : ∀ i j,good (C i j)) (ca : ∀ i j k,C i j≠A k)
    (cb : ∀ i j k,C i j≠B k) (cd : ∀ i j,C i j≠D)
    (cc : ∀ i j,i≠j→∀ u w,C i u≠C j w)
    (pc : ∀ i,SimplexCompactCovering W W0 Z o good (C i) s K S v id)
    (c0 : ∀ i j,RealConverges (fun t=>orthogonalResidual (fun k=>W t ((pc i).p k)) ((pc i).h t)
      (coordinates (fun k=>Z t (C i k)) ((pc i).α t)) j) 0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fd : ∀ i,F i≠D) (fc : ∀ i j k,F i≠C j k)
    (f0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (Gcore : (i : Fin k)→Fin (coreArity i+1)→CentroidBlock m)
    (gg : ∀ i j,good (Gcore i j)) (gb : ∀ i j u,Gcore i j≠B u) (gd0 : ∀ i j,Gcore i j≠D)
    (gz : ∀ i j,ω (Gcore i j)=0)
    (l : (i : Fin k)→Fin (coreArity i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (Gcore i j)) (l i)=(fun _=>0))
    (DS : Fin t→CentroidBlock m) (DSm : ∀ i,good (DS i)) (DSz : ∀ i,ω (DS i)=0)
    (DSb : ∀ i j,DS i≠B j) (DSd : ∀ i,DS i≠D)
    (Aold : Fin g→CentroidBlock m) (Aoldg : ∀ i,good (Aold i))
    (AoldB : ∀ i j,Aold i≠B j) (AoldD : ∀ i,Aold i≠D)
    (Pold : SimplexCompactCovering W W0 Z o good Aold s K S v id)
    (wold : Pold.weight=0) (oldcoef : Fin t→R) (oldp : ∀ i,0<oldcoef i)
    (oldrep : Pold.val=(fun j=> -(coordinates (fun i=>v (DS i)) oldcoef j)))
    (span : ∀ x : Fin (n+7)→R,(∀ j,dot (W0 j) x=0)→
      (∀ j : Fin b,dot (v (B j.succ)) x=0)→dot (v D) x=0→
      (∀ i j,dot (v (Gcore i j)) x=0)→(∀ j,dot (v (DS j)) x=0)→x=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness (c+2) good Z F) := by
  classical
  intro inv iw iv
  let D₁ : Fin 1→CentroidBlock m := fun _=>D
  let B' := appendReservedOwner B D
  let E := joinVectors (fun j : Fin b=>v (B j.succ)) (fun _ : Fin 1=>v D)
  have EI : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _ depB
    (one_row_independent_of_positive _ dp) (fun j _=>dpB j)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geo.2.1 _ dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have EW i j : dot (W0 i) (E j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E j)=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using norm _ (bg j.succ) i)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_right] using norm _ dg i) j
  have bI : Function.Injective B' := append_reserved_owner_injective _ _ bi (fun j=>Ne.symm (db j))
  have bp : pb.val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>β) j)) := by
    rw [βeq]
    funext j;unfold coordinates
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨act⟩ := physical_simplex_first_regular_activation W W0 geo.1 WL Z o good s K H Q S G fr K0 sp
    B D₁ bg (fun _=>dg) bI v pb bz rb 0 (fun j : Fin b=>j.succ) (fun _=>β) (fun _=>βp) bp EI EW
    (fun _ j=>iv _ dg j) (fun _=>by simpa only [dz] using iw _ dg) (fun _=>db)
  let ψ := act.σ
  have ps := act.ss
  let Lψ := fun (X : Nat→R) (d : R) (l : RealConverges X d)=>limit_along_strict_steps X d l ψ ps
  let frψ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ψ ps fr
  have bg' j : good (B' j) := Fin.addCases (motive:=fun j=>good (B' j))
    (fun j=>by simpa only [B',append_reserved_owner_left] using bg j)
    (fun j=>by simpa only [B',append_reserved_owner_right] using dg) j
  have disB Y (b : ∀ j,Y≠B j) (d : Y≠D) j : Y≠B' j := Fin.addCases (motive:=fun j=>Y≠B' j)
    (fun j=>by simpa only [B',append_reserved_owner_left] using b j)
    (fun j=>by simpa only [B',append_reserved_owner_right] using d) j
  obtain ⟨rq,rp,rloc,rpo,rpi,rco,_,rhp⟩ :=
    selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o B' (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,h,x,h0,mass,xW,xE,xB,xDS,hL,xL,loss,axis,coeff,coeff0,coeffL,loss0,axis0,lossL,axisL,cross,ax,budget,glob⟩ :=
    simplex_family_probed_merge_compact_polar coreArity
    (fun t=>W (ψ t)) W0 (fun i j=>Lψ _ _ (WL i j)) (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K H Q S G
    (fun t=>sp (ψ t)) frψ B' bg' (fun _ _ h=>bI h) rp rloc rpi rpo rco (fun t=>rhp (ψ t))
    act.θ act.tp act.tm act.rate E Gcore gg (fun i j=>disB _ (gb i j) (gd0 i j))
    v ω gz l lp lz DS DSm (fun i=>disB _ (DSb i) (DSd i)) DSz act.probe
    (fun D h=>Lψ _ _ (iw D h)) (fun D h j=>Lψ _ _ (iv D h j))
  let τ := fun t=>ψ (σ t)
  have ts := strict_steps_compose_sequences ψ σ ps ss
  let Lτ := fun (X : Nat→R) (d : R) (l : RealConverges X d)=>limit_along_strict_steps X d l τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let PB : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S B'
      (fun t=>act.θ (σ t)) :=
    ⟨rq,rp,rloc,rpo,(fun t=>rhp (τ t)),loss,axis,coeff,loss0,axis0,coeff0,lossL,axisL,coeffL,cross,ax,budget⟩
  have hz : h≠0 := by
    intro zero
    let Pτ := (Pold.rebase τ ts).asCrossBudget (fun t=>sp (τ t))
    let oldU := fun t=>coordinates (fun j=>Z (τ t) (Aold j)) (Pold.α (τ t))
    let oldP := fun t=>orthogonalResidual (fun i=>W (τ t) (Pold.p i)) (Pold.h (τ t)) (oldU t)
    let newU := fun t=>coordinates (fun i=>Z (τ t) (B' i)) (act.θ (σ t))
    let newP := fun t=>orthogonalResidual (fun i=>W (τ t) (PB.p i)) (PB.hp t) (newU t)
    let u := fun t=>compactSiteWeight (fun _ : Fin 1=>oldP t) 0
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>newP t) 0
    have rel : RelativeScoreTail (fun t=>dot (newU t) (oldU t)) (fun t=>dot (newP t) (oldP t)) K :=
      two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
        (fun t=>sp (τ t)) K S B' Aold Aoldg (fun i=>disB _ (AoldB i) (AoldD i))
        (fun t=>act.θ (σ t)) (fun t=>Pold.α (τ t)) (fun t i=>le_of_lt (Pold.ap _ i)) (fun t=>Pold.am _)
        PB Pτ
    have ww : RealConverges w 0 := zero ▸ hL
    have uw : RealConverges u 0 := wold ▸ Lτ _ _ Pold.weightL
    have yl j : RealConverges (fun t=>u t*oldP t j) (Pold.val j) := Lτ _ _ (Pold.valL j)
    have less := normalized_relative_pair_score_nonpositive _ newP oldP w u K 0 0 x Pold.val rel
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      ww uw (by rw [AwgnFieldToolkit.zero_mul]) xL yl
    let prod := fun j=>oldcoef j*(-dot (v (DS j)) x)
    have nonneg j : 0≤prod j := AwgnFieldToolkit.mul_nonneg (le_of_lt (oldp j))
      (by have h:=xDS j;grind only)
    have eq : dot x Pold.val=finSum prod := by
      rw [oldrep,show (fun j=> -(coordinates (fun i=>v (DS i)) oldcoef j))=
        (fun j=>(-1:R)*coordinates (fun i=>v (DS i)) oldcoef j) by funext j;grind only,
        dot_scale_right_real,AwgnFieldProjection.dot_coordinates,←AwgnFieldProjection.finSum_scale]
      congr 1
      funext j
      rw [AwgnFieldProjection.dot_comm x]
      dsimp [prod]
      grind only
    have zp j : dot (v (DS j)) x=0 := by
      have le := finite_sum_entry_le prod nonneg j
      rw [←eq] at le
      have z : prod j=0 := by have h:=nonneg j;grind only
      change oldcoef j*(-dot (v (DS j)) x)=0 at z
      have inv := AwgnFieldToolkit.div_mul_cancel (a:=1) (show oldcoef j≠0 by have h:=oldp j;grind only)
      have Q := congrArg (fun u:R=>u*(1/oldcoef j)) z
      grind only
    have xx := span x xW
      (fun i=>by simpa only [E,joinVectors,Fin.addCases_left] using xE (Fin.castAdd 1 i))
      (by simpa only [E,joinVectors,Fin.addCases_right] using xE (Fin.natAdd b (0:Fin 1))) xB zp
    have D : coordSize x=0 := by rw [xx];simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rw [zero,D,AwgnFieldToolkit.add_zero] at mass
    grind only
  have hpos : 0<h := by grind only
  have bL j : RealConverges (fun t=>orthogonalResidual (fun i=>W (τ t) (PB.p i)) (PB.hp t)
      (coordinates (fun i=>Z (τ t) (B' i)) (act.θ (σ t))) j) (x j/h) :=
    recovery_limit_when_weight_positive _ _ _ _ hpos hL (xL j)
  obtain ⟨J,PA,old⟩ := prepare_block_cross_budget_on_given_owner_cover
    (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G (fun t=>sp (τ t)) frτ
    A ag ai p loc pi po (fun t=>hp (τ t)) (fun t=>α (τ t)) (fun t=>ap (τ t)) (fun t=>am (τ t))
    (fun i j=>Lτ _ _ (ra i j))
  let δ := fun t=>t+J
  have ds : StrictSteps δ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let χ := fun t=>τ (δ t)
  have cs := strict_steps_compose_sequences τ δ ts ds
  let Lχ := fun (X : Nat→R) (d : R) (l : RealConverges X d)=>limit_along_strict_steps X d l χ cs
  let Lδ := fun (X : Nat→R) (d : R) (l : RealConverges X d)=>limit_along_strict_steps X d l δ ds
  let B₂ := PB.alongPreparedFamily δ ds
  let C₂ := fun i=>((pc i).rebase χ cs).asCrossBudget (fun t=>sp (χ t))
  let baseArity : Fin (c+2)→Nat := Fin.cases a (Fin.cases (b+1) arC)
  let sizes : Fin (c+2)→Nat := fun i=>baseArity i+1
  let atoms : (i : Fin (c+2))→Fin (sizes i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (sizes i)→CentroidBlock m) A
      (Fin.cases (motive:=fun i=>Fin (sizes i.succ)→CentroidBlock m) B' C)
  let ww : Nat→(i : Fin (c+2))→Fin (sizes i)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (sizes i)→R) (α (χ t))
      (Fin.cases (motive:=fun i=>Fin (sizes i.succ)→R) (act.θ (σ (δ t))) (fun i=>(pc i).α (χ t)))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (χ t)) (fun t=>Z (χ t)) o good
      (fun t=>s (χ t)) K S (atoms i) (fun t=>ww t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>ww t i))
      PA (Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i.succ) (fun t=>ww t i.succ))
      B₂ C₂)
  have aZ j : RealConverges (fun t=>orthogonalResidual (fun i=>W (χ t) (PA.p i)) (PA.hp t)
      (coordinates (fun i=>Z (χ t) (A i)) (α (χ t))) j) 0 := by
    have eq t : orthogonalResidual (fun i=>W (χ t) (PA.p i)) (PA.hp t)
        (coordinates (fun i=>Z (χ t) (A i)) (α (χ t))) j=
        orthogonalResidual (fun i=>W (χ t) (p i)) (hp (χ t)) (coordinates (fun i=>Z (χ t) (A i)) (α (χ t))) j :=
      congrFun (old t _) j
    simpa only [eq] using Lχ _ _ (a0 j)
  have sm i : ∀ j,good (atoms i j) :=
    Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) ag
      (Fin.cases (motive:=fun i=>∀ j,good (atoms i.succ j)) bg' cg) i
  have wp t i : ∀ j,0≤ww t i j :=
    Fin.cases (motive:=fun i=>∀ j,0≤ww t i j) (fun j=>le_of_lt (ap _ j))
      (Fin.cases (motive:=fun i=>∀ j,0≤ww t i.succ j) (fun j=>le_of_lt (act.tp _ j)) (fun i j=>le_of_lt ((pc i).ap _ j))) i
  have wm t i : finSum (ww t i)=1 :=
    Fin.cases (motive:=fun i=>finSum (ww t i)=1) (am _)
      (Fin.cases (motive:=fun i=>finSum (ww t i.succ)=1) (act.tm _) (fun i=>(pc i).am _)) i
  have ba' i j : B' i≠A j := Ne.symm (disB _ (fun u=>Ne.symm (ba u j)) (Ne.symm (da j)) i)
  have cb' i j k : C i j≠B' k := disB _ (cb i j) (cd i j) k
  have dis i j (ne : i≠j) : ∀ x y,atoms i x≠atoms j y := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ x y,atoms i x≠atoms j y) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ x y,atoms 0 x≠atoms j y)
        (fun h=>(h rfl).elim)
        (fun j=>Fin.cases (motive:=fun j=>0≠j.succ→∀ x y,atoms 0 x≠atoms j.succ y)
          (fun _ x y=>Ne.symm (ba' y x)) (fun i _ x y=>Ne.symm (ca i y x)) j) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ x y,atoms i.succ x≠atoms j y) ?_ ?_ j
      · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ x y,atoms i.succ x≠atoms 0 y)
          (fun _=>ba') (fun i _=>ca i) i
      · intro j
        refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ x y,atoms i.succ x≠atoms j.succ y) ?_ ?_ i
        · exact Fin.cases (motive:=fun j=>(0:Fin (c+1)).succ≠j.succ→∀ x y,atoms (0:Fin (c+1)).succ x≠atoms j.succ y)
            (fun h=>(h rfl).elim) (fun i _ x y=>Ne.symm (cb' i y x)) j
        · intro i
          exact Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ x y,atoms i.succ.succ x≠atoms j.succ y)
            (fun _=>cb' i) (fun j h=>cc i j (fun e=>h (congrArg (fun k : Fin c=>k.succ.succ) e))) j
  have fdis i j : ∀ u,F i≠atoms j u :=
    Fin.cases (motive:=fun j=>∀ u,F i≠atoms j u) (fa i)
      (fun j=>Fin.cases (motive:=fun j=>∀ u,F i≠atoms j.succ u) (disB _ (fb i) (fd i)) (fc i) j) j
  let val : Fin (c+2)→Fin (n+7)→R := Fin.cases (fun _=>0) (Fin.cases (fun j=>x j/h) (fun _ _=>0))
  have z i j : RealConverges (fun t=>orthogonalResidual (fun k=>W (χ t) ((prep i).p k)) ((prep i).hp t)
      (coordinates (fun k=>Z (χ t) (atoms i k)) (ww t i)) j) (val i j) := by
    exact Fin.cases (motive:=fun i=>RealConverges (fun t=>orthogonalResidual (fun k=>W (χ t) ((prep i).p k)) ((prep i).hp t)
      (coordinates (fun k=>Z (χ t) (atoms i k)) (ww t i)) j) (val i j))
      (aZ j) (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>orthogonalResidual (fun k=>W (χ t) ((prep i.succ).p k)) ((prep i.succ).hp t)
        (coordinates (fun k=>Z (χ t) (atoms i.succ k)) (ww t i.succ)) j) (val i.succ j))
        (Lδ _ _ (bL j)) (fun i=>Lχ _ _ (c0 i j)) i) i
  let u : Fin (c+2+f)→Fin (n+7)→R := Fin.addCases val (fun _ _=>0)
  have up i j (ne : i≠j) : 0≤dot (u i) (u j) := by
    have haszero k (h : k≠Fin.castAdd f (1:Fin (c+2))) : u k=(fun _=>0) := by
      revert h
      refine Fin.addCases (motive:=fun k=>k≠Fin.castAdd f (1:Fin (c+2))→u k=(fun _=>0)) ?_ ?_ k
      · intro a
        refine Fin.cases (motive:=fun a=>Fin.castAdd f a≠Fin.castAdd f (1:Fin (c+2))→u (Fin.castAdd f a)=(fun _=>0))
          (fun _=>rfl) ?_ a
        intro a
        refine Fin.cases (motive:=fun a=>Fin.castAdd f a.succ≠Fin.castAdd f (1:Fin (c+2))→u (Fin.castAdd f a.succ)=(fun _=>0))
          (fun h=>(h rfl).elim) (fun j _=>by simp only [u,val,Fin.addCases_left,Fin.cases_succ]) a
      · intro j _
        simp only [u,Fin.addCases_right]
    by_cases i0 : i=Fin.castAdd f (1:Fin (c+2))
    · have j0 : j≠Fin.castAdd f (1:Fin (c+2)) := fun e=>ne (i0.trans e.symm)
      rw [haszero j j0,AwgnFieldProjection.dot_zero_right]
      exact AwgnFieldToolkit.le_refl
    · rw [haszero i i0,AwgnFieldProjection.dot_comm,AwgnFieldProjection.dot_zero_right];exact AwgnFieldToolkit.le_refl
  have ed := prepared_block_family_limiting_nonnegative_target_edges sizes (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t))
    K S (fun t=>sp (χ t)) atoms sm dis ww wp wm prep F fg fdis
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (χ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    val (fun _=>fun _=>0) (fun i j=>Lχ _ _ (f0 i j)) z up
  exact ⟨⟨χ,cs,baseArity,atoms,sm,dis,(fun i j k=>Ne.symm (fdis k i j)),ww,wp,wm,ed⟩⟩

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
