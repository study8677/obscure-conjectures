import AWGNHeightEightWitnessUnbase
import AWGNPhysicalLocalCalibratedCenteredFamilyTerminalSeven
import AWGNHistoricalTwoPairsGuardLayout
import AWGNPhysicalHistoryTwoCenteredPairsTerminal
import AWGNPhysicalFlatCenteredInput

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 39000000 in
theorem physical_history_two_pairs_guard_terminal_seven {m n f a e : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L W0 ω v σ) (xz : X.weight=0)
    (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (B : Fin 2→Fin 2→CentroidBlock m)
    (bg : ∀ i j,B i j∈base) (bi : ∀ i,Function.Injective (B i))
    (ba : ∀ i j k,B i j≠A k) (bd : ∀ i j,i≠j→∀ a b,B i a≠B j b)
    (p : ∀ i,SimplexCompactCovering W W0 Z o (fun D=>D∈base) (B i) s K S v id)
    (P : ∀ i,CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) (B i) s K H Q S G fr v (p i))
    (pz : ∀ i,(p i).weight=0)
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ i,D≠A i) (db : ∀ i j,D≠B i j) (dz : ω D=0)
    (r : Fin 3→R) (rp : ∀ i,0<r i)
    (op : coordinates (Fin.addCases (fun i=>(p i).val) (fun _ : Fin 1=>v D)) r=(fun j=> -(X.val j)))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j a,F i≠B j a) (fd : ∀ i,F i≠D)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : 3+(e+2)=7)
    (ei : CoordinateIndependent (joinVectors (Fin.addCases (fun i=>(p i).val) (fun _ : Fin 1=>v D))
        (joinVectors E (fun i=>v (B i 1)))))
    (ew : ∀ i j,dot (W0 i) (joinVectors (Fin.addCases (fun i=>(p i).val) (fun _ : Fin 1=>v D))
        (joinVectors E (fun i=>v (B i 1))) j)=0)
    (ey : ∀ i j,dot (joinVectors (Fin.addCases (fun i=>(p i).val) (fun _ : Fin 1=>v D))
        (joinVectors E (fun i=>v (B i 1))) i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  classical
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let tr := fun (u : Nat→R) (x : R) (h : RealConverges u x)=>limit_along_strict_steps u x h τ ts
  let good := fun D=>D∈base
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let fr' := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let M0 := entryJoin3 A (B 0) (B 1)
  let M := appendReservedOwner M0 D
  let ar := historicalTwoPairsGuardArity a
  let ix := historicalTwoPairsGuardIndex a
  let group := historicalTwoPairsGuardGroup a
  let C : (k : Fin 4)→Fin (ar k+1)→CentroidBlock m :=
    Fin.addCases (m:=3) (n:=1) (motive:=fun k=>Fin (ar k+1)→CentroidBlock m)
      (fun k j=>Fin.cases (motive:=fun k=>Fin (historicalTwoPairSize (a+1) k)→CentroidBlock m) A B k
        (Fin.cast (historicalTwoPairsGuardSize_left a k) j))
      (fun _ _=>D)
  have mIx k j : M (ix k j)=C k j := by
    revert j
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun k=>∀ j,M (ix k j)=C k j) ?_ ?_ k
    · intro k j
      simp only [ix,C,historicalTwoPairsGuardIndex,Fin.addCases_left,M,append_reserved_owner_left]
      generalize Fin.cast (historicalTwoPairsGuardSize_left a k) j = z
      revert z
      refine Fin.cases (motive:=fun k=>∀ (z : Fin (historicalTwoPairSize (a+1) k)),
        M0 (historicalTwoPairIndex (a+1) k z)=
          Fin.cases (motive:=fun k=>Fin (historicalTwoPairSize (a+1) k)→CentroidBlock m) A B k z) ?_ ?_ k
      · intro z;exact entryJoin3_left _ _ _ z
      · intro k
        have h : k=0 ∨ k=1 := (by decide : ∀ k : Fin 2,k=0 ∨ k=1) k
        rcases h with rfl|rfl
        · intro z;exact entryJoin3_middle _ _ _ z
        · intro z;exact entryJoin3_right _ _ _ z
    · intro k j
      simp only [ix,C,historicalTwoPairsGuardIndex,Fin.addCases_right,M,append_reserved_owner_right]
  have idx_back0 i : ∃ k j,ix k j=i := historicalTwoPairsGuardIndex_cover a i
  let pc i := (p i).rebase τ ts
  let P' i := (P i).along τ ts
  let G0 := X.centeredRateGroup L σ ss xz
  let G1 i := (PhysicalFlatCenteredGroup.ofCovering (pc i) (P' i) (pz i) (bg i) (bi i) K0).rateGroup
  have proj : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*
      orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t D) j) (v D j) :=
    (physical_union_normalized_limits W W0 WL Z o good s K H Q S G fr (p 0).p id (fun _ _ h=>h)
      (fun i=>⟨(p 0).p i,rfl⟩) (p 0).h fr.2.2.2.2.2.2.2.1
      (fun t=>coordinates (fun i=>Z t (B 0 i)) ((p 0).α t))
      (P 0).w (p 0).val (p 0).Wval (P 0).ownMacroL).2 D dg (v D) (iv D dg)
  let Gd := (PhysicalFlatCenteredGroup.ofSingleton (fr:=fr') D dg (tr _ _ (dz ▸ iw D dg))
    (fun j=>tr _ _ (iv D dg j)) (fun j=>tr _ _ (proj j))).rateGroup
  have C0 : C 0=A := rfl
  have C1 : C 1=B 0 := by funext j;exact congrArg (B 0) (Fin.ext rfl)
  have C2 : C 2=B 1 := by funext j;exact congrArg (B 1) (Fin.ext rfl)
  have C3 : C 3=(fun _=>D) := rfl
  have cases4 (k : Fin 4) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := (by decide : ∀ k : Fin 4,k=0 ∨ k=1 ∨ k=2 ∨ k=3) k
  -- The groups and their compact representatives are definitionally the ordered four labels.
  let G' (k : Fin 4) : PhysicalCenteredRateGroup W' Z' o good (C k) s' K H Q S G fr' := by
    refine Fin.cases (motive:=fun k=>PhysicalCenteredRateGroup W' Z' o good (C k) s' K H Q S G fr') G0 ?_ k
    refine Fin.cases (motive:=fun k=>PhysicalCenteredRateGroup W' Z' o good (C k.succ) s' K H Q S G fr') (G1 0) ?_
    refine Fin.cases (motive:=fun k=>PhysicalCenteredRateGroup W' Z' o good (C k.succ.succ) s' K H Q S G fr') (G1 1) (fun k=>by have h : k=0 := Subsingleton.elim _ _;subst k;exact Gd)
  let val : Fin 3→Fin (n+7)→R := Fin.addCases (m:=2) (n:=1) (fun i=>(p i).val) (fun _ : Fin 1=>v D)
  have gl i : (G' i.succ).head=val i := by
    have c : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2) i
    rcases c with rfl|rfl|rfl <;> rfl
  have gz : (G' 0).head=X.val := rfl
  have cg k : ∀ j,C k j∈base := by
    rcases cases4 k with rfl|rfl|rfl|rfl
    · exact ag
    · exact bg 0
    · exact bg 1
    · exact fun _=>dg
  have ci k : Function.Injective (C k) := by
    rcases cases4 k with rfl|rfl|rfl|rfl
    · exact ai
    · exact bi 0
    · exact bi 1
    · intro x y _
      have tx : x.val<1 := by have h:=x.isLt; simpa only [ar,historicalTwoPairsGuardArity,show (3:Fin 4)=Fin.natAdd 3 (0:Fin 1) from Fin.ext rfl,Fin.addCases_right,Nat.zero_add] using h
      have ty : y.val<1 := by have h:=y.isLt; simpa only [ar,historicalTwoPairsGuardArity,show (3:Fin 4)=Fin.natAdd 3 (0:Fin 1) from Fin.ext rfl,Fin.addCases_right,Nat.zero_add] using h
      exact Fin.ext (by omega)
  have dis k l : k≠l→∀ i j,C k i≠C l j := by
    rcases cases4 k with rfl|rfl|rfl|rfl <;> rcases cases4 l with rfl|rfl|rfl|rfl
    any_goals exact fun h=>(h rfl).elim
    · exact fun _ a b=>Ne.symm (ba 0 b a)
    · exact fun _ a b=>Ne.symm (ba 1 b a)
    · exact fun _ a _=>Ne.symm (da a)
    · exact fun _=>ba 0
    · exact fun _=>bd 0 1 (by decide)
    · exact fun _ a _=>Ne.symm (db 0 a)
    · exact fun _=>ba 1
    · exact fun _=>bd 1 0 (by decide)
    · exact fun _ a _=>Ne.symm (db 1 a)
    · exact fun _ _ a=>da a
    · exact fun _ _ a=>db 0 a
    · exact fun _ _ a=>db 1 a
  have mg i : M i∈base := by
    obtain ⟨k,j,rfl⟩ := idx_back0 i
    rw [mIx]
    exact cg k j
  have mi : Function.Injective M := by
    intro i j h
    obtain ⟨k,u,rfl⟩ := idx_back0 i
    obtain ⟨l,v,rfl⟩ := idx_back0 j
    rw [mIx,mIx] at h
    by_cases e : k=l
    · subst l;rw [ci k h]
    · exact (dis k l e u v h).elim
  have mf i j : F i≠M j := by
    obtain ⟨k,u,rfl⟩ := idx_back0 j
    rw [mIx]
    rcases cases4 k with rfl|rfl|rfl|rfl
    · exact fa i u
    · exact fb i 0 u
    · exact fb i 1 u
    · exact fd i
  let slot i := Fin.cast (congrArg (fun k=>ar k+1) (show Classical.choose (idx_back0 i)=group i from
    (historicalTwoPairsGuardGroup_index a _ _).symm.trans (congrArg group (Classical.choose_spec (Classical.choose_spec (idx_back0 i))))))
    (Classical.choose (Classical.choose_spec (idx_back0 i)))
  have back i : ix (group i) (slot i)=i := by
    have e : ∃ k j,ix k j=i := idx_back0 i
    let k := Classical.choose e
    let u := Classical.choose (Classical.choose_spec e)
    have hu : ix k u=i := Classical.choose_spec (Classical.choose_spec e)
    have eq : k=group i := (historicalTwoPairsGuardGroup_index a k u).symm.trans (congrArg group hu)
    have hh (l : Fin 4) (he : k=l) : ix l (Fin.cast (congrArg (fun k=>ar k+1) he) u)=i := by
      subst l;exact hu
    exact hh _ eq
  let V := fun t k=>coordinates (fun j=>Z' t (C k j)) ((G' k).α t)
  have rel k l (ne : k≠l) : RelativeScoreTail (fun t=>dot (V t k) (V t l))
      (fun t=>dot ((G' k).own t) ((G' l).own t)) K := by
    have xB (j : Fin 2) : RelativeScoreTail (fun t=>dot (V t 0) (V t (Fin.castAdd 1 j.succ)))
        (fun t=>dot ((G' 0).own t) ((G' (Fin.castAdd 1 j.succ)).own t)) K := by
      have e : j=0 ∨ j=1 := (by decide : ∀ j : Fin 2,j=0 ∨ j=1) j
      rcases e with rfl|rfl
      · exact two_prepared_blocks_relative_score W' Z' o good s' (fun t=>sp (τ t)) K S A (B 0) (bg 0)
          (ba 0) (fun t=>L.θ (σ t)) (pc 0).α (fun t a=>le_of_lt ((pc 0).ap t a)) (pc 0).am
          X.block ((pc 0).asPrepared (fun t=>sp (τ t)))
      · exact two_prepared_blocks_relative_score W' Z' o good s' (fun t=>sp (τ t)) K S A (B 1) (bg 1)
          (ba 1) (fun t=>L.θ (σ t)) (pc 1).α (fun t a=>le_of_lt ((pc 1).ap t a)) (pc 1).am
          X.block ((pc 1).asPrepared (fun t=>sp (τ t)))
    have pairRel : RelativeScoreTail (fun t=>dot (V t 1) (V t 2))
        (fun t=>dot ((G' 1).own t) ((G' 2).own t)) K :=
      two_prepared_blocks_relative_score W' Z' o good s' (fun t=>sp (τ t)) K S (B 0) (B 1) (bg 1)
        (bd 1 0 (by decide)) (pc 0).α (pc 1).α (fun t a=>le_of_lt ((pc 1).ap t a)) (pc 1).am
        ((pc 0).asPrepared (fun t=>sp (τ t))) ((pc 1).asPrepared (fun t=>sp (τ t)))
    have guardV t : V t 3=Z' t D := PhysicalFlatCenteredInput.singleton_coordinates _
    have guard0 : RelativeScoreTail (fun t=>dot (V t 0) (V t 3))
        (fun t=>dot ((G' 0).own t) ((G' 3).own t)) K := by
      simp only [guardV]
      exact X.block.external_relative D dg da
    have guard1 : RelativeScoreTail (fun t=>dot (V t 1) (V t 3))
        (fun t=>dot ((G' 1).own t) ((G' 3).own t)) K := by
      simp only [guardV]
      exact ((pc 0).asPrepared (fun t=>sp (τ t))).external_relative D dg (db 0)
    have guard2 : RelativeScoreTail (fun t=>dot (V t 2) (V t 3))
        (fun t=>dot ((G' 2).own t) ((G' 3).own t)) K := by
      simp only [guardV]
      exact ((pc 1).asPrepared (fun t=>sp (τ t))).external_relative D dg (db 1)
    rcases cases4 k with rfl|rfl|rfl|rfl <;> rcases cases4 l with rfl|rfl|rfl|rfl
    any_goals exact (ne rfl).elim
    · exact xB 0
    · exact xB 1
    · exact guard0
    · exact relative_score_tail_swap_dot _ _ _ _ _ (xB 0)
    · exact pairRel
    · exact guard1
    · exact relative_score_tail_swap_dot _ _ _ _ _ (xB 1)
    · exact relative_score_tail_swap_dot _ _ _ _ _ pairRel
    · exact guard2
    · exact relative_score_tail_swap_dot _ _ _ _ _ guard0
    · exact relative_score_tail_swap_dot _ _ _ _ _ guard1
    · exact relative_score_tail_swap_dot _ _ _ _ _ guard2
  let T := joinVectors E (fun i=>v (B i 1))
  let tg : Fin (e+2)→Fin 4 := Fin.addCases (m:=e) (n:=2) (fun _ : Fin e=>0) (fun i : Fin 2=>Fin.castAdd 1 i.succ)
  let cA t j := L.Cal (σ t) j
  let cB t k (i : Fin 2) := if i=1 then compactSiteWeight (fun _ : Fin 1=>Z' t (B k 1)) 0 else 0
  have ta j : ar (tg (Fin.castAdd 2 j))+1=a+1 := by simp only [tg,Fin.addCases_left]; rfl
  have tb (j : Fin 2) : ar (tg (Fin.natAdd e j))+1=2 := by
    simp only [tg,Fin.addCases_right]
    rw [historicalTwoPairsGuardSize_left]
    rfl
  let cal (t : Nat) (j : Fin (e+2)) : Fin (ar (tg j)+1)→R :=
    Fin.addCases (motive:=fun j=>Fin (ar (tg j)+1)→R)
      (fun j i=>cA t j (Fin.cast (ta j) i))
      (fun j i=>cB t j (Fin.cast (tb j) i)) j
  have ca0 t j : cal t (Fin.castAdd 2 j)=(fun i=>cA t j (Fin.cast (ta j) i)) := Fin.addCases_left j
  have ca1 t j : cal t (Fin.natAdd e j)=(fun i=>cB t j (Fin.cast (tb j) i)) := Fin.addCases_right j
  have cBlim k j : RealConverges (fun t=>coordinates (fun i=>orthogonalResidual (W' t)
      (fr.2.2.2.2.2.2.2.1 (τ t)) (Z' t (B k i))) (cB t k) j) (v (B k 1) j) := by
    let U' := fun t i=>orthogonalResidual (W' t) (fr.2.2.2.2.2.2.2.1 (τ t)) (Z' t (B k i))
    have eq t : coordinates (U' t) (cB t k) j=compactSiteWeight (fun _ : Fin 1=>Z' t (B k 1)) 0*U' t 1 j := by
      unfold coordinates
      have e : (fun i=>cB t k i*U' t i j)=(fun i=>if i=1 then compactSiteWeight (fun _ : Fin 1=>Z' t (B k 1)) 0*U' t i j else 0) := by
        funext i
        by_cases h : i=1 <;> simp only [cB,h,ite_true,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    change RealConverges (fun t=>coordinates (U' t) (cB t k) j) (v (B k 1) j)
    simpa only [eq,U'] using tr _ _ ((P k).rawScaledL 1 j)
  have tga j : tg (Fin.castAdd 2 j)=0 := Fin.addCases_left j
  have tgb (j : Fin 2) : tg (Fin.natAdd e j)=Fin.castAdd 1 j.succ := Fin.addCases_right j
  have lcast {k l : Fin 4} (h : k=l) (c : Nat→Fin (ar l+1)→R) u v :
      RealConverges (fun t=>coordinates
        (fun a=>orthogonalResidual (W' t) (fr'.2.2.2.2.2.2.2.1 t) (Z' t (C l a))) (c t) u) v →
      RealConverges (fun t=>coordinates
        (fun a=>orthogonalResidual (W' t) (fr'.2.2.2.2.2.2.2.1 t) (Z' t (C k a)))
        (fun a=>c t (Fin.cast (congrArg (fun k=>ar k+1) h) a)) u) v := by
    subst l
    exact fun h=>h
  have calL j u : RealConverges (fun t=>coordinates
      (fun a=>orthogonalResidual (W' t) (fr'.2.2.2.2.2.2.2.1 t) (Z' t (C (tg j) a))) (cal t j) u) (T j u) := by
    refine Fin.addCases (motive:=fun j=>RealConverges (fun t=>coordinates
      (fun a=>orthogonalResidual (W' t) (fr'.2.2.2.2.2.2.2.1 t) (Z' t (C (tg j) a))) (cal t j) u) (T j u)) ?_ ?_ j
    · intro j
      have q := lcast (tga j) (fun t=>cA t j) u (E j u) (limit_along_strict_steps _ _ (L.cL j u) σ ss)
      rw [show T (Fin.castAdd 2 j) u=E j u from congrFun (Fin.addCases_left j) u]
      simp only [ca0]
      exact q
    · intro j
      have cc : j=0 ∨ j=1 := (by decide : ∀ j : Fin 2,j=0 ∨ j=1) j
      rcases cc with rfl|rfl
      · have q := lcast (tgb 0) (fun t=>cB t 0) u (v (B 0 1) u) (cBlim 0 u)
        rw [show T (Fin.natAdd e (0:Fin 2)) u=v (B 0 1) u from congrFun (Fin.addCases_right (0:Fin 2)) u]
        simp only [ca1]
        exact q
      · have q := lcast (tgb 1) (fun t=>cB t 1) u (v (B 1 1) u) (cBlim 1 u)
        rw [show T (Fin.natAdd e (1:Fin 2)) u=v (B 1 1) u from congrFun (Fin.addCases_right (1:Fin 2)) u]
        simp only [ca1]
        exact q
  have roomA j i : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (cA t j i/(L.g (σ t)*L.θ (σ t) i))≤C := by
    obtain ⟨C,z,N,H⟩ := L.cRoom j i
    exact ⟨C,z,N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  have xn : ∃ j,X.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : X.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    have mass := X.mass
    rw [eq,xz] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  obtain ⟨j,jn⟩ := xn
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>orthogonalResidual (W' t)
    (fr'.2.2.2.2.2.2.2.1 t) (coordinates (fun i=>Z' t (A i)) (L.θ (σ t))) j)
    (fun t=>L.g (σ t)) (G' 0).w (X.val j) jn (G' 0).wp
    (limit_along_strict_steps _ _ (L.small j) σ ss) (X.global j)
  have bounds := many_atom_signed_room_refine cA (fun t=>L.g (σ t)) (G' 0).w (fun t=>L.θ (σ t))
    (fun t=>L.gp (σ t)) (G' 0).wp (fun t=>L.tp (σ t)) gap roomA
  have cBroom q i : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (cB t q i/((P q).w (τ t)*(p q).α (τ t) i))≤C := by
    by_cases h : i=1
    · subst i
      obtain ⟨N,Q⟩ := tr _ _ ((P q).fine 1) 1 (by grind only)
      refine ⟨1,by grind only,N,fun t ht=>?_⟩
      have z := Q t ht
      simp only [cB,ite_true]
      unfold realAbs
      split <;> grind only
    · refine ⟨0,by grind only,0,fun t _=>?_⟩
      have p0 := AwgnFieldToolkit.mul_pos ((P q).wp (τ t)) ((p q).ap (τ t) i)
      have z := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) (show (P q).w (τ t)*(p q).α (τ t) i≠0 by grind only)
      simp only [cB,h,ite_false,show (0:R)/((P q).w (τ t)*(p q).α (τ t) i)=0 by grind only]
      unfold realAbs
      split <;> grind only
  have bcast {k l : Fin 4} (h : k=l) (c : Nat→Fin (ar l+1)→R) (i : Fin (ar k+1)) :
      (∃ C : R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs
        (c t (Fin.cast (congrArg (fun k=>ar k+1) h) i)/((G' l).w t*(G' l).α t (Fin.cast (congrArg (fun k=>ar k+1) h) i)))≤C) →
      ∃ C : R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs
        (c t (Fin.cast (congrArg (fun k=>ar k+1) h) i)/((G' k).w t*(G' k).α t i))≤C := by subst l;exact fun h=>h
  have calBound j : ∀ i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs
      (cal t j i/((G' (tg j)).w t*(G' (tg j)).α t i))≤C := by
    refine Fin.addCases (motive:=fun j=>∀ i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs
      (cal t j i/((G' (tg j)).w t*(G' (tg j)).α t i))≤C) ?_ ?_ j
    · intro j i
      have q := bcast (tga j) (fun t=>cA t j) i ⟨2,by grind only,(bounds j (Fin.cast (ta j) i)).2⟩
      simp only [ca0]
      exact q
    · intro j i
      have cc : j=0 ∨ j=1 := (by decide : ∀ j : Fin 2,j=0 ∨ j=1) j
      rcases cc with rfl|rfl
      · have q := bcast (tgb 0) (fun t=>cB t 0) i (cBroom 0 (Fin.cast (tb 0) i))
        simp only [ca1]
        exact q
      · have q := bcast (tgb 1) (fun t=>cB t 1) i (cBroom 1 (Fin.cast (tb 1) i))
        simp only [ca1]
        exact q
  have res := physical_local_calibrated_centered_family_terminal_seven fr' ω v M 0 mg mi F y fg mf
    (fun i j=>tr _ _ (yl i j)) (fun i j=>tr _ _ (WL i j)) (fun t=>sp (τ t)) (fun d h=>tr _ _ (iw d h))
    (fun d h j=>tr _ _ (iv d h j)) ar ix group slot back (historicalTwoPairsGuardGroup_index a)
    (historicalTwoPairsGuardIndex_inj a) C mIx G' T dim tg cal r rp calL calBound rel
    (by simpa only [gl,val,T] using ei) (by simpa only [gl,val,T] using ew) (by simpa only [gl,val,T] using ey)
    (by simpa only [gl,gz,val] using op)
  exact res.unbase ts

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
