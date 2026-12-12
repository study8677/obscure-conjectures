import AWGNManyCenteredGroupsCalibratedWeights
import AWGNOneMacroHistorySolveSevenResidual
import AWGNHeightEightWitnessUnbase
import AWGNNestedSharpFromActualRate
import AWGNTwoHistoryCompactAlignment
import AWGNHistoricalTwoPairFlatSupport
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNCenteredCoverRawSiteCalibration
import AWGNPreparedFamilyRelativeScores
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

private theorem spare_null_room_bounded (u : Nat→R) (h : RealConverges u 0) :
    ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (u t)≤M := by
  obtain ⟨N,H⟩ := h 1 (by grind only)
  refine ⟨1,by grind only,N,fun t ht=>?_⟩
  have E := (H t ht).1
  have F := (H t ht).2
  unfold realAbs
  split <;> grind only

private theorem spare_singleton_calibration_ratio_bound (d : Nat→R) (a : Nat→Fin 2→R)
    (ap : ∀ t i,0<a t i) (h : RealConverges (fun t=>d t/a t 1) 0) (i : Fin 2) :
    ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs ((if i=1 then d t else 0)/a t i)≤M := by
  by_cases h₁ : i=1
  · subst i
    simpa only [ite_true] using spare_null_room_bounded _ h
  · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
    have n : a t i≠0 := by have p:=ap t i;grind only
    have e := div_mul_cancel (a:=(0:R)) n
    have z : (0:R)/a t i=0 := by grind only
    simp only [h₁,ite_false,z]
    unfold realAbs
    split <;> grind only

set_option maxHeartbeats 36000000 in
theorem physical_history_two_centered_pairs_spare_terminal_seven
    {m n f a e : Nat} {base : List (CentroidBlock m)}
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
    (r : Fin 2→R) (rp : ∀ i,0<r i)
    (op : coordinates (fun i=>(p i).val) r=(fun j=> -(X.val j)))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j a,F i≠B j a)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ a,D≠A a) (db : ∀ i a,D≠B i a)
    (df : ∀ a,D≠F a) (dz : ω D=0)
    (di : CoordinateIndependent (fun _ : Fin 1=>v D))
    (dim : 2+(e+2)=6)
    (ed : ∀ i,dot (joinVectors (fun i=>(p i).val) (joinVectors E (fun i=>v (B i 1))) i) (v D)=0)
    (ei : CoordinateIndependent (joinVectors (fun i=>(p i).val) (joinVectors E (fun i=>v (B i 1)))))
    (ew : ∀ i j,dot (W0 i) (joinVectors (fun i=>(p i).val) (joinVectors E (fun i=>v (B i 1))) j)=0)
    (ey : ∀ i j,dot (joinVectors (fun i=>(p i).val) (joinVectors E (fun i=>v (B i 1))) i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  classical
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (U : Nat→R) (z : R) (h : RealConverges U z)=>limit_along_strict_steps U z h τ ts
  let Lσ := fun (U : Nat→R) (z : R) (h : RealConverges U z)=>limit_along_strict_steps U z h σ ss
  let hw := fr.2.2.2.2.2.2.2.1
  let good := fun D=>D∈base
  let Zτ := fun t=>Z (τ t)
  let Wτ := fun t=>W (τ t)
  let sτ := fun t=>s (τ t)
  let ar : Fin 3→Nat := Fin.cases a (fun _ : Fin 2=>1)
  have size (k : Fin 3) : ar k+1=historicalTwoPairSize (a+1) k :=
    Fin.cases (motive:=fun k=>ar k+1=historicalTwoPairSize (a+1) k) rfl (fun _=>rfl) k
  let ix (k : Fin 3) (i : Fin (ar k+1)) := historicalTwoPairIndex (a+1) k (Fin.cast (size k) i)
  let M := entryJoin3 A (B 0) (B 1)
  let U := fun t i=>Zτ t (M i)
  let V := fun t i=>orthogonalResidual (Wτ t) (hw (τ t)) (U t i)
  let B' : (k : Fin 3)→Fin (ar k+1)→CentroidBlock m := Fin.cases (motive:=fun k=>Fin (ar k+1)→CentroidBlock m) A B
  let p' := fun k=>(p k).rebase τ ts
  let α : Nat→(k : Fin 3)→Fin (ar k+1)→R :=
    fun t=>Fin.cases (motive:=fun k=>Fin (ar k+1)→R) (L.θ (σ t)) (fun k=>(p' k).α t)
  let prep (k : Fin 3) : PreparedBlockCrossBudget Wτ Zτ o good sτ K S (B' k) (fun t=>α t k) :=
    Fin.cases (motive:=fun k=>PreparedBlockCrossBudget Wτ Zτ o good sτ K S (B' k) (fun t=>α t k))
      X.block (fun k=>(p' k).asPrepared (fun t=>sp (τ t))) k
  let g' k : Fin (n+7)→R := Fin.cases X.val (fun k=>(p k).val) k
  let C := fun t k=>coordinates (fun a=>Zτ t (B' k a)) (α t k)
  let Q' := fun t k=>orthogonalResidual (fun i=>Wτ t ((prep k).p i)) ((prep k).hp t) (C t k)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q' t 0) 0
  let w t : Fin 3→R := Fin.cases (κ t) (fun k=>(P k).w (τ t))
  let T := fun i : Fin 2=>v (B i 1)
  let Y := fun i : Fin 2=>(p i).val
  let Head := joinVectors Y (joinVectors E T)
  let weights := fun t k i=>w t k*α t k i
  let ref := fun t=>entryJoin3 (weights t 0) (weights t 1) (weights t 2)
  let owner i : Option (Fin 2) := Fin.cases none some (historicalTwoPairBlock (a+1) i)
  have mIx k i : M (ix k i)=B' k i := by
    revert i
    refine Fin.cases (motive:=fun k=>∀ i,M (ix k i)=B' k i) ?_ ?_ k
    · intro i
      exact entryJoin3_left _ _ _ i
    · refine Fin.cases (motive:=fun k=>∀ i,M (ix k.succ i)=B' k.succ i) ?_ ?_
      · intro i;exact entryJoin3_middle _ _ _ i
      · intro u i
        have uz : u=0 := Subsingleton.elim _ _
        subst u
        exact entryJoin3_right _ _ _ i
  have rIx t k i : ref t (ix k i)=weights t k i := by
    revert i
    refine Fin.cases (motive:=fun k=>∀ i,ref t (ix k i)=weights t k i) ?_ ?_ k
    · intro i;exact entryJoin3_left _ _ _ i
    · refine Fin.cases (motive:=fun k=>∀ i,ref t (ix k.succ i)=weights t k.succ i) ?_ ?_
      · intro i;exact entryJoin3_middle _ _ _ i
      · intro u i
        have uz : u=0 := Subsingleton.elim _ _
        subst u
        exact entryJoin3_right _ _ _ i
  have cov i : ∃ k j,ix k j=i := by
    obtain ⟨k,j,h⟩ := historicalTwoPairIndex_cover (a+1) i
    refine ⟨k,Fin.cast (size k).symm j,?_⟩
    change historicalTwoPairIndex (a+1) k (Fin.cast (size k) (Fin.cast (size k).symm j))=i
    have e : Fin.cast (size k) (Fin.cast (size k).symm j)=j := Fin.ext rfl
    rwa [e]
  have iI k : Function.Injective (ix k) := by
    intro i j h
    have e := historicalTwoPairIndex_inj (a+1) k h
    exact Fin.ext (congrArg (fun a : Fin (historicalTwoPairSize (a+1) k)=>a.val) e)
  have iD k l (ne : k≠l) i j : ix k i≠ix l j := historicalTwoPairIndex_disjoint (a+1) k l ne _ _
  have pp t k i : 0<α t k i := by
    revert i
    exact Fin.cases (motive:=fun k=>∀ i,0<α t k i) (L.tp (σ t)) (fun k=>(p' k).ap t) k
  have pm t k : finSum (α t k)=1 :=
    Fin.cases (motive:=fun k=>finSum (α t k)=1) (L.tm (σ t)) (fun k=>(p' k).am t) k
  have wp t k : 0<w t k :=
    Fin.cases (motive:=fun k=>0<w t k) (compact_weight_positive _ _) (fun k=>(P k).wp (τ t)) k
  have refp t i : 0<ref t i := by
    obtain ⟨k,j,rfl⟩ := cov i
    exact rIx t k j ▸ mul_pos (wp t k) (pp t k j)
  have gz k i : B' k i∈base := (Fin.cases (motive:=fun k=>∀ i,B' k i∈base) ag bg k) i
  have gai k : Function.Injective (B' k) := Fin.cases (motive:=fun k=>Function.Injective (B' k)) ai bi k
  have sep k l (ne : k≠l) : ∀ i j,B' k i≠B' l j := by
    revert ne
    refine Fin.cases (motive:=fun k=>k≠l→∀ i j,B' k i≠B' l j) ?_ ?_ k
    · refine Fin.cases (motive:=fun l=>0≠l→∀ i j,B' 0 i≠B' l j) (fun e=>(e rfl).elim) ?_ l
      exact fun l _ i j=>Ne.symm (ba l j i)
    · intro k
      refine Fin.cases (motive:=fun l=>k.succ≠l→∀ i j,B' k.succ i≠B' l j) (fun _=>ba k) ?_ l
      exact fun l ne i j=>bd k l (fun e=>ne (congrArg Fin.succ e)) i j
  have mi : Function.Injective M := by
    intro i j h
    obtain ⟨k,u,rfl⟩ := cov i
    obtain ⟨l,v,rfl⟩ := cov j
    rw [mIx,mIx] at h
    by_cases e : k=l
    · subst l
      rw [gai k h]
    · exact (sep k l e u v h).elim
  have cap0 := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have cap t i j (ne : i≠j) : dot (U t i) (U t j)≤K := by
    obtain ⟨k,u,rfl⟩ := cov i
    obtain ⟨l,v,rfl⟩ := cov j
    have H := cap0 (τ t) _ _ (gz k u) (gz l v) (fun e=>ne (mi (by simpa only [mIx] using e)))
    simpa only [U,Zτ,mIx] using H
  have w0 k : RealConverges (fun t=>w t k) 0 :=
    Fin.cases (motive:=fun k=>RealConverges (fun t=>w t k) 0) (by have q:=X.limW;rw [xz] at q;exact q) (fun k=>Lτ _ _ (pz k ▸ (P k).wl)) k
  have proj k j : RealConverges (fun t=>w t k*Q' t k j) (g' k j) :=
    Fin.cases (motive:=fun k=>RealConverges (fun t=>w t k*Q' t k j) (g' k j))
      (X.limV j) (fun k=>Lτ _ _ ((P k).ownMacroL j)) k
  have deficit k l (ne : k≠l) := nested_fine_macro_deficit_limit (fun t=>C t k) (fun t=>C t l)
    (fun t=>Q' t k) (fun t=>Q' t l) (fun t=>w t k) (fun t=>w t l) K (g' k) (g' l)
    (fun t=>le_of_lt (wp t k)) (fun t=>le_of_lt (wp t l)) (w0 k) (w0 l) (proj k) (proj l)
    (two_prepared_blocks_relative_score Wτ Zτ o good sτ (fun t=>sp (τ t)) K S (B' k) (B' l) (gz l)
      (fun i j=>Ne.symm (sep k l ne j i)) (fun t=>α t k) (fun t=>α t l)
      (fun t i=>le_of_lt (pp t l i)) (fun t=>pm t l) (prep k) (prep l))
  let GH := fun t j=>orthogonalResidual (Wτ t) (hw (τ t)) (C t 0) j
  let γ := fun t=>L.g (σ t)
  have xn : ∃ j,X.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have h : X.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun ne=>no ⟨j,ne⟩))
    have m := X.mass
    rw [h,xz] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  obtain ⟨u,nu⟩ := xn
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>GH t u) γ κ (X.val u) nu
    (fun t=>wp t 0) (Lσ _ _ (L.small u)) (X.global u)
  have room0 i : RealConverges (fun t=>sτ t/(κ t*α t 0 i)) 0 := by
    have h := limit_mul _ _ _ _ (Lσ _ _ (L.sr i)) gap
    have eq t : (sτ t/(γ t*α t 0 i))*(γ t/κ t)=sτ t/(κ t*α t 0 i) := by
      have g := L.gp (σ t)
      have k := wp t 0
      change 0<γ t at g
      change 0<κ t at k
      have a := pp t 0 i
      have nh : γ t*α t 0 i≠0 := by have p:=mul_pos g a;grind only
      have nk : κ t*α t 0 i≠0 := by have p:=mul_pos k a;grind only
      have E := div_mul_cancel (a:=sτ t) nh
      have F := div_mul_cancel (a:=sτ t) nk
      have Q := div_mul_cancel (a:=γ t) (show κ t≠0 by grind only)
      have D := div_mul_cancel (a:=(1:R)) nk
      grind only
    have h' : RealConverges (fun t=>(sτ t/(γ t*α t 0 i))*(γ t/κ t)) ((0:R)*0) := h
    simpa only [eq,AwgnFieldToolkit.zero_mul] using h'
  have room k : ∀ i,RealConverges (fun t=>sτ t/(w t k*α t k i)) 0 :=
    Fin.cases (motive:=fun k=>∀ i,RealConverges (fun t=>sτ t/(w t k*α t k i)) 0)
      room0 (fun k i=>Lτ _ _ ((P k).scaleRoom i)) k
  have old k : ∀ i j,RealConverges (fun t=>sτ t*sτ t*
      zeroSelfDeficit (fun i=>Zτ t (B' k i)) K i j*α t k j/α t k i) 0 := by
    refine Fin.cases (motive:=fun k=>∀ i j,RealConverges (fun t=>sτ t*sτ t*
      zeroSelfDeficit (fun i=>Zτ t (B' k i)) K i j*α t k j/α t k i) 0)
      (fun i j=>Lσ _ _ (L.rate i j)) ?_ k
    intro k i j
    have h := covered_raw_within_rate (fun t a=>Z t (B k a)) (p k).α s (p k).major K K0
      (p k).ap (p k).major0 (p k).majorN
      (fun t i j ne=>cap0 t _ _ (bg k i) (bg k j) (fun h=>ne (bi k h))) (p k).majorL
    exact Lτ _ _ (h i j)
  have rawR : ∀ i j,RealConverges (fun t=>sτ t*sτ t*zeroSelfDeficit (U t) K i j*ref t j/ref t i) 0 := by
    refine many_centered_groups_flat_reference_entry_rates ar ix cov iI iD U sτ K α w ref pp pm wp rIx cap ?_ room
      (fun k l=> -(dot (g' k) (g' l))) ?_
    · intro k i j
      have e t : (fun i=>U t (ix k i))=(fun i=>Zτ t (B' k i)) := funext (fun i=>by dsimp [U];rw [mIx])
      simpa only [e] using old k i j
    · intro k l ne
      have e t k : (fun i=>U t (ix k i))=(fun i=>Zτ t (B' k i)) := funext (fun i=>by dsimp [U];rw [mIx])
      simpa only [e,C] using deficit k l ne
  let cA t i := L.Cal (σ t) i
  let cB t k (i : Fin 2) := if i=1 then compactSiteWeight (fun _ : Fin 1=>Zτ t (B k 1)) 0 else 0
  let cf : Nat→Fin (e+2)→Fin ((a+1+2)+2)→R := fun t=>Fin.addCases
    (fun i=>entryJoin3 (cA t i) (fun _ : Fin 2=>0) (fun _ : Fin 2=>0))
    (Fin.cases (entryJoin3 (fun _ : Fin (a+1)=>0) (cB t 0) (fun _ : Fin 2=>0))
      (fun _ : Fin 1=>entryJoin3 (fun _ : Fin (a+1)=>0) (fun _ : Fin 2=>0) (cB t 1)))
  have Ve t k : (fun i=>V t (ix k i))=fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' k i)) := by
    funext i
    simp only [V,U,mIx]
  have calA i j : RealConverges (fun t=>coordinates (V t) (cf t (Fin.castAdd 2 i)) j) (E i j) := by
    have eq t : coordinates (V t) (cf t (Fin.castAdd 2 i)) j=
        coordinates (fun k=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (A k))) (L.Cal (σ t) i) j := by
      simp only [cf,Fin.addCases_left,cA,historical_two_pair_mask_first]
      exact congrArg (fun V=>coordinates V (L.Cal (σ t) i) j) (Ve t 0)
    simpa only [eq] using Lσ _ _ (L.cL i j)
  have cbL k j : RealConverges (fun t=>coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B k i))) (cB t k) j) (T k j) := by
    let V' := fun t i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B k i))
    have eq t : coordinates (V' t) (cB t k) j=compactSiteWeight (fun _ : Fin 1=>Zτ t (B k 1)) 0*V' t 1 j := by
      unfold coordinates
      have e : (fun i=>cB t k i*V' t i j)=(fun i=>if i=1 then compactSiteWeight (fun _ : Fin 1=>Zτ t (B k 1)) 0*V' t i j else 0) := by
        funext i
        by_cases h:i=1 <;> simp only [cB,h,ite_true,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    change RealConverges (fun t=>coordinates (V' t) (cB t k) j) (T k j)
    simpa only [eq,V',T] using Lτ _ _ ((P k).rawScaledL 1 j)
  have fL i j : RealConverges (fun t=>coordinates (V t) (cf t i) j) (joinVectors E T i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>coordinates (V t) (cf t i) j) (joinVectors E T i j)) ?_ ?_ i
    · intro i;simpa only [joinVectors,Fin.addCases_left] using calA i j
    · intro k
      have cases : ∀ k : Fin 2,k=0 ∨ k=1 := by decide
      rcases cases k with rfl|rfl
      · have eq t : coordinates (V t) (cf t (Fin.natAdd e 0)) j=
          coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B 0 i))) (cB t 0) j := by
          simp only [cf,Fin.addCases_right,Fin.cases_zero,historical_two_pair_mask_middle]
          exact congrArg (fun V=>coordinates V (cB t 0) j) (Ve t 1)
        simpa only [eq,joinVectors,Fin.addCases_right] using cbL 0 j
      · have eq t : coordinates (V t) (cf t (Fin.natAdd e 1)) j=
          coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B 1 i))) (cB t 1) j := by
          simp only [cf,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ,historical_two_pair_mask_last]
          exact congrArg (fun V=>coordinates V (cB t 1) j) (Ve t 2)
        simpa only [eq,joinVectors,Fin.addCases_right] using cbL 1 j
  have boundA i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (cA t i j/(γ t*α t 0 j))≤C := by
    obtain ⟨C,z,N,H⟩ := L.cRoom i j
    exact ⟨C,z,N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  have hA := many_atom_signed_room_refine cA γ κ (fun t=>α t 0) (fun t=>L.gp (σ t)) (fun t=>wp t 0)
    (fun t=>pp t 0) gap boundA
  have hB k j : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (cB t k j/(w t k.succ*α t k.succ j))≤M := by
    change ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
      ((if j=1 then compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B k 1)) 0 else 0) /
        ((P k).w (τ t)*(p k).α (τ t) j))≤M
    exact spare_singleton_calibration_ratio_bound
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B k 1)) 0)
      (fun t j=>(P k).w (τ t)*(p k).α (τ t) j)
      (fun t j=>mul_pos ((P k).wp (τ t)) ((p k).ap (τ t) j)) (Lτ _ _ ((P k).fine 1)) j
  let Bd (f : Nat→R) : Prop := ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (f t)≤M
  have zBd (v : Nat→R) (vp : ∀ t,0<v t) : Bd (fun t=>(0:R)/v t) := by
    refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
    have n : v t≠0 := by have p:=vp t;grind only
    have d := div_mul_cancel (a:=(0:R)) n
    have z : (0:R)/v t=0 := by grind only
    change realAbs ((0:R)/v t)≤0
    rw [z]
    unfold realAbs
    split <;> grind only
  have joinBd (C0 : Nat→Fin (a+1)→R) (C1 C2 : Nat→Fin 2→R)
      (b0 : ∀ j,Bd (fun t=>C0 t j/weights t 0 j))
      (b1 : ∀ j,Bd (fun t=>C1 t j/weights t 1 j))
      (b2 : ∀ j,Bd (fun t=>C2 t j/weights t 2 j)) (j : Fin ((a+1+2)+2)) :
      Bd (fun t=>entryJoin3 (C0 t) (C1 t) (C2 t) j/ref t j) := by
    refine Fin.addCases (m:=a+1+2) (n:=2) (motive:=fun j=>Bd (fun t=>entryJoin3 (C0 t) (C1 t) (C2 t) j/ref t j)) ?_ ?_ j
    · intro j
      refine Fin.addCases (m:=a+1) (n:=2) (motive:=fun j=>Bd (fun t=>entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.castAdd 2 j)/ref t (Fin.castAdd 2 j))) ?_ ?_ j
      · intro j
        have ee t : entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.castAdd 2 (Fin.castAdd 2 j))=C0 t j := entryJoin3_left _ _ _ _
        have rr t : ref t (Fin.castAdd 2 (Fin.castAdd 2 j))=weights t 0 j := rIx t 0 j
        have z : (fun t=>entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.castAdd 2 (Fin.castAdd 2 j))/ref t (Fin.castAdd 2 (Fin.castAdd 2 j)))=
          (fun t=>C0 t j/weights t 0 j) := funext (fun t=>by rw [ee t,rr t])
        exact z.symm ▸ b0 j
      · intro j
        have ee t : entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.castAdd 2 (Fin.natAdd (a+1) j))=C1 t j := entryJoin3_middle _ _ _ _
        have rr t : ref t (Fin.castAdd 2 (Fin.natAdd (a+1) j))=weights t 1 j := rIx t 1 j
        have z : (fun t=>entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.castAdd 2 (Fin.natAdd (a+1) j))/ref t (Fin.castAdd 2 (Fin.natAdd (a+1) j)))=
          (fun t=>C1 t j/weights t 1 j) := funext (fun t=>by rw [ee t,rr t])
        exact z.symm ▸ b1 j
    · intro j
      have ee t : entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.natAdd (a+1+2) j)=C2 t j := entryJoin3_right _ _ _ _
      have rr t : ref t (Fin.natAdd (a+1+2) j)=weights t 2 j := rIx t 2 j
      have z : (fun t=>entryJoin3 (C0 t) (C1 t) (C2 t) (Fin.natAdd (a+1+2) j)/ref t (Fin.natAdd (a+1+2) j))=
        (fun t=>C2 t j/weights t 2 j) := funext (fun t=>by rw [ee t,rr t])
      exact z.symm ▸ b2 j
  have z0 (j : Fin (a+1)) : Bd (fun t=>(0:R)/weights t 0 j) := zBd _ (fun t=>mul_pos (wp t 0) (pp t 0 j))
  have z1 (j : Fin 2) : Bd (fun t=>(0:R)/weights t 1 j) := zBd _ (fun t=>mul_pos (wp t 1) (pp t 1 j))
  have z2 (j : Fin 2) : Bd (fun t=>(0:R)/weights t 2 j) := zBd _ (fun t=>mul_pos (wp t 2) (pp t 2 j))
  have bound i j : Bd (fun t=>cf t i j/ref t j) := by
    refine Fin.addCases (motive:=fun i=>Bd (fun t=>cf t i j/ref t j)) ?_ ?_ i
    · intro i
      simp only [cf,Fin.addCases_left]
      apply joinBd _ _ _ _ z1 z2
      intro j
      obtain ⟨N,H⟩ := (hA i j).2
      exact ⟨2,by grind only,N,H⟩
    · intro i
      simp only [cf,Fin.addCases_right]
      refine Fin.cases (motive:=fun i=>Bd (fun t=>
        Fin.cases (entryJoin3 (fun _ : Fin (a+1)=>0) (cB t 0) (fun _ : Fin 2=>0))
          (fun _ : Fin 1=>entryJoin3 (fun _ : Fin (a+1)=>0) (fun _ : Fin 2=>0) (cB t 1)) i j/ref t j)) ?_ ?_ i
      · change Bd (fun t=>entryJoin3 (fun _ : Fin (a+1)=>0) (cB t 0) (fun _ : Fin 2=>0) j/ref t j)
        exact joinBd _ _ _ z0 (hB 0) z2 j
      · intro u
        change Bd (fun t=>entryJoin3 (fun _ : Fin (a+1)=>0) (fun _ : Fin 2=>0) (cB t 1) j/ref t j)
        exact joinBd _ _ _ z0 z1 (hB 1) j
  have grouplim k j : RealConverges
      (fun t=>coordinates (V t) (fun i=>if historicalTwoPairBlock (a+1) i=k then ref t i else 0) j) (g' k j) := by
    have eq t : coordinates (V t) (fun i=>if historicalTwoPairBlock (a+1) i=k then ref t i else 0) j=
        w t k*coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' k i))) (α t k) j := by
      let b0 : Fin (a+1)→R := weights t 0
      let b1 : Fin 2→R := weights t 1
      let b2 : Fin 2→R := weights t 2
      have mask : coordinates (V t) (fun i=>if historicalTwoPairBlock (a+1) i=k then ref t i else 0) j=
          coordinates (fun i=>V t (historicalTwoPairIndex (a+1) k i))
            (Fin.cases (motive:=fun k=>Fin (historicalTwoPairSize (a+1) k)→R) b0 (Fin.cases b1 (fun _ : Fin 1=>b2)) k) j :=
        historical_two_pair_mask (V t) b0 b1 b2 k j
      refine mask.trans ?_
      let ZW := fun k (i : Fin (ar k+1))=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' k i))
      have step (k : Fin 3) : coordinates (fun i=>V t (ix k i)) (weights t k) j=
          w t k*coordinates (ZW k) (α t k) j := by
        rw [Ve]
        exact congrFun (AwgnFieldProjection.coordinates_scale _ _ _) j
      change _=w t k*coordinates (ZW k) (α t k) j
      have case : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2 := by
        intro k
        by_cases h:k.val=0
        · exact Or.inl (Fin.ext h)
        · by_cases h':k.val=1
          · exact Or.inr (Or.inl (Fin.ext h'))
          · exact Or.inr (Or.inr (Fin.ext (by have a:=k.isLt;change k.val=2;omega)))
      rcases case k with rfl|rfl|rfl
      · exact step 0
      · exact step 1
      · exact step 2
    have source k j : RealConverges (fun t=>w t k*
        coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' k i))) (α t k) j) (g' k j) := by
      revert j
      refine Fin.cases (motive:=fun k=>∀ j,RealConverges (fun t=>w t k*
        coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' k i))) (α t k) j) (g' k j)) ?_ ?_ k
      · intro j
        have E t : coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' 0 i))) (α t 0) j=GH t j := by
          unfold GH C
          rw [weighted_projection_residual_commute]
        change RealConverges (fun t=>κ t*
          coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' 0 i))) (α t 0) j) (X.val j)
        have g : RealConverges (fun t=>κ t*GH t j) (X.val j) := X.global j
        have he : (fun t=>κ t*coordinates (fun i=>orthogonalResidual (Wτ t) (hw (τ t)) (Zτ t (B' 0 i))) (α t 0) j)=
            (fun t=>κ t*GH t j) := funext (fun t=>congrArg (fun w:R=>κ t*w) (E t))
        exact he.symm ▸ g
      · intro k j
        exact Lτ _ _ ((P k).macroL j)
    simpa only [eq] using source k j
  have own0 i : (owner i=none)↔historicalTwoPairBlock (a+1) i=0 := by
    change (Fin.cases none some (historicalTwoPairBlock (a+1) i)=none)↔_
    exact Fin.cases (motive:=fun k=>(Fin.cases none some k=none)↔k=0) (by simp only [Fin.cases_zero])
      (fun _=>by simp only [Fin.cases_succ,Option.some_ne_none,Fin.succ_ne_zero]) _
  have ownS i k : (owner i=some k)↔historicalTwoPairBlock (a+1) i=k.succ := by
    change (Fin.cases none some (historicalTwoPairBlock (a+1) i)=some k)↔_
    refine Fin.cases (motive:=fun l=>(Fin.cases none some l=some k)↔l=k.succ) ?_ ?_ _
    · constructor
      · intro h;cases h
      · intro h; exact (Fin.succ_ne_zero _ h.symm).elim
    · intro l
      constructor
      · intro h;exact congrArg Fin.succ (Option.some.inj h)
      · intro h;exact congrArg some (Fin.succ_inj.mp h)
  have refRoom i : RealConverges (fun t=>sτ t/ref t i) 0 := by
    obtain ⟨k,j,rfl⟩ := cov i
    simp only [rIx,weights]
    exact room k j
  obtain ⟨J,θ,θp,θm,rate,probe,g,cal,gp,small,sr,cL,cRoom⟩ := many_centered_group_calibrated_weights U V sτ K 0 owner ref refp Y
    (joinVectors E T) X.val r rp cf ei (fun j=>by simpa only [own0,g',Fin.cases_zero] using grouplim 0 j)
    (fun k j=>by simpa only [ownS,g',Fin.cases_succ,Y] using grouplim k.succ j) fL bound op rawR refRoom
  let η := fun t=>τ (t+J)
  have es : StrictSteps η := strict_steps_compose_sequences τ _ ts (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  have pp' t i : dot (Head i) (orthogonalResidual (W (η t)) (hw (η t)) (coordinates (fun j=>Z (η t) (M j)) (θ t)))=0 := by
    rw [weighted_projection_residual_commute]
    exact probe t i
  have sm j : RealConverges (fun t=>g t*orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (M i)) (θ t)) j) 0 := by
    simpa only [weighted_projection_residual_commute] using small j
  have hist i j (ne : i≠j) : NestedDirectedSharpGauges (fun t=>s (η t)) (fun t=>θ t i) (fun t=>θ t j)
      (fun t=>K-dot (Z (η t) (M i)) (Z (η t) (M j))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (η t)) (fun t=>θp t i) (fun t=>θp t j)
    simpa only [zeroSelfDeficit,ne,ite_false,η,U,Zτ,sτ] using rate i j
  let stage : ActivatedSimplexGuards W Z o good s K H Q S G fr M Head :=
    ⟨η,es,θ,θp,θm,rate,pp',g,gp,sm,sr,fun i j ne=>Or.inr (hist i j ne),cal,cL,cRoom⟩
  have mg i : M i∈base := by obtain ⟨k,a,rfl⟩ := cov i;rw [mIx];exact gz k a
  have mf i j : F i≠M j := by
    obtain ⟨k,a,rfl⟩ := cov j
    rw [mIx]
    exact Fin.cases (motive:=fun k=>∀ a,F i≠B' k a) (fa i) (fb i) k a
  have md i : D≠M i := by
    obtain ⟨k,a,rfl⟩ := cov i
    rw [mIx]
    exact Fin.cases (motive:=fun k=>∀ a,D≠B' k a) da db k a
  let state : OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y 0 1 :=
    ⟨_,_,by omega,M,Head,(fun _=>D),(by omega),mg,mi,mf,(fun _=>dg),(fun _ _ _=>Subsingleton.elim _ _),
      (fun _=>md),(fun _=>df),(fun _=>dz),ei,ew,(fun i _=>ed i),ey,di,(fun a b ne=>(ne (Subsingleton.elim a b)).elim),stage⟩
  simpa only [show (1+f)-0=f+1 by omega] using OneMacroHistoryStateSevenResidual.solve WL iv iw K0 sp fg yl 1 state

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
