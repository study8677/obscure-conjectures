import AWGNOneRegularReserveMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

open AwgnBisection (StrictSteps)
set_option maxHeartbeats 17000000 in
theorem regular_partial_with_one_virtual_reserve {m n a h d k : Nat}
    (dim : d=n+(h+1)+1) (anchor : Fin a)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Fin h→Fin d→R) (u v : Fin d→R) (EI : CoordinateIndependent (joinVectors E (fun _ : Fin 1=>u)))
    (EW : ∀ i j,dot (W0 i) (joinVectors E (fun _ : Fin 1=>u) j)=0)
    (vW : ∀ i,dot (W0 i) v=0) (vE : ∀ i,dot (joinVectors E (fun _ : Fin 1=>u) i) v=0)
    (vI : CoordinateIndependent (fun _ : Fin 1=>v))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B C : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B) (cg : good C)
    (inj : Function.Injective (appendReservedOwner (appendReservedOwner A B) C))
    (F : Fin (k+1)→CentroidBlock m) (f : Fin (k+1)→Fin d→R) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i,F i≠B) (fc : ∀ i,F i≠C)
    (cover : ∀ i,(∀ j,o i≠appendReservedOwner (appendReservedOwner A B) C j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0)
    (fH : ∀ i j,dot (joinVectors E (fun _ : Fin 1=>u) i) (f j)=0)
    (s w q g N : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (gp : ∀ t,0<g t)
    (qp : ∀ t,0<q t) (Np : ∀ t,0<N t) (gEq : ∀ t,g t=w t*N t)
    (sL : RealConverges s 0) (qL : RealConverges q 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (sn : RealConverges (fun t=>s t*N t) 0)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ T,∀ t,T≤t→realAbs (D t j i/(g t*α t i))≤B)
    (x : Fin d→R) (c LB LC : R) (cp : 0<c) (anti : x=(fun j=> -(c*u j))) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t=>Z t B
    let CC := fun t=>Z t C
    let hw := fr.2.2.2.2.2.2.2.1
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>BB t) 0
    let zc := fun t=>compactSiteWeight (fun _ : Fin 1=>CC t) 0
    let NA := fun t i=>centroidRawProfile (AA t i)
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (AA t l)) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>z t*BB t j) (u j)) →
    (∀ j,RealConverges (fun t=>zc t*CC t j) (v j)) →
    RealConverges z 0 → RealConverges zc 0 →
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (x j)) →
    RealConverges (fun t=>q t*z t*(K-dot (coordinates (AA t) (α t)) (BB t))) LB →
    RealConverges (fun t=>q t*zc t*(K-dot (coordinates (AA t) (α t)) (CC t))) LC →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>NA t i) (fun t=>NA t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>K-dot (AA t i) (AA t j)))) →
    (∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,NA t i≤M t*(N t*α t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*NA t i=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ RealConverges (fun t=>g t*α t i/z' t) C)) →
    ∃ J : Nat,∃ A' : Nat→Fin a→R,∃ β : Nat→R,
      (∀ t i,0<A' t i ∧ α (t+J) i≤2*A' t i ∧ A' t i≤2*α (t+J) i) ∧
      (∀ t,0<β t) ∧ RealConverges (fun t=>q (t+J)*β t/z (t+J)) c ∧
      let active := appendReservedOwner A B
      let whole := appendReservedOwner active C
      let un := fun t=>appendReservedOwner (A' t) (β t)
      let mass := fun t=>finSum (un t)
      let η := fun t i=>un t i/mass t
      let U := fun t=>coordinates (fun j=>Z (t+J) (active j)) (η t)
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
      let rate := fun t=>q (t+J)*mass t
      let full := fun t=>appendReservedOwner (un t) (zc (t+J)/q (t+J))
      (∀ t,0<mass t) ∧ (∀ t i,0<η t i) ∧ (∀ t,finSum (η t)=1) ∧
      (∀ t i,dot (joinVectors E (fun _ : Fin 1=>u) i) (P t)=0) ∧
      (∀ j,RealConverges (fun t=>rate t*P t j) 0) ∧
      (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>full t i) (fun t=>full t j)
          (fun t=>centroidRawProfile (Z (t+J) (whole i))) (fun t=>centroidRawProfile (Z (t+J) (whole j)))) ∨
        (NestedDirectedSharpGauges (fun t=>s (t+J)) (fun t=>full t i) (fun t=>full t j)
          (fun t=>K-dot (Z (t+J) (whole i)) (Z (t+J) (whole j))))) ∧
      ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (U (σ t)) (fun i=>Z (σ t+J) (F i))) ∨
      ∃ κ : Nat→R,∃ y : Fin d→R,∃ Cc : R,0<Cc ∧
        (∀ t,0<κ t) ∧ RealConverges κ 0 ∧ y=(fun j=> -(Cc*v j)) ∧
        (∀ j,dot v (f j)=0) ∧ (∀ j,RealConverges (fun t=>κ t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>rate (σ t)/κ t) 0 ∧
        RealConverges (fun t=>κ t*zc (σ t+J)*(K-dot (U (σ t)) (CC (σ t+J)))) (-(dot y v))) := by
  intro AA BB CC hw z zc NA eL uL vL zL zcL xL oldB oldC oldR oldE oldFree
  let active := appendReservedOwner A B
  let whole := appendReservedOwner active C
  let Head := joinVectors E (fun _ : Fin 1=>u)
  have un i : dot (W0 i) u=0 := by simpa only [joinVectors,Fin.addCases_right] using EW i (Fin.natAdd h (0:Fin 1))
  have zp t : 0<z t := compact_weight_positive _ _
  have zcp t : 0<zc t := compact_weight_positive _ _
  have cu t : z t*centroidRawProfile (BB t)=1 := compact_weight_profile_mass _ _
  have cv t : zc t*centroidRawProfile (CC t)=1 := compact_weight_profile_mass _ _
  have vz := raw_normal_compact_limit_preserved W W0 hw WI WL BB z u un uL
  have rep : x=(fun j=> -(coordinates (fun _ : Fin 1=>u) (fun _=>c) j)) := by
    rw [anti]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    grind only
  obtain ⟨J,A',βv,box,bp,bL,Nbound,tp,tm,ort,small⟩ := many_atom_prior_physical_reblend
    W hw E (fun _ : Fin 1=>u) EI AA (fun t (_ : Fin 1)=>BB t) α D g q (fun t (_ : Fin 1)=>z t)
    gp qp ap am (fun t _=>zp t) eL (fun _=>vz) x (fun _=>c) (fun _=>cp) rep xL gap room
  let β := fun t=>βv t 0
  have Be t i : βv t i=β t := by rw [show i=(0:Fin 1) from Subsingleton.elim _ _]
  let Un := fun t=>appendReservedOwner (A' t) (β t)
  let total := fun t=>finSum (Un t)
  let η := fun t i=>Un t i/total t
  let U := fun t=>coordinates (fun j=>Z (t+J) (active j)) (η t)
  let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
  let rate := fun t=>q (t+J)*total t
  let wC := fun t=>zc (t+J)/q (t+J)
  let full := fun t=>appendReservedOwner (Un t) (wC t)
  let Vf := fun t i=>full t i/total t
  have rawEq t : (Fin.addCases (motive:=fun _=>R) (A' t) (βv t))=Un t := by
    have eq : βv t=(fun _=>β t) := funext (Be t)
    rw [eq]
    rfl
  have XE t : joinVectors (AA t) (fun _ : Fin 1=>BB t)=(fun i=>Z t (active i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>joinVectors (AA t) (fun _ : Fin 1=>BB t) i=Z t (active i)) ?_ ?_ i <;>
      intros <;> simp only [joinVectors,Fin.addCases_left,Fin.addCases_right,active,append_reserved_owner_left,append_reserved_owner_right,AA,BB]
  have bound t : 0<total t ∧ (1/2:R)*(1+β t)≤total t ∧ total t≤2*(1+β t) := by
    have T := Nbound t
    change 0<finSum (Fin.addCases (motive:=fun _=>R) (A' t) (βv t)) ∧
      (1/2:R)*(1+finSum (βv t))≤finSum (Fin.addCases (motive:=fun _=>R) (A' t) (βv t)) ∧
      finSum (Fin.addCases (motive:=fun _=>R) (A' t) (βv t))≤2*(1+finSum (βv t)) at T
    rw [rawEq] at T
    have eq : finSum (βv t)=β t := by rw [show βv t=(fun _=>β t) from funext (Be t),regular_one_mass_sum]
    rwa [eq] at T
  have Tp t i : 0<η t i := by simpa only [η,total,rawEq] using tp t i
  have Tm t : finSum (η t)=1 := by simpa only [η,total,rawEq] using tm t
  have orth t i : dot (Head i) (P t)=0 := by simpa only [Head,P,U,η,total,rawEq,XE] using ort t i
  have gone j : RealConverges (fun t=>rate t*P t j) 0 := by
    simpa only [rate,P,U,η,total,rawEq,XE] using small j
  let Sh := fun (f : Nat→R) (g : R) (p : RealConverges f g)=>convergence_after_common_tail f g p J
  have sZ (d : CentroidBlock m) (gd : good d) :
      RealConverges (fun t=>s t/(compactSiteWeight (fun _ : Fin 1=>Z t d) 0)) 0 := by
    have eq t : s t/(compactSiteWeight (fun _ : Fin 1=>Z t d) 0)=s t*centroidRawProfile (Z t d) := by
      let z := compactSiteWeight (fun _ : Fin 1=>Z t d) 0
      have P : 0<z := compact_weight_positive _ _
      have A := div_mul_cancel (a:=s t) (show z≠0 by grind only)
      have B := div_mul_cancel (a:=1) (show z≠0 by grind only)
      have C : z*centroidRawProfile (Z t d)=1 := compact_weight_profile_mass _ _
      change s t/z=s t*centroidRawProfile (Z t d)
      grind only
    simpa only [eq] using fr.1 _ gd
  let β2 := fun t=>Fin.cases (motive:=fun _ : Fin 2=>R) (β t) (fun _ : Fin 1=>wC t)
  let ZZ := fun t=>Fin.cases (motive:=fun _ : Fin 2=>R) (z t) (fun _ : Fin 1=>zc t)
  let BB2 := fun t=>Fin.cases (motive:=fun _ : Fin 2=>Fin d→R) (BB t) (fun _ : Fin 1=>CC t)
  let Limit := Fin.cases (motive:=fun _ : Fin 2=>Fin d→R) u (fun _ : Fin 1=>v)
  let CC2 := Fin.cases (motive:=fun _ : Fin 2=>R) c (fun _ : Fin 1=>1)
  have oneP : (0:R)<1 := by grind only
  have ccP i : 0<CC2 i := Fin.cases (motive:=fun i=>0<CC2 i) cp (fun _=>oneP) i
  let LL := Fin.cases (motive:=fun _ : Fin 2=>R) LB (fun _ : Fin 1=>LC)
  let label2 := Fin.cases (motive:=fun _ : Fin 2=>CentroidBlock m) B (fun _ : Fin 1=>C)
  have labelE : Fin.addCases (motive:=fun _ : Fin (a+2)=>CentroidBlock m) A label2=whole :=
    regular_join_two_form A B C
  have pA i : whole (Fin.castAdd 2 i)=A i := by rw [←labelE,Fin.addCases_left]
  have pB (j : Fin 2) : whole (Fin.natAdd a j)=label2 j := by rw [←labelE,Fin.addCases_right]
  have labelg j : good (label2 j) := Fin.cases bg (fun _=>cg) j
  have kcap t i j : dot (AA t i) (BB2 t j)≤K := by
    have X : BB2 t j=Z t (label2 j) := Fin.cases (motive:=fun j=>BB2 t j=Z t (label2 j)) rfl (fun _=>rfl) j
    rw [X]
    apply fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag i) (labelg j)
    intro H
    have L : whole (Fin.castAdd 2 i)=whole (Fin.natAdd a j) := by rwa [pA,pB]
    have V := congrArg Fin.val (inj L)
    change i.val=a+j.val at V
    have I := i.isLt
    omega
  have qp2 t j : 0<β2 t j := Fin.cases (motive:=fun i=>0<β2 t i) (bp t 0)
    (fun _=>(regular_reserve_virtual_calibration (fun t=>q (t+J)) (fun t=>zc (t+J))
      (fun t=>qp _) (fun t=>zcp _)).1 t) j
  have bCal j : RealConverges (fun t=>q (t+J)*β2 t j/ZZ (t+J) j) (CC2 j) := by
    refine Fin.cases (motive:=fun j=>RealConverges (fun t=>q (t+J)*β2 t j/ZZ (t+J) j) (CC2 j)) ?_ ?_ j
    · exact bL 0
    · intro j
      exact (regular_reserve_virtual_calibration (fun t=>q (t+J)) (fun t=>zc (t+J)) (fun t=>qp _) (fun t=>zcp _)).2
  have eCross j : RealConverges (fun t=>q t*ZZ t j*(K-dot (coordinates (AA t) (α t)) (BB2 t j))) (LL j) :=
    Fin.cases (motive:=fun j=>RealConverges (fun t=>q t*ZZ t j*(K-dot (coordinates (AA t) (α t)) (BB2 t j))) (LL j))
      oldB (fun _=>oldC) j
  have zR j : RealConverges (fun t=>s t/ZZ t j) 0 :=
    Fin.cases (motive:=fun j=>RealConverges (fun t=>s t/ZZ t j) 0) (sZ B bg) (fun _=>sZ C cg) j
  have zpos t j : 0<ZZ t j := Fin.cases (motive:=fun j=>0<ZZ t j) (zp t) (fun _=>zcp t) j
  have zzero j : RealConverges (fun t=>ZZ t j) 0 :=
    Fin.cases (motive:=fun j=>RealConverges (fun t=>ZZ t j) 0) zL (fun _=>zcL) j
  have vv i j : RealConverges (fun t=>ZZ t i*BB2 t i j) (Limit i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>ZZ t i*BB2 t i j) (Limit i j)) (uL j) (fun _=>vL j) i
  have GZ t : joinVectors (AA t) (BB2 t)=(fun i=>Z t (whole i)) := by
    rw [show joinVectors (AA t) (BB2 t)=appendReservedOwner (appendReservedOwner (AA t) (BB t)) (CC t) from regular_join_two_vectors_form _ _ _]
    funext i
    refine Fin.addCases (motive:=fun i=>appendReservedOwner (appendReservedOwner (AA t) (BB t)) (CC t) i=Z t (whole i))
      ?_ ?_ i
    · intro i
      change appendReservedOwner (appendReservedOwner (AA t) (BB t)) (CC t) (Fin.castAdd 1 i)=Z t (whole (Fin.castAdd 1 i))
      rw [append_reserved_owner_left]
      change appendReservedOwner (AA t) (BB t) i=Z t (appendReservedOwner active C (Fin.castAdd 1 i))
      rw [append_reserved_owner_left]
      exact congrFun (XE t) i
    · intro i
      change appendReservedOwner (appendReservedOwner (AA t) (BB t)) (CC t) (Fin.natAdd (a+1) i)=Z t (whole (Fin.natAdd (a+1) i))
      simp only [whole,append_reserved_owner_right,CC]
  have NX t : Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (NA t) (fun j=>centroidRawProfile (BB2 t j)) =
      (fun i=>centroidRawProfile (Z t (whole i))) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (NA t) (fun j=>centroidRawProfile (BB2 t j)) i=
      centroidRawProfile (Z t (whole i))) ?_ ?_ i
    · intro i;rw [Fin.addCases_left,pA]
    · intro j
      rw [Fin.addCases_right,pB]
      exact Fin.cases (motive:=fun j=>centroidRawProfile (BB2 t j)=centroidRawProfile (Z t (label2 j))) rfl (fun _=>rfl) j
  have Entry :=
    multistage_regular_joined_entry_assembly (fun t=>AA (t+J)) (fun t=>BB2 (t+J))
      (fun t=>α (t+J)) A' β2 (fun t=>s (t+J)) (fun t=>g (t+J)) (fun t=>q (t+J)) (fun t=>ZZ (t+J))
      (fun t=>NA (t+J)) (fun t j=>centroidRawProfile (BB2 (t+J) j)) K LL CC2 Limit
      (fun t=>gp _) (fun t=>qp _) (fun t=>ap _) (fun t=>am _) (fun t=>zpos _) qp2
      ccP
      (fun t i=>(box t i).2.1) (fun t i=>(box t i).2.2) (Sh _ _ gap) (fun t=>kcap _)
      (fun i=>Sh _ _ (eCross i)) bCal (fun i=>Sh _ _ (oldR i)) (fun i=>Sh _ _ (zzero i))
      (fun i=>Sh _ _ (zR i)) (fun i j=>Sh _ _ (vv i j))
      (fun i j ne=>(oldE i j ne).elim
        (fun h=>Or.inl (nested_pair_coarse_common_tail _ _ _ _ _ J h))
        (fun h=>Or.inr (nested_directed_sharp_common_tail _ _ _ _ J h)))
  have normalEntries i j (ne : i≠j) :
      (NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>full t i) (fun t=>full t j)
          (fun t=>centroidRawProfile (Z (t+J) (whole i))) (fun t=>centroidRawProfile (Z (t+J) (whole j)))) ∨
        (NestedDirectedSharpGauges (fun t=>s (t+J)) (fun t=>full t i) (fun t=>full t j)
          (fun t=>K-dot (Z (t+J) (whole i)) (Z (t+J) (whole j)))) := by
    have eq t : (Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (A' t) (β2 t))=full t := regular_join_two_form _ _ _
    simpa only [eq,NX,GZ] using Entry i j ne
  have massOld := regular_nested_mass_room (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>q (t+J))
    (fun t=>g (t+J)) (fun t=>N (t+J)) total (fun t (_ : Fin 1)=>β t) (fun t (_ : Fin 1)=>z (t+J)) (fun _=>c)
    (fun t=>sp _) (fun t=>wp _) (fun t=>qp _) (fun t=>Np _) (fun t=>le_of_lt (bound t).1) (fun t _=>zp _)
    (fun t=>gEq _) (fun t=>by simpa only [regular_one_mass_sum] using (bound t).2.2)
    (Sh _ _ sn) (Sh _ _ sw) (Sh _ _ gap) (fun _=>Sh _ _ zL) (fun _=>bL 0)
  have massNew := regular_new_mass_scaled_room (fun t=>s (t+J)) (fun t=>q (t+J)) total
    (fun t (_ : Fin 1)=>β t) (fun t (_ : Fin 1)=>z (t+J)) (fun _=>c)
    (fun t=>sp _) (fun t=>qp _) (fun t=>le_of_lt (bound t).1)
    (fun t=>by simpa only [regular_one_mass_sum] using (bound t).2.2)
    (Sh _ _ sL) (Sh _ _ qL) (fun t _=>zp _) (fun _=>Sh _ _ zL) (fun _=>bL 0)
  have regMass : RealConverges (fun t=>s (t+J)*total t*g (t+J)) 0 := by
    have Eq t : (s (t+J)*total t*q (t+J))*(g (t+J)/q (t+J))=s (t+J)*total t*g (t+J) := by
      have C := div_mul_cancel (a:=g (t+J)) (show q (t+J)≠0 by have Q:=qp (t+J);grind only)
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ massNew (Sh _ _ gap)
  have freeOld i : RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*NA (t+J) i/(A' t i/total t)) 0 := by
    rcases oldFree i with ⟨M,M0,maj,sm⟩|⟨r,Rc,Rp,rp,rN,rR,rL⟩
    · apply regular_prior_pair_free_after_reblend (fun t=>s (t+J)) (fun t=>N (t+J)) total
        (fun t=>NA (t+J) i) (fun t=>M (t+J)) (fun t=>A' t i) (fun t=>N (t+J)*α (t+J) i) 2
        (fun t=>sp _) (fun t=>Np _) (fun t=>(bound t).1) (fun t=>(box t i).1)
        (fun _=>centroid_raw_profile_nonneg _) (fun t=>M0 _) (by grind only) (fun t=>maj _) ?_ (Sh _ _ sm) massOld
      intro t
      have X := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (box t i).2.1 (le_of_lt (Np (t+J)))
      grind only
    · have old := regular_calibrated_singleton_free_after_reblend (fun t=>s (t+J)) (fun t=>r (t+J))
        (fun t=>g (t+J)) total (fun t=>NA (t+J) i) (fun t=>α (t+J) i) Rc
        (fun t=>rp _) (fun t=>gp _) (fun t=>(bound t).1) (fun t=>ap _ _) (fun t=>rN _)
        (Sh _ _ rR) regMass Rp (Sh _ _ rL)
      exact regular_free_room_preserved_by_comparable_weight _ _ _ _ _ (fun t=>sp _)
        (fun _=>centroid_raw_profile_nonneg _) (fun t=>ap _ _) (fun t=>(box t i).1) (fun t=>(bound t).1)
        (fun t=>(box t i).2.1) old
  have freeReg j : RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*
      centroidRawProfile (BB2 (t+J) j)/(β2 t j/total t)) 0 := by
    have card t : ZZ t j*centroidRawProfile (BB2 t j)=1 :=
      Fin.cases (motive:=fun j=>ZZ t j*centroidRawProfile (BB2 t j)=1) (cu t) (fun _=>cv t) j
    exact regular_calibrated_singleton_free_after_reblend (fun t=>s (t+J)) (fun t=>ZZ (t+J) j)
      (fun t=>q (t+J)) total (fun t=>centroidRawProfile (BB2 (t+J) j)) (fun t=>β2 t j) (CC2 j)
      (fun t=>zpos _ _) (fun t=>qp _) (fun t=>(bound t).1) (fun t=>qp2 t j) (fun t=>card _)
      (Sh _ _ (zR j)) massNew (ccP j) (bCal j)
  have fullEq t : (Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (A' t) (β2 t))=full t := regular_join_two_form _ _ _
  have profEq t : Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (NA t) (fun j=>centroidRawProfile (BB2 t j))=
    (fun i=>centroidRawProfile (Z t (whole i))) := NX t
  have profileAt t i := congrFun (profEq t) i
  have freed i : RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*centroidRawProfile (Z (t+J) (whole i))/Vf t i) 0 := by
    simp only [Vf,←fullEq,←profileAt]
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*
      Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (NA (t+J)) (fun j=>centroidRawProfile (BB2 (t+J) j)) i/
      (Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (A' t) (β2 t) i/total t)) 0) ?_ ?_ i
    · intro i;simpa only [Fin.addCases_left] using freeOld i
    · intro i;simpa only [Fin.addCases_right] using freeReg i
  have sa : RealConverges (fun t=>s t/q t) 0 := regular_nested_base_room anchor s g q α sp gp qp ap am (oldR anchor) gap
  have wholeGood i : good (whole i) := by
    rw [←labelE]
    refine Fin.addCases (motive:=fun i=>good (Fin.addCases (motive:=fun _ : Fin (a+2)=>CentroidBlock m) A label2 i)) ?_ ?_ i
    · intro i;simpa only [Fin.addCases_left] using ag i
    · intro i;simpa only [Fin.addCases_right] using labelg i
  have aGood i : good (active i) := by simpa only [whole,append_reserved_owner_left] using wholeGood (Fin.castAdd 1 i)
  let actual := fun t=>appendReservedOwner (η t) (0:R)
  have vPos t i : 0<Vf t i := by
    refine Fin.addCases (motive:=fun i=>0<Vf t i) ?_ ?_ i
    · intro i
      simpa only [Vf,full,η,append_reserved_owner_left] using Tp t i
    · intro i
      have P : 0<wC t := qp2 t 1
      have Q := (dual_positive_quantities_nonzero _ _ P (bound t).1).2.2.2
      simpa only [Vf,full,append_reserved_owner_right] using Q
  have uPos t i : 0<full t i := by
    rw [←fullEq]
    refine Fin.addCases (motive:=fun i=>0<Fin.addCases (motive:=fun _ : Fin (a+2)=>R) (A' t) (β2 t) i) ?_ ?_ i
    · intro i;simpa only [Fin.addCases_left] using (box t i).1
    · intro i;simpa only [Fin.addCases_right] using qp2 t i
  have a0 t i : 0≤actual t i := by
    refine Fin.addCases (motive:=fun i=>0≤actual t i) ?_ ?_ i
    · intro i;simpa only [actual,append_reserved_owner_left] using le_of_lt (Tp t i)
    · intro i;change 0≤appendReservedOwner (η t) (0:R) (Fin.natAdd (a+1) i)
      rw [append_reserved_owner_right];exact AwgnFieldToolkit.le_refl
  have aLe t i : actual t i≤Vf t i := by
    refine Fin.addCases (motive:=fun i=>actual t i≤Vf t i) ?_ ?_ i
    · intro i;simp only [actual,Vf,full,η,append_reserved_owner_left];exact AwgnFieldToolkit.le_refl
    · intro i;simpa only [actual,append_reserved_owner_right] using le_of_lt (vPos t (Fin.natAdd (a+1) i))
  have weighted i : RealConverges (fun t=>s (t+J)*centroidRawProfile (Z (t+J) (whole i))*Vf t i) 0 := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)*centroidRawProfile (Z (t+J) (whole i))*Vf t i) 0) ?_ ?_ i
    · intro i
      simp only [whole,Vf,full,append_reserved_owner_left]
      apply scaled_bound_limit_zero _ _ (Sh _ _ (fr.1 _ (aGood i)))
      · intro t
        exact mul_nonneg (mul_nonneg (le_of_lt (sp _)) (centroid_raw_profile_nonneg _)) (le_of_lt (Tp t i))
      · intro t
        have H := nonnegative_finSum_term_le (η t) (fun j=>le_of_lt (Tp t j)) i
        rw [Tm t] at H
        have X := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (mul_nonneg (le_of_lt (sp (t+J))) (centroid_raw_profile_nonneg (Z (t+J) (active i))))
        grind only
    · intro i
      simp only [whole,Vf,full,append_reserved_owner_right]
      exact regular_reserve_weighted_profile_after_mask (fun t=>s (t+J)) (fun t=>q (t+J)) (fun t=>zc (t+J))
        total (fun t=>centroidRawProfile (CC (t+J))) (fun t=>sp _) (fun t=>qp _) (fun t=>(bound t).1)
        (fun t=>by have H:=(bound t).2.1;have P:=bp t 0;change 0<β t at P;grind only)
        (fun t=>cv _) (Sh _ _ sa)
  let frJ := physical_mixed_frame_tail_shift Z W o good s K H Q S G J fr
  obtain ⟨MC,MCp,MCb⟩ := finite_receiver_profiles_have_uniform_bound Z F f fl
  have fullCover t i (h : ∀ j,o i≠whole j) : centroidRawProfile (Z (t+J) (o i))≤MC := by
    obtain ⟨j,e⟩ := cover i h
    rw [e]
    exact MCb _ _
  obtain ⟨I,eps,ep,eL,coeff⟩ := multistage_regular_virtual_coefficients_from_physical_frame
    (fun t=>W (t+J)) (fun t=>Z (t+J)) o good whole wholeGood (fun i j ne H=>ne (inj H)) MC (le_of_lt MCp) fullCover
    (fun t=>s (t+J)) K H Q S G frJ full actual Vf total
    (fun t=>sp _) (fun t=>(bound t).1) (Sh _ _ sL) uPos vPos a0 aLe (fun _ _=>rfl)
    normalEntries freed weighted
  have αB i : active i≠C := by
    intro eq
    have H : whole (Fin.castAdd 1 i)=whole (Fin.natAdd (a+1) (0:Fin 1)) := by simpa only [whole,append_reserved_owner_left,append_reserved_owner_right] using eq
    have V := congrArg Fin.val (inj H)
    change i.val=a+1+0 at V
    have L:=i.isLt
    omega
  have fA i j : F i≠active j := by
    refine Fin.addCases (motive:=fun j=>F i≠active j) ?_ ?_ j
    · intro j;simpa only [active,append_reserved_owner_left] using fa i j
    · intro j;simpa only [active,append_reserved_owner_right] using fb i
  have coverActive t i (h : ∀ j,o i≠active j) (hc : o i≠C) :
      centroidRawProfile (Z (t+J) (o i))≤MC := by
    apply fullCover t i
    refine Fin.addCases (motive:=fun j=>o i≠whole j) ?_ ?_
    · intro j;simpa only [whole,append_reserved_owner_left] using h j
    · intro j;simpa only [whole,append_reserved_owner_right] using hc
  let SI := fun (f : Nat→R) (g : R) (p : RealConverges f g)=>convergence_after_common_tail f g p I
  let frI := physical_mixed_frame_tail_shift (fun t=>Z (t+J)) (fun t=>W (t+J)) o good (fun t=>s (t+J)) K H Q S G I frJ
  have refEQ t : (fun i=>Vf t i)=appendReservedOwner (η t) (wC t/total t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Vf t i=appendReservedOwner (η t) (wC t/total t) i) ?_ ?_ i
    · intro i;simp only [Vf,full,η,append_reserved_owner_left]
    · intro i;simp only [Vf,full,append_reserved_owner_right]
  have refAt t i := congrFun (refEQ t) i
  have DI := physical_last_regular_masked_route dim (fun t=>W (t+I+J)) W0 WI (fun i j=>SI _ _ (Sh _ _ (WL i j)))
    Head EI EW (fun t=>Z (t+I+J)) o good active C F aGood cg fg inj αB fA fc
    (fun t=>s (t+I+J)) eps (fun t=>rate (t+I)) K H Q S G frI
    (fun t=>sp _) (SI _ _ (Sh _ _ sL)) ep eL (fun t=>mul_pos (qp _) (bound _).1)
    (fun t=>η (t+I)) (fun t=>wC (t+I)/total (t+I)) (fun t i=>le_of_lt (Tp _ _)) (fun t=>Tm _)
    v vI vW vE f (fun i j=>SI _ _ (Sh _ _ (fl i j))) fW fH MC (le_of_lt MCp) (fun t=>coverActive _)
    (fun t=>orth (t+I)) (fun j=>SI _ _ (gone j)) (SI _ _ (Sh _ _ zcL))
    (fun j=>SI _ _ (Sh _ _ (vL j))) (fun t i=>by simpa only [mixedOwnerRadius,refAt] using coeff t i)
  obtain ⟨σ,ss,result⟩ := DI
  have ss' : StrictSteps (fun t=>σ t+I) := fun t=>Nat.add_lt_add_right (ss t) I
  refine ⟨J,A',β,box,(fun t=>bp t 0),bL 0,(fun t=>(bound t).1),Tp,Tm,orth,gone,normalEntries,
    (fun t=>σ t+I),ss',?_⟩
  exact result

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
