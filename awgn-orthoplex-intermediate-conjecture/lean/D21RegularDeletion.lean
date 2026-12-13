import AWGNRemoveIndependentRegularFrame
import AWGNAllSingularBoundedLimit
import OrderedFieldRankSplit
import AWGNIndexedCentroidProfiles

/- The pinned regular deletion and cast arguments are reused with a
smaller import closure. The indexed origin partition is explicit. -/
namespace AwgnD21.RegularDeletion
open AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_nonneg finSum_le finSum_add CoordinateIndependent
  IndexedRank OriginData VectorBlock orthogBlocks countSites gathered)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

theorem injective_restriction_clip_energy {m n d e : Nat}
    (X : Fin m→Fin d→R) (Y : Fin n→Fin e→R)
    (p : Fin n→Fin m) (pi : ∀ i j,p i=p j→i=j) (s Err : R) (hE : 0≤Err)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (H : ∀ i j,i≠j→s*dot (Y i) (Y j)≤s*dot (X (p i)) (X (p j))+Err) :
    orderedTangentEnergy singletonTangentClip s Y≤orderedTangentEnergy φ s X+(n:R)*(n:R)*Err := by
  classical
  let B (i j : Fin m) := if i=j then 0 else φ (s*dot (X i) (X j))
  let A (i j : Fin n) := if i=j then 0 else singletonTangentClip (s*dot (Y i) (Y j))
  have B0 i j : 0≤B i j := by unfold B;split;exact AwgnFieldToolkit.le_refl;exact φ0 _
  have a i j : A i j≤B (p i) (p j)+Err := by
    by_cases e : i=j
    · subst j
      simpa only [A,B,ite_true,AwgnFieldToolkit.zero_add] using hE
    · have E : p i≠p j := fun e'=>e (pi _ _ e')
      have C:=H i j e
      have L:=φ1 (s*dot (X (p i)) (X (p j)))
      have M:=φ0 (s*dot (X (p i)) (X (p j)))
      simp only [A,B,e,E,ite_false]
      unfold singletonTangentClip
      split <;> grind only
  have l i := finSum_le (A i) (fun j=>B (p i) (p j)+Err) (a i)
  have h := finSum_le (fun i=>finSum (A i))
    (fun i=>finSum (fun j=>B (p i) (p j))+(n:R)*Err)
    (fun i=>by simpa only [finSum_add,finSum_const_real] using l i)
  rw [finSum_add,finSum_const_real] at h
  have b := finSum_le (fun i=>finSum (fun j=>B (p i) (p j))) (fun i=>finSum (B (p i)))
    (fun i=>fin_sum_injective_bound p pi (B (p i)) (B0 (p i)))
  have c := fin_sum_injective_bound p pi (fun i=>finSum (B i)) (fun i=>finSum_nonneg _ (B0 i))
  change finSum (fun i=>finSum (A i))≤finSum (fun i=>finSum (B i))+(n:R)*(n:R)*Err
  grind only

theorem dot_cast_family {m n : Nat} (e : m=n) (v w : Fin n→R) :
    dot (fun i=>v (Fin.cast e i)) (fun i=>w (Fin.cast e i))=dot v w := by cases e;rfl

theorem independent_coordinate_cast {a m n : Nat} (eq : m=n) (V : Fin a→Fin n→R)
    (h : CoordinateIndependent V) :
    CoordinateIndependent (fun i j=>V i (Fin.cast eq j)) := by cases eq;exact h

private theorem original_indices_partition {m d : Nat} {V : Fin m→Fin d→R}
    {L} {O : OriginData V L} (C : IndexedRank V O) :
    O.flatten.Perm (C.regularOrigins.flatten++C.singularOrigins.flatten) := by
  induction C with
  | nil => exact List.Perm.nil
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular =>
      change (List.ofFn ix++rest.flatten).Perm
        ((List.ofFn ix++C.regularOrigins.flatten)++C.singularOrigins.flatten)
      rw [List.append_assoc]
      exact ih.append_left (List.ofFn ix)
    | singular =>
      have sw : (List.ofFn ix++(C.regularOrigins.flatten++C.singularOrigins.flatten)).Perm
          (C.regularOrigins.flatten++(List.ofFn ix++C.singularOrigins.flatten)) := by
        simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁:=List.ofFn ix) (l₂:=C.regularOrigins.flatten)).append_right C.singularOrigins.flatten
      exact (ih.append_left (List.ofFn ix)).trans sw

set_option maxHeartbeats 3900000 in
theorem lower_after_deleting_regular_labels_thin {m p n d : Nat}
    (V : Fin m→Fin (p+d)→R) (X : Nat→Fin m→Fin (p+d)→R) (T : Nat→R) (K L : R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1) (vu : ∀ i,dot (V i) (V i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (τ : Fin p→Fin m) (ι : Fin n→Fin m)
    (τi : ∀ i j,τ i=τ j→i=j) (ιi : ∀ i j,ι i=ι j→i=j)
    (sep : ∀ i j,τ i≠ι j) (io : CoordinateIndependent (fun i=>V (τ i)))
    (vo : ∀ i j,i≠j→dot (V (τ i)) (V (τ j))≤0)
    (ort : ∀ i j,dot (V (τ i)) (V (ι j))=0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (lower : ∀ (Y : Nat→Fin n→Fin d→R) (U : Nat→R) (K : R),
      DivergesPositively U → (∀ t,0<U t) → 0≤K →
      (∀ t i,dot (Y t i) (Y t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K) →
      ∀ (ψ : R→R),(∀ u,0≤ψ u)→(∀ u,1+u≤ψ u)→
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→L-ε≤orderedTangentEnergy ψ (U t*U t) (Y t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→L-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro ε ep
  let s := fun t=>T t*T t
  let d : R := (n:Nat)
  let e := ε/(4*(d*d*(K+1)+ε+1))
  have dp : 0≤d := nat_real_nonnegative _
  have kp : 0≤d*d*(K+1) := mul_nonneg (mul_nonneg dp dp) (by grind only)
  have p0 : 0<4*(d*d*(K+1)+ε+1) := by grind only
  have epos : 0<e := by
    have inv := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr p0
    have a := mul_pos ep inv
    dsimp [e]
    grind only
  have ex := AwgnFieldToolkit.div_mul_cancel (a:=ε) (show 4*(d*d*(K+1)+ε+1)≠0 by grind only)
  have ee : e*(4*(d*d*(K+1)+ε+1))=ε := ex
  have es : e≤1/2 := by
    by_cases h : e≤1/2
    · exact h
    · have P := mul_pos (show 0<e-1/2 by grind only) p0
      have Q := mul_nonneg (show 0≤(2:R) by grind only) kp
      grind only
  let Err := 2*(K+1)*e
  have Err0 : 0≤Err := mul_nonneg (by grind only) (le_of_lt epos)
  have budget : d*d*Err≤ε/2 := by
    have h := mul_nonneg (le_of_lt epos) (show 0≤ε+1 by grind only)
    dsimp [Err]
    grind only
  obtain ⟨N,H⟩ := remove_independent_regular_frame X V hX hu vu τ ι τi ιi sep io vo ort
    s (fun t=>mul_pos (ht t) (ht t)) K hk (fun t i j ne=>cap t i j ne) e epos es
  have Yx t := H (t+N) (by omega)
  let Y := fun t=>Classical.choose (Yx t)
  have Yh t := Classical.choose_spec (Yx t)
  have sc t i j (ne : i≠j) : (T (t+N)*T (t+N))*dot (Y t i) (Y t j)≤K+Err := by
    have hz := (Yh t).2 i j ne
    have hb := cap (t+N) _ _ (fun eq=>ne (ιi _ _ eq))
    change s (t+N)*dot (Y t i) (Y t j)≤s (t+N)*dot (X (t+N) (ι i)) (X (t+N) (ι j))+Err at hz
    dsimp [s] at hz
    grind only
  obtain ⟨J,Jh⟩ := lower Y (fun t=>T (t+N)) (K+Err)
    (divergence_after_common_tail _ hT N) (fun t=>ht _)
    (by grind only) (fun t=>(Yh t).1) sc singletonTangentClip singleton_clip_nonneg singleton_clip_tangent
    (ε/2) (by grind only)
  refine ⟨J+N,fun t late=>?_⟩
  have H1 := Jh (t-N) (by omega)
  have TN : (t-N)+N=t := by omega
  rw [TN] at H1
  have H2 := injective_restriction_clip_energy (X t) (Y (t-N)) ι ιi (T t*T t) Err Err0 φ hφ0 hφ1 (fun i j ne=>by
    have h := (Yh (t-N)).2 i j ne
    change s (t-N+N)*dot (Y (t-N) i) (Y (t-N) j)≤s (t-N+N)*dot (X (t-N+N) (ι i)) (X (t-N+N) (ι j))+Err at h
    dsimp [s] at h
    rw [TN] at h
    exact h)
  dsimp [d] at budget
  grind only

set_option maxHeartbeats 2200000 in
theorem lower_after_deleting_indexed_regular_frame_thin {m h p n d : Nat}
    {V : Fin m→Fin h→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (regular_count : countSites C.regularBlocks=p) (ms : p+n=m) (hs : p+d=h)
    (X : Nat→Fin m→Fin h→R) (T : Nat→R) (K LB : R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1) (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (lower : ∀ (Y : Nat→Fin n→Fin d→R) (U : Nat→R) (K : R),
      DivergesPositively U → (∀ t,0<U t) → 0≤K →
      (∀ t i,dot (Y t i) (Y t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K) →
      ∀ (ψ : R→R),(∀ u,0≤ψ u)→(∀ u,1+u≤ψ u)→
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→LB-ε≤orderedTangentEnergy ψ (U t*U t) (Y t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→LB-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let Ro := C.regularOrigins
  let So := C.singularOrigins
  have part := original_indices_partition C
  have full' : (Ro.flatten++So.flatten).Perm (List.finRange m) := part.symm.trans full
  obtain ⟨rp,sp,ssep⟩ := List.nodup_append.mp (full'.symm.nodup (List.nodup_finRange m))
  have plen : Ro.flatten.length=p := (AwgnFieldProjection.origin_flatten_length Ro).trans regular_count
  have slen : So.flatten.length=n := by
    have H := full'.length_eq
    rw [List.length_append,plen,List.length_finRange] at H
    omega
  let τ := fun i : Fin p=>Ro.orderedIx (Fin.cast regular_count.symm i)
  let ι := fun i : Fin n=>So.flatten.get (Fin.cast slen.symm i)
  have nr : (List.ofFn Ro.orderedIx).Nodup := by rw [Ro.orderedIx_list];exact rp
  have τi i j (e : τ i=τ j) : i=j := by
    have H := injective_ofFn_nodup Ro.orderedIx nr _ _ e
    exact Fin.ext (congrArg (fun z : Fin (countSites C.regularBlocks)=>z.val) H)
  have ιi i j (e : ι i=ι j) : i=j :=
    Fin.ext (congrArg (fun z : Fin So.flatten.length=>z.val) (nodup_list_get_inj sp _ _ e))
  have trot i : τ i∈Ro.flatten := by rw [←Ro.orderedIx_list];exact List.mem_ofFn.mpr ⟨_,rfl⟩
  have srot i : ι i∈So.flatten := So.flatten.get_mem _
  have ri : CoordinateIndependent (fun i=>V (Ro.orderedIx i)) := by
    have H : (fun i=>V (Ro.orderedIx i))=gathered C.regularBlocks := (funext Ro.orderedIx_gathered).symm
    rw [H]
    exact (C.split_kept_independence ho).1
  have ind : CoordinateIndependent (fun i=>V (τ i)) :=
    independent_rows_cast regular_count.symm (fun i=>V (Ro.orderedIx i)) ri
  have ort i j : dot (V (τ i)) (V (ι j))=0 := by
    obtain ⟨A,am,k,Ae⟩ := AwgnFieldProjection.origin_mem_recovers Ro _ (trot i)
    obtain ⟨B,bm,l,Be⟩ := AwgnFieldProjection.origin_mem_recovers So _ (srot j)
    rw [←Ae,←Be]
    exact (C.split_orthogonality ho).2.2 A am B bm k l
  let V' := fun i j=>V i (Fin.cast hs j)
  let X' := fun t i j=>X t i (Fin.cast hs j)
  have sVo (i j : Fin p) (ne : i≠j) : dot (V' (τ i)) (V' (τ j))≤0 := by
    dsimp [V']
    rw [dot_cast_family]
    exact vo _ _ (fun e=>ne (τi _ _ e))
  have sOrt (i : Fin p) (j : Fin n) : dot (V' (τ i)) (V' (ι j))=0 := by dsimp [V'];rw [dot_cast_family];exact ort i j
  have conv := lower_after_deleting_regular_labels_thin V' X' T K LB (fun i j=>hX i _)
    hT ht hk (fun t i=>(dot_cast_family hs _ _).trans (hu t i)) (fun i=>(dot_cast_family hs _ _).trans (vu i))
    (fun t i j ne=>by dsimp [X'];rw [dot_cast_family];exact cap t i j ne)
    τ ι τi ιi (fun i j=>ssep _ (trot i) _ (srot j)) (independent_coordinate_cast hs _ ind) sVo sOrt
    φ hφ0 hφ1 lower
  have energy t : orderedTangentEnergy φ (T t*T t) (X' t)=orderedTangentEnergy φ (T t*T t) (X t) := by
    unfold orderedTangentEnergy
    congr 1
    funext i
    congr 1
    funext j
    by_cases h : i=j
    · simp [h]
    · simp only [h,ite_false,X',dot_cast_family]
  simpa only [energy] using conv

end AwgnD21.RegularDeletion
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
