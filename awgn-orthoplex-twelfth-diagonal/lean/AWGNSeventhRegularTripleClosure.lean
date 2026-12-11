import AWGNSeventhAfterRegularPair
import AWGNIndexedRankWholeGeometry
import AWGNRemoveIndependentRegularFrame
import AWGNGeneralFourthSquareLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_nonneg finSum_le finSum_add CoordinateIndependent
  IndexedRank OriginData VectorBlock orthogBlocks countSites)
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

set_option maxHeartbeats 3500000 in
theorem seventh_diagonal_remove_regular_triple {r : Nat} (hr : 5≤r)
    (V : Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R)
    (X : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1) (vu : ∀ i,dot (V i) (V i)=1)
    (voff : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    {L : List (VectorBlock R ((((r+2)+1)+1)+1))} {O : OriginData V L}
    (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange ((((r+r)+1)+1)+1))) (ho : L.Pairwise orthogBlocks)
    (B : VectorBlock R ((((r+2)+1)+1)+1)) (br : C.regularBlocks=[B]) (bc : B.count=3)
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  intro ε ep
  obtain ⟨ix,ixv,flat⟩ := AwgnFieldProjection.origin_singleton_pack C.regularOrigins B br
  let τ : Fin 3→Fin ((((r+r)+1)+1)+1) := fun j=>ix (Fin.cast bc.symm j)
  obtain ⟨part,_,rind,_⟩ := indexed_rank_whole_geometry C ho
  have full' := part.symm.trans full
  let tail := C.singularOrigins.flatten
  have nd : (List.ofFn ix ++ tail).Nodup := by
    have H := full'.symm.nodup (List.nodup_finRange _)
    rwa [flat] at H
  obtain ⟨rn,sn,sep⟩ := List.nodup_append.mp nd
  have lt : tail.length=r+r := by
    have h := full'.length_eq
    rw [flat,List.length_append,List.length_ofFn,List.length_finRange,bc] at h
    change 3+tail.length=((((r+r)+1)+1)+1) at h
    omega
  let ι : Fin (r+r)→Fin ((((r+r)+1)+1)+1) := fun i=>tail.get (Fin.cast lt.symm i)
  have τi i j (eq : τ i=τ j) : i=j := by
    have H := injective_ofFn_nodup ix rn _ _ eq
    exact Fin.ext (congrArg (fun k : Fin B.count=>k.val) H)
  have ιi i j (eq : ι i=ι j) : i=j := by
    have H := nodup_list_get_inj sn _ _ eq
    exact Fin.ext (congrArg (fun k : Fin tail.length=>k.val) H)
  have sep' i j : τ i≠ι j := sep _ (List.mem_ofFn.mpr ⟨_,rfl⟩) _ (tail.get_mem _)
  have bm : B∈C.regularBlocks := by rw [br];simp
  have io : CoordinateIndependent (fun i=>V (τ i)) := by
    have H := independent_rows_cast bc.symm B.vector (rind B bm)
    simpa only [τ,ixv] using H
  have ort i j : dot (V (τ i)) (V (ι j))=0 := by
    obtain ⟨D,dm,p,e⟩ := AwgnFieldProjection.origin_mem_recovers C.singularOrigins (ι j) (tail.get_mem _)
    rw [show V (τ i)=B.vector (Fin.cast bc.symm i) from (ixv _).symm,←e]
    exact (C.split_orthogonality ho).2.2 B bm D dm _ _
  have vo (i j : Fin 3) (ne : i≠j) : dot (V (τ i)) (V (τ j))≤0 :=
    voff _ _ (fun h=>ne (τi _ _ h))
  let s := fun t=>T t*T t
  let f : 3+(r+2)=((((r+2)+1)+1)+1) := by omega
  let V' := fun i j=>V i (Fin.cast f j)
  let X' := fun t i j=>X t i (Fin.cast f j)
  let d : R := (r+r:Nat)
  let e := ε/(4*(d*d*(K+1)+ε+1))
  have dp : 0≤d := nat_real_nonnegative _
  have kp : 0≤d*d*(K+1) := mul_nonneg (mul_nonneg dp dp) (by grind only)
  have p0 : 0<4*(d*d*(K+1)+ε+1) := by grind only
  have epos : 0<e := by unfold e;exact (dual_positive_quantities_nonzero _ _ ep p0).2.2.2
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
  obtain ⟨N,H⟩ := remove_independent_regular_frame X' V' (fun i j=>hX i _) (fun t i=>by
    exact (dot_cast_family f _ _).trans (hu t i)) (fun i=>(dot_cast_family f _ _).trans (vu i))
    τ ι τi ιi sep' (by
      exact independent_coordinate_cast f _ io)
    (fun i j ne=>by dsimp [V'];rw [dot_cast_family];exact vo i j ne)
    (fun i j=>by dsimp [V'];rw [dot_cast_family];exact ort i j)
    s (fun t=>mul_pos (ht t) (ht t)) K hk
    (fun t i j ne=>by dsimp [X',s];rw [dot_cast_family];exact cap t i j ne) e epos es
  have Yx t := H (t+N) (by omega)
  let Y := fun t=>Classical.choose (Yx t)
  have Yh t := Classical.choose_spec (Yx t)
  have sc t i j (ne : i≠j) : (T (t+N)*T (t+N))*dot (Y t i) (Y t j)≤K+Err := by
    have hz := (Yh t).2 i j ne
    have hb := cap (t+N) _ _ (fun eq=>ne (ιi _ _ eq))
    change s (t+N)*dot (Y t i) (Y t j)≤s (t+N)*dot (X' (t+N) (ι i)) (X' (t+N) (ι j))+Err at hz
    dsimp [s,X'] at hz
    rw [dot_cast_family] at hz
    grind only
  obtain ⟨J,Jh⟩ := fourth_diagonal_square_lower hr Y (fun t=>T (t+N)) (K+Err)
    (divergence_after_common_tail _ hT N) (fun t=>ht _)
    (by grind only) (fun t=>(Yh t).1) sc singletonTangentClip singleton_clip_nonneg singleton_clip_tangent
    (ε/2) (by grind only)
  refine ⟨J+N,fun t late=>?_⟩
  have H1 := Jh (t-N) (by omega)
  have TN : (t-N)+N=t := by omega
  rw [TN] at H1
  have H2 := injective_restriction_clip_energy (X t) (Y (t-N)) ι ιi (T t*T t) Err Err0 φ φ0 φ1 (fun i j ne=>by
    have h := (Yh (t-N)).2 i j ne
    change s (t-N+N)*dot (Y (t-N) i) (Y (t-N) j)≤s (t-N+N)*dot (X' (t-N+N) (ι i)) (X' (t-N+N) (ι j))+Err at h
    dsimp [s,X'] at h
    rw [TN,dot_cast_family] at h
    exact h)
  dsimp [d] at budget
  grind only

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
