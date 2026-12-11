import AWGNStaticPolarTargetCast
import AWGNTargetDotEdgesInjectiveLift
import AWGNFiniteGuardSupportPartition

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 14000000 in
theorem mixed_compact_target_of_independent_zero_profiles {n d f g r : Nat}
    (size : n+(d+g)=r)
    (W : Fin n→Fin r→R) (WI : CoordinateIndependent W)
    (M P : Nat→Fin f→Fin r→R)
    (a : Fin f→Fin r→R) (b : Fin g→Fin r→R)
    (w : Nat→Fin f→R) (Ω : Fin f→R) (K : R)
    (w0 : ∀ t i,0≤w t i) (Ω0 : ∀ i,0≤Ω i)
    (wl : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (al : ∀ i j,RealConverges (fun t=>w t i*P t i j) (a i j))
    (an : ∀ i j,dot (W i) (a j)=0) (bn : ∀ i j,dot (W i) (b j)=0)
    (bb : ∀ i j,i≠j→dot (b i) (b j)≤0)
    (ba : ∀ i j,dot (b i) (a j)≤0)
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (P t i) (P t j)) K)
    (ind : ∀ z (E : Fin z→Fin f),Function.Injective E→(∀ i,Ω (E i)=0)→
      CoordinateIndependent (AwgnFieldProjection.joinVectors b (fun i=>a (E i)))) :
    HasTargetDotEdges (f-d) M := by
  classical
  subst r
  let L := List.ofFn (fun i : Fin f=>i)
  let p := fun i=>decide (0<Ω i)
  let B := L.filter p
  let D := L.filter (fun i=>!(p i))
  let F := fun i : Fin B.length=>B.get i
  let E := fun i : Fin D.length=>D.get i
  have LN : L.Nodup := AwgnFieldProjection.nodup_ofFn_injective _ (fun _ _ h=>h)
  have Fi : Function.Injective F := fun i j h=>nodup_list_get_inj (LN.filter _) i j h
  have Ei : Function.Injective E := fun i j h=>nodup_list_get_inj (LN.filter _) i j h
  have fp i : 0<Ω (F i) := of_decide_eq_true (List.mem_filter.mp (B.get_mem i)).2
  have ez i : Ω (E i)=0 := by
    have e := (List.mem_filter.mp (D.get_mem i)).2
    have no : ¬0<Ω (E i) := fun h=>by
      change !(decide (0<Ω (E i)))=true at e
      rw [decide_eq_true h] at e
      cases e
    have H := Ω0 (E i)
    grind only
  have count : B.length+D.length=f := by
    simpa only [B,D,L,List.length_ofFn] using filter_lengths_partition p L
  by_cases easy : f≤d
  · have H : f-d=0 := by omega
    rw [H]
    exact ⟨[],by omega,List.Pairwise.nil,fun _ h=>False.elim (List.not_mem_nil h),fun _=>0,
      fun _ h=>False.elim (List.not_mem_nil h),by exact AwgnFieldToolkit.le_refl⟩
  have nap i j (ne : i≠j) (zero : Ω i=0) : dot (a i) (a j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>P t i) (fun t=>P t j)
      (fun t=>w t i) (fun t=>w t j) K (Ω i) (Ω j) (a i) (a j) (rel i j ne)
      (fun t=>w0 t i) (fun t=>w0 t j) (wl i) (wl j)
      (by rw [zero,AwgnFieldToolkit.zero_mul]) (al i) (al j)
  let V := AwgnFieldProjection.joinVectors b (fun i=>a (E i))
  have hv : CoordinateIndependent V := ind D.length E Ei ez
  have vn i j : dot (W i) (V j)=0 := Fin.addCases (motive:=fun j=>dot (W i) (V j)=0)
    (fun j=>by simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_left] using bn i j)
    (fun j=>by simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_right] using an i (E j)) j
  have vb i j (ne : i≠j) : dot (V i) (V j)≤0 := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→dot (V i) (V j)≤0) ?_ ?_ i
    · intro x
      refine Fin.addCases (motive:=fun j=>Fin.castAdd D.length x≠j→dot (V (Fin.castAdd D.length x)) (V j)≤0) ?_ ?_ j
      · intro y ne
        simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_left] using bb x y (fun h=>ne (congrArg _ h))
      · intro y _
        simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_left,Fin.addCases_right] using ba x (E y)
    · intro x
      refine Fin.addCases (motive:=fun j=>Fin.natAdd g x≠j→dot (V (Fin.natAdd g x)) (V j)≤0) ?_ ?_ j
      · intro y _
        simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_left,Fin.addCases_right,AwgnFieldProjection.dot_comm] using ba y (E x)
      · intro y ne
        have ne' : E x≠E y := fun h=>ne (congrArg (Fin.natAdd g) (Ei h))
        simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_right] using nap (E x) (E y) ne' (ez x)
  let x := fun (i : Fin B.length) j=>a (F i) j/Ω (F i)
  have xl i j : RealConverges (fun t=>P t (F i) j) (x i j) :=
    recovery_limit_when_weight_positive _ _ _ _ (fp i) (wl (F i)) (al (F i) j)
  have eq i : x i=(fun j=>(1/Ω (F i))*a (F i) j) := by funext j;dsimp [x];grind only
  have xn i j : dot (W i) (x j)=0 := by rw [eq j,dot_scale_right_real,an,AwgnFieldToolkit.mul_zero]
  have pol i j : dot (V i) (x j)≤0 := by
    rw [eq j,dot_scale_right_real]
    have P := inverse_positive_of_positive _ (fp j)
    have E' : dot (V i) (a (F j))≤0 := Fin.addCases (motive:=fun i=>dot (V i) (a (F j))≤0)
      (fun k=>by simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_left] using ba k (F j))
      (fun k=>by
        have ne : E k≠F j := fun h=>by have zz:=ez k; rw [h] at zz; have pp:=fp j;grind only
        simpa only [V,AwgnFieldProjection.joinVectors,Fin.addCases_right] using nap (E k) (F j) ne (ez k)) i
    have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left E' (le_of_lt P)
    rwa [AwgnFieldToolkit.mul_zero] at G
  have lim i j (ne : i≠j) : RealConverges (fun t=>dot (M t (F i)) (M t (F j))) (dot (x i) (x j)) :=
    relative_score_tail_limit (rel (F i) (F j) (fun h=>ne (Fi h))) (limit_dot _ _ _ _ (xl i) (xl j))
  have cap : D.length≤d := by
    obtain ⟨T,_,ti⟩ := fixed_normal_subspace_dot_compression (d:=d+g) W WI
    have H := ti V (fun i j=>vn j i) hv
    have Q := AwgnFieldProjection.ambient_dimension_bound _ H
    omega
  have dim : n+((d-D.length)+(g+D.length))=n+(d+g) := by omega
  have target : B.length-(d-D.length)=f-d := by omega
  have H := finite_score_target_after_independent_polar_drop dim W WI (fun t i=>M t (F i)) x V xn vn hv vb pol lim
  rw [target] at H
  exact target_dot_edges_injective_lift M F Fi H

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
