import AWGNFiveDimensionalMixedSelectors
import AWGNFixedNormalCompressionGeneral
import AWGNOwnRowsCompactProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 3100000 in
theorem second_macro_three_dimensional_selection {h n : Nat}
    (E : Fin h→Fin (h+3)→R) (Ei : CoordinateIndependent E)
    (U P : Nat→Fin (h+3)→R) (F : Nat→Fin n→Fin (h+3)→R)
    (w a : Nat→R) (K W : R) (v : Fin (h+3)→R) (z : Fin n→Fin (h+3)→R)
    (W0 : 0≤W) (wl : RealConverges w W)
    (w0 : ∀ t,0≤w t) (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (vL : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (vn : ∀ i,dot (E i) v=0) (zn : ∀ i j,dot (E j) (z i)=0) (mass : W+coordSize v=1)
    (F_cap : ∀ t i,dot (U t) (F t i)≤K)
    (F_err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    TargetMacroLimitEdges (n-2) U F := by
  obtain ⟨D,preserve,_⟩ := fixed_normal_subspace_dot_compression E Ei
  by_cases wp : 0<W
  · let x := fun j=>v j/W
    have xL j := recovery_limit_when_weight_positive _ _ _ _ wp wl (vL j)
    have xe : x=(fun j=>(1/W)*v j) := by
      funext j
      have H := AwgnFieldToolkit.div_mul_cancel (a:=v j) (show W≠0 by grind only)
      have J := AwgnFieldToolkit.div_mul_cancel (a:=1) (show W≠0 by grind only)
      dsimp [x]
      grind only
    have xn i : dot (E i) x=0 := by rw [xe,dot_scale_right_real,vn,AwgnFieldToolkit.mul_zero]
    let Z : Fin (n+1)→Fin (h+3)→R := Fin.cases x z
    have ZN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases xn zn i
    obtain ⟨T,C,Ndet,Nne,Tm,S⟩ := all_dimensions_pair_selector (fun i=>D (Z i))
      (List.finRange (n+1)) (List.nodup_finRange _)
    have eq : (n+1)-3=n-2 := by omega
    rw [List.length_finRange,eq] at C
    refine ⟨T,C,Ndet,Nne,fun e=>dot (Z e.1) (Z e.2),?_,?_⟩
    · have c i : RealConverges (fun t=>dot (U t) (F t i)) (dot x (z i)) :=
        raw_score_limit_of_projected K _ al (limit_const 0) a0 (fun _=>AwgnFieldToolkit.le_refl)
        (fun t=>F_cap t i) (limit_dot _ _ _ _ xL (fL i))
        (fun t=>by rw [AwgnFieldToolkit.add_zero];exact F_err t i)
      intro a ae
      have n := Nne a ae
      rcases a with ⟨i,j⟩
      revert n
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact fun H=>False.elim (H rfl)
      · exact fun _=>c j
      · intro _
        simpa only [Z,Fin.cases_zero,Fin.cases_succ,dot_comm (F _ i) (U _),dot_comm (z i) x] using c i
      · intro _
        exact limit_dot _ _ _ _ (fL i) (fL j)
    · have E : (fun e : Fin (n+1)×Fin (n+1)=>dot (D (Z e.1)) (D (Z e.2)))=
          (fun e=>dot (Z e.1) (Z e.2)) := funext (fun e=>preserve _ _ (ZN e.1))
      rwa [E] at S
  · have wZ : W=0 := by grind only
    have wL : RealConverges w 0 := by simpa only [wZ] using wl
    have vp := centroid_heavy_self_positive v (by simpa only [wZ,AwgnFieldToolkit.zero_add] using mass)
    have vz i : dot v (z i)≤0 :=
      compact_polar_from_relative_scores U P (fun t=>F t i) w (fun _=>1) a K 0 1 v (z i)
        wL (limit_const 1) (by grind only) w0 (fun _=>by grind only) al vL
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using fL i j) (fun t=>F_cap t i) (fun t=>F_err t i)
    let A := fun j=>(-1:R)*v j
    have An j : dot (E j) A=0 := by unfold A;rw [dot_scale_right_real,vn,AwgnFieldToolkit.mul_zero]
    have Ap : 0<dot (D A) (D A) := by
      rw [preserve _ _ An]
      unfold A
      rw [dot_scale_left_real,dot_scale_right_real]
      grind only
    have side i : 0≤dot (D A) (D (z i)) := by
      rw [preserve _ _ An]
      unfold A
      rw [dot_scale_left_real]
      have T := vz i
      grind only
    obtain ⟨y,hy⟩ := halfspace_projection_dot_le (fun i=>D (z i)) (List.finRange n) (D A) Ap (fun i _=>side i)
    obtain ⟨L,C,Dup,Ne,Lm,S⟩ := all_dimensions_pair_selector y (List.finRange n) (List.nodup_finRange _)
    rw [List.length_finRange] at C
    apply finite_selector_lift_target U F L C Dup Ne (fun e=>dot (z e.1) (z e.2))
      (fun e _=>limit_dot _ _ _ _ (fL e.1) (fL e.2))
    apply AwgnFieldToolkit.le_trans S
    apply real_list_sum_mono
    intro e em
    have H := hy _ (Lm _ em).1 _ (Lm _ em).2
    rwa [preserve _ _ (zn e.1)] at H

set_option maxHeartbeats 4400000 in
theorem second_macro_compact_dispatch_five {n k : Nat}
    (U P Rm Rn : Nat→Fin (n+5)→R) (F : Nat→Fin k→Fin (n+5)→R)
    (W Y : Nat→Fin n→Fin (n+5)→R)
    (b a : Nat→R) (g : Nat→Fin n→R) (K : R)
    (e q : Fin (n+5)→R) (z : Fin k→Fin (n+5)→R)
    (Y0 : Fin n→Fin (n+5)→R) (g0 : Fin n→R)
    (own : Fin n→Prop)
    (al : RealConverges a 0) (bn : ∀ t,0≤b t) (a0 : ∀ t,0≤a t)
    (W0 : Fin n→Fin (n+5)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wu : ∀ i,dot (W0 i) (W0 i)=1) (Wo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (g0 i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (RmL : ∀ j,RealConverges (fun t=>Rm t j) (e j)) (pb : ∀ t,dot (Rm t) (P t)=0)
    (RnL : ∀ j,RealConverges (fun t=>Rn t j) (q j)) (qb : ∀ t,dot (Rn t) (P t)=0)
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (eh : ∀ i,dot (W0 i) e=0) (ep : 0<dot e e)
    (qh : ∀ i,dot (W0 i) q=0) (qp : 0<dot q q) (eq : dot e q=0)
    (zh : ∀ i j,dot (W0 j) (z i)=0) (ez : ∀ i,dot e (z i)=0) (qz : ∀ i,dot q (z i)=0)
    (F_cap : ∀ t i,dot (U t) (F t i)≤K)
    (F_err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      TargetMacroLimitEdges (k-2) (fun t=>U (σ t)) (fun t=>F (σ t)) := by
  let X := fun t (_ : Fin 1)=>P t
  obtain ⟨σ,hσ,ω,v,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale X
  let w := fun t=>compactSiteWeight (X (σ t)) 0
  have wn t : 0≤w t := AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
  have L (g : Nat→R) (l : R) (h : RealConverges g l) := limit_along_strict_steps g l h σ hσ
  have head i : dot (W0 i) (v 0)=0 :=
    own_rows_compact_profile_normal (fun t=>U (σ t)) (fun t=>P (σ t))
      (fun t=>W (σ t)) (fun t=>Y (σ t))
      (fun t=>g (σ t)) w (fun t=>a (σ t)) (fun t=>b (σ t)) K (ω 0) (v 0)
      W0 Y0 g0 own (wl 0) wn (L _ _ al) (fun t=>bn (σ t))
      (vl 0) (fun i j=>L _ _ (WL i j)) (fun t=>own0 (σ t)) (fun t=>gp (σ t))
      (fun i h=>L _ _ (gl i h)) (fun i h=>L _ _ (bl i h)) (fun i h j=>L _ _ (YL i h j))
      (fun t=>cap (σ t)) (fun t=>err (σ t)) (fun t=>axis (σ t)) i
  have ref0 (H : Nat→Fin (n+5)→R) (x : Fin (n+5)→R) (xl : ∀ j,RealConverges (fun t=>H t j) (x j))
      (hh : ∀ t,dot (H t) (P t)=0) : dot x (v 0)=0 := by
    have J := limit_dot _ _ _ _ (fun j=>L _ _ (xl j)) (vl 0)
    have Z : (fun t=>dot (H (σ t)) (fun j=>w t*P (σ t) j))=(fun _=>0) := by
      funext t;rw [dot_scale_right_real,hh,AwgnFieldToolkit.mul_zero]
    rw [Z] at J
    exact limit_unique _ _ _ J (limit_const 0)
  let Q : Fin 2→Fin (n+5)→R := Fin.cases e (fun _ : Fin 1=>q)
  have Qi : CoordinateIndependent Q := by
    apply AwgnFieldProjection.orthogonal_independent
    · intro i
      exact Fin.cases (show dot e e≠0 by grind only) (fun _=>show dot q q≠0 by grind only) i
    · intro i j
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact fun H=>False.elim (H rfl)
      · exact fun _=>eq
      · intro _;change dot q e=0;rw [dot_comm];exact eq
      · exact fun H=>False.elim (H (congrArg Fin.succ (Subsingleton.elim i j)))
  let B : Fin (n+2)→Fin (n+5)→R := joinVectors W0 Q
  have Bi : CoordinateIndependent B := AwgnFieldProjection.independent_orthogonal_join W0 Q
    (AwgnFieldProjection.orthogonal_independent W0 (fun i=>by rw [Wu];grind only) Wo) Qi
    (fun i j=>Fin.cases (eh i) (fun _=>qh i) j)
  have norm x (hW : ∀ i,dot (W0 i) x=0) (he : dot e x=0) (hq : dot q x=0) (i : Fin (n+2)) : dot (B i) x=0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [B,joinVectors,Fin.addCases_left] using hW i
    · rw [show B (Fin.natAdd n i)=Q i by simp only [B,joinVectors,Fin.addCases_right]]
      exact Fin.cases he (fun _=>hq) i
  exact ⟨σ,hσ,second_macro_three_dimensional_selection B Bi (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t=>F (σ t)) w (fun t=>a (σ t)) K (ω 0) (v 0) z (box 0).1 (wl 0)
    wn (fun t=>a0 (σ t)) (L _ _ al) (vl 0) (fun i j=>L _ _ (fL i j))
    (norm _ head (ref0 Rm e RmL pb) (ref0 Rn q RnL qb)) (fun i=>norm _ (zh i) (ez i) (qz i))
    (mass 0) (fun t=>F_cap (σ t)) (fun t=>F_err (σ t))⟩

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
