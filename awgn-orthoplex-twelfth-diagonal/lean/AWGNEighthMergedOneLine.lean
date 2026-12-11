import AWGNEighthTargetDotEnergy
import AWGNFixedNormalCompressionGeneral
import AWGNTwoMacroLineRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnBisection (StrictSteps)

theorem merged_one_line_compact_selector {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (Ei : CoordinateIndependent E)
    (U P : Nat→Fin (h+1)→R) (F Q : Nat→Fin k→Fin (h+1)→R)
    (ω : R) (w : Nat→R) (v : Fin (h+1)→R) (z : Fin k→Fin (h+1)→R)
    (K : R) (W0 : 0≤ω) (w0 : ∀ t,0≤w t) (wl : RealConverges w ω)
    (vL : ∀ j,RealConverges (fun t=>w t*P t j) (v j)) (mass : ω+coordSize v=1)
    (FL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (QL : ∀ i j,RealConverges (fun t=>Q t i j) (z i j))
    (vn : ∀ j,dot (E j) v=0) (zn : ∀ i j,dot (E j) (z i)=0)
    (ext : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (Q t i)) K) :
    HasTargetDotEdges k (fun t=>Fin.cases (U t) (F t)) ∨ HasTargetDotEdges k F := by
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E Ei
  by_cases wp : 0<ω
  · left
    let x := fun j=>v j/ω
    have xL j := recovery_limit_when_weight_positive _ _ _ _ wp wl (vL j)
    have xe : x=(fun j=>(1/ω)*v j) := by
      funext j
      have A := AwgnFieldToolkit.div_mul_cancel (a:=v j) (show ω≠0 by grind only)
      have B := AwgnFieldToolkit.div_mul_cancel (a:=1) (show ω≠0 by grind only)
      dsimp [x];grind only
    have xn j : dot (E j) x=0 := by rw [xe,dot_scale_right_real,vn,AwgnFieldToolkit.mul_zero]
    let Z : Fin (k+1)→Fin (h+1)→R := Fin.cases x z
    have zN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases xn zn i
    have lx i : RealConverges (fun t=>dot (U t) (F t i)) (dot x (z i)) :=
      relative_score_tail_limit (ext i) (limit_dot _ _ _ _ xL (QL i))
    apply one_bounded_macro_one_line (b:=fun i=>D (Z i))
    intro i j
    rw [pres _ _ (zN i)]
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun H=>False.elim (H rfl)
    · exact fun _=>lx j
    · intro _
      simpa only [Fin.cases_succ,Fin.cases_zero,Z,dot_comm (F _ i) (U _),dot_comm (z i) x] using lx i
    · exact fun _=>limit_dot _ _ _ _ (FL i) (FL j)
  · right
    have wz : ω=0 := by grind only
    have vp : 0<dot v v := centroid_heavy_self_positive _
      (by simpa only [wz,AwgnFieldToolkit.zero_add] using mass)
    have pol i : dot v (z i)≤0 :=
      normalized_relative_pair_score_nonpositive _ P (fun t=>Q t i) w (fun _=>1) K ω 1 _ _
        (ext i) w0 (fun _=>by grind only) wl (limit_const 1) (by rw [wz];grind only)
        vL (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using QL i j)
    let V := fun j=>(-1:R)*v j
    have Vn j : dot (E j) V=0 := by unfold V;rw [dot_scale_right_real,vn,AwgnFieldToolkit.mul_zero]
    have Vp : 0<dot (D V) (D V) := by
      rw [pres _ _ Vn]
      unfold V
      rw [dot_scale_left_real,dot_scale_right_real]
      grind only
    apply one_polar_direction_one_line F (fun i=>D (z i)) (D V) Vp
    · intro i
      rw [pres _ _ Vn]
      unfold V
      rw [dot_scale_left_real]
      have L := pol i
      grind only
    · intro i j _
      rw [pres _ _ (zn i)]
      exact limit_dot _ _ _ _ (FL i) (FL j)

theorem merged_one_line_tail_dispatch {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (Ei : CoordinateIndependent E)
    (U P : Nat→Fin (h+1)→R) (F Q : Nat→Fin k→Fin (h+1)→R)
    (S : Nat→Fin h→Fin (h+1)→R)
    (ort : ∀ t i,dot (S t i) (P t)=0)
    (SL : ∀ i j,RealConverges (fun t=>S t i j) (E i j))
    (K : R) (z : Fin k→Fin (h+1)→R)
    (FL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (QL : ∀ i j,RealConverges (fun t=>Q t i j) (z i j))
    (zn : ∀ i j,dot (E j) (z i)=0)
    (ext : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (Q t i)) K) :
    ∃ τ : Nat→Nat, StrictSteps τ ∧
      (HasTargetDotEdges k (fun t=>Fin.cases (U (τ t)) (F (τ t))) ∨ HasTargetDotEdges k (fun t=>F (τ t))) := by
  let X := fun t (_ : Fin 1)=>P t
  obtain ⟨τ,ht,ω,v,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale X
  let w := fun t=>compactSiteWeight (X (τ t)) 0
  have L (g : Nat→R) (l : R) (q : RealConverges g l) := limit_along_strict_steps g l q τ ht
  have vn i : dot (E i) (v 0)=0 := by
    have T := limit_dot _ _ _ _ (fun j=>L _ _ (SL i j)) (vl 0)
    have H : (fun t=>dot (S (τ t) i) (fun j=>w t*P (τ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,ort,AwgnFieldToolkit.mul_zero]
    rw [H] at T
    exact limit_unique _ _ _ T (limit_const 0)
  refine ⟨τ,ht,merged_one_line_compact_selector E Ei (fun t=>U (τ t)) (fun t=>P (τ t))
    (fun t=>F (τ t)) (fun t=>Q (τ t)) (ω 0) w (v 0) z K (box 0).1
    (fun t=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) (wl 0) (vl 0) (mass 0)
    (fun i j=>L _ _ (FL i j)) (fun i j=>L _ _ (QL i j)) vn zn ?_⟩
  intro i
  obtain ⟨cap,a,b,a0,b0,aL,bL,H⟩ := ext i
  exact ⟨fun t=>cap (τ t),fun t=>a (τ t),fun t=>b (τ t),fun t=>a0 (τ t),fun t=>b0 (τ t),
    L _ _ aL,L _ _ bL,fun t=>H (τ t)⟩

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
