import AWGNBoundedPlanarCentroids
import AWGNPairPhysicalMatrix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem limit_nonpositive_of_diverging_scale_cap (z T : Nat→R) (c M : R)
    (hz : RealConverges z c) (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (cap : ∀ n,T n*z n≤M) : c≤0 := by
  apply limit_le_of_eventual_epsilon z c hz
  intro ε he
  obtain ⟨N,H⟩ := hT (M/ε)
  have div := AwgnFieldToolkit.div_mul_cancel (a:=M) (show ε≠0 by grind)
  refine ⟨N,fun n hn=>?_⟩
  have S := H n hn
  have P := AwgnFieldToolkit.mul_pos he (show 0<T n-M/ε by grind)
  by_cases Q : z n≤ε
  · exact Q
  · have G := AwgnFieldToolkit.mul_pos (hT0 n) (show 0<z n-ε by grind)
    have J := cap n
    grind

/-- A convergent rescaled midpoint is normal even when other midpoints
diverge on the square-root scale. Only the raw other centers must vanish. -/
theorem mixed_scale_rescaled_pair_normal {r d : Nat} (x y : Nat→Fin r→Fin d→R)
    (T : Nat→R) (K : R) (w : Nat→Fin r→R) (B : R)
    (hT : DivergesPositively T) (hT0 : ∀ t,0<T t) (hK : 0≤K)
    (hw : ∀ t i,0≤w t i ∧ w t i≤B)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v a : Fin r→Fin d→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ i k,RealConverges (fun t=>physicalAxis (x t) (y t) i k) (a i k)) :
    ∀ i j,dot (v i) (a j)=0 := by
  intro i j
  let Xi := fun t k=>w t i*scaledCenter (x t) (y t) (T t) i k
  let Aj := fun t=>physicalAxis (x t) (y t) j
  let Cj := fun t=>pairCenter (x t j) (y t j)
  let z := fun t=>dot (Xi t) (Aj t)
  let q := fun t=>dot (Xi t) (Cj t)
  have hZ := limit_dot Xi Aj (v i) (a j) (hv i) (ha j)
  by_cases E : i=j
  · subst j
    have hzero : z=fun _=>0 := by
      funext t
      dsimp [z,Xi,Aj,scaledCenter,physicalAxis]
      rw [dot_scale_left_real,dot_scale_left_real,paired_center_self_axis]
      · grind
      · have P := hu t i
        grind
    change RealConverges z (dot (v i) (a i)) at hZ
    rw [hzero] at hZ
    exact limit_unique (fun _=>0) _ _ hZ (limit_const 0)
  · have hQ : RealConverges q 0 := by
      have F := limit_dot Xi Cj (v i) (fun _=>0) (hv i) (hraw j)
      rwa [AwgnFieldProjection.dot_zero_right] at F
    have hcap (t : Nat) :
        T t*(z t+q t)≤K*B ∧ T t*(-z t+q t)≤K*B := by
      obtain ⟨A,Bb,C,D⟩ := cap t i j E
      obtain ⟨_,H,_,_⟩ := physical_pair_sharp_box (x t) (y t) (T t) K A Bb C D
      let X := scaledCenter (x t) (y t) (T t)
      have hH : realAbs (T t*dot (X i) (Aj t))≤K-dot (X i) (X j) := H
      have I := realAbs_bounds (T t*dot (X i) (Aj t))
      have W := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hw t i).2 hK
      have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
        (show T t*dot (X i) (Aj t)≤K-dot (X i) (X j) by grind) (hw t i).1
      have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
        (show -(T t*dot (X i) (Aj t))≤K-dot (X i) (X j) by grind) (hw t i).1
      have Fz : z t=w t i*dot (X i) (Aj t) := by dsimp [z,Xi,X];rw [dot_scale_left_real]
      have Fq : T t*q t=w t i*dot (X i) (X j) := by
        change T t*dot (fun k=>w t i*X i k) (Cj t)=_
        rw [dot_scale_left_real]
        have Hq : dot (X i) (X j)=T t*dot (X i) (Cj t) := by
          change dot (X i) (fun k=>T t*Cj t k)=_
          rw [dot_scale_right_real]
        rw [Hq]
        grind
      have eq1 : T t*(z t+q t)=w t i*(T t*dot (X i) (Aj t))+w t i*dot (X i) (X j) := by
        rw [AwgnFieldToolkit.mul_add,Fz,Fq]
        grind
      have eq2 : T t*(-z t+q t)=w t i*(-(T t*dot (X i) (Aj t)))+w t i*dot (X i) (X j) := by
        rw [AwgnFieldToolkit.mul_add,Fq,Fz]
        grind
      constructor
      · rw [eq1]; grind
      · rw [eq2]; grind
    have L := limit_add _ _ _ _ hZ hQ
    have M := limit_add _ _ _ _ (limit_neg _ _ hZ) hQ
    have P := limit_nonpositive_of_diverging_scale_cap _ _ _ (K*B) L hT hT0 (fun t=>(hcap t).1)
    have Q := limit_nonpositive_of_diverging_scale_cap _ _ _ (K*B) M hT hT0 (fun t=>(hcap t).2)
    grind

theorem mixed_scale_cross_limit_nonpositive {r d : Nat}
    (X : Nat→Fin r→Fin d→R) (w : Nat→Fin r→R) (v : Fin r→Fin d→R)
    (K : R) (hn : ∀ t i,0≤w t i)
    (hC : ∀ t i j,i≠j→dot (X t i) (X t j)≤K)
    (hL : ∀ i l,RealConverges (fun t=>w t i*X t i l) (v i l))
    {i j : Fin r} (ne : i≠j)
    (hprod : RealConverges (fun t=>w t i*w t j) 0) : dot (v i) (v j)≤0 := by
  have A := limit_dot (fun t l=>w t i*X t i l) (fun t l=>w t j*X t j l)
    (v i) (v j) (hL i) (hL j)
  have B := limit_mul _ _ _ _ hprod (limit_const K)
  have Q : (0:R)*K=0 := by grind
  rw [Q] at B
  apply limit_preserves_le _ _ _ _ A B
  refine ⟨0,fun t _=>?_⟩
  rw [dot_scale_left_real,dot_scale_right_real]
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hC t i j ne)
    (AwgnFieldToolkit.mul_nonneg (hn t i) (hn t j))
  grind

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
